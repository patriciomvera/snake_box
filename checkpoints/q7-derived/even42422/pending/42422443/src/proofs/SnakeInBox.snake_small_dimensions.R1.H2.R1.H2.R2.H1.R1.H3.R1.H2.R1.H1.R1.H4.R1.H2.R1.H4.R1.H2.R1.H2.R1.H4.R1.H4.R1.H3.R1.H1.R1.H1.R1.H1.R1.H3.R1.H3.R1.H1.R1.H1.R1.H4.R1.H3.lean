import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31471 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539307) (lf 57349) (lf 57349)) (node (lf 128104447385737) (lf 1026913081534218280) (lf 128104447385737) (lf 128104447385737)) (node (lf 745551) (lf 114358336749576) (lf 745551) (lf 745551)) (lf 70926084186217)) (node (node (lf 9961593105863866925062) (lf 954855489308098600) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35737416622121) (lf 806234502379896840) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272537) (lf 7674638245168773726220) (lf 6510272537) (lf 6510272537)) (lf 1153058410315284664)) (node (node (lf 6862900449933387776138) (lf 139649520484396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622761) (lf 1112516660839645198) (lf 12416622761) (lf 12416622761)) (node (lf 15772475619) (lf 6493992588950267789338) (lf 15772475619) (lf 15772475619)) (lf 70926889394241)) (node (node (lf 1008894837821505688) (lf 1008916277895102488) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592287) (lf 1112503468981616688) (lf 4362592287) (lf 4362592287)) (node (lf 1049465172316979368) (lf 7674638258362913259556) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211569))) (node (node (node (lf 2483134469) (lf 3473779) (lf 2483134469) (lf 2483134469)) (node (lf 59927477755949) (lf 9150548925446248644652) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906513101) (lf 8781695088973470040072) (lf 15906513101) (lf 15906513101)) (lf 2007251)) (node (node (lf 12147990675) (lf 105563317338136) (lf 12147990675) (lf 12147990675)) (node (lf 97318457409704) (lf 1153019920025387016) (lf 97318457409704) (lf 97318457409704)) (node (lf 8389353501) (lf 9445795892225754628108) (lf 8389353501) (lf 8389353501)) (lf 16846250171)) (node (node (lf 103914654638235) (lf 105565599039546) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004373065261234) (lf 1071955127940530202) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15906709733) (lf 8781442897289941483546) (lf 15906709733) (lf 15906709733)) (lf 1157564759124410560)) (node (node (lf 95119098552483) (lf 6641602571436743295004) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325167) (lf 1153049059969204328) (lf 17114325167) (lf 17114325167)) (node (lf 1126030764565946594) (lf 129754989428796) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3277117))) (node (node (node (lf 1188963496369373188) (lf 3441023) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 846773498580074636) (lf 1117010368754810966) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714383) (lf 84671790792716) (lf 16040714383) (lf 16040714383)) (lf 8389566565)) (node (node (lf 10268893331) (lf 10469900316) (lf 10268893331) (lf 10268893331)) (node (lf 103916265447589) (lf 16577036300) (lf 103916265447589) (lf 103916265447589)) (node (lf 17114603679) (lf 8781370833098833657870) (lf 17114603679) (lf 17114603679)) (lf 139104664527037)) (node (node (lf 88521357615247) (lf 16644636792) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977629) (lf 1071955128343183392) (lf 35738221977629) (lf 35738221977629)) (node (lf 108203214782563847118798886) (lf 8707601881097975398432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244301)) (node (node (lf 11342766215) (lf 864776897878818844) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744817) (lf 78074452492296) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104127393965) (lf 8707908134668730171440) (lf 139104127393965) (lf 139104127393965)) (lf 3195211))) (node (node (node (lf 221195) (lf 14362435670) (lf 221195) (lf 221195)) (node (lf 97318524477583) (lf 1035953266137808996) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698586323) (lf 9445453618654073847820) (lf 14698586323) (lf 14698586323)) (lf 991351)) (node (node (lf 10805780631) (lf 116559507521576) (lf 10805780631) (lf 10805780631)) (node (lf 1564823) (lf 1112519959240359948) (lf 1564823) (lf 1564823)) (node (lf 8657838161) (lf 8560136005003482988558) (lf 8657838161) (lf 8657838161)) (lf 17249067199)) (node (node (lf 53328528793629) (lf 136354877866086) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557138589) (lf 1071955128611618852) (lf 106115557138589) (lf 106115557138589)) (node (lf 66528037642341) (lf 8707800039481580060704) (lf 66528037642341) (lf 66528037642341)) (lf 3211553)) (node (node (lf 57727112224777) (lf 9298185920734395400222) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369609417) (lf 8781343808202534502408) (lf 15369609417) (lf 15369609417)) (lf 140203773485231) (lf 3342685)))) (node (node (node (node (lf 286727) (lf 3260781) (lf 286727) (lf 286727)) (node (lf 128105521160329) (lf 1116985074618597416) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695949) (lf 140746616209416) (lf 1695949) (lf 1695949)) (lf 70926084186161)) (node (node (lf 927828394254614662) (lf 1008911878976176192) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 62125695672361) (lf 9127780360) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120868889) (lf 9445525676248111906828) (lf 8120868889) (lf 8120868889)) (lf 8389615723)) (node (node (lf 1286173) (lf 123156980039726) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 738675004706947098) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 8781388854094412939290) (lf 1876069) (lf 1876069)) (lf 116061638510497148122693696)) (node (node (lf 1008911880453062808) (lf 1135017067461705752) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341883) (lf 1112519961656279088) (lf 8523341883) (lf 8523341883)) (node (lf 1925227) (lf 8781496945983028166692) (lf 1925227) (lf 1925227)) (lf 3375413))) (node (node (node (lf 1543626759) (lf 3408249) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 7084387492795500675124) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906480269) (lf 9445804897225986129928) (lf 15906480269) (lf 15906480269)) (lf 2023603)) (node (node (lf 14295474329) (lf 10201464856) (lf 14295474329) (lf 14295474329)) (node (lf 434227) (lf 1112473779751305228) (lf 434227) (lf 434227)) (node (lf 8389304349) (lf 6493947546356924235790) (lf 8389304349) (lf 8389304349)) (lf 8658067565)) (node (node (lf 10805813389) (lf 139650460008506) (lf 10805813389) (lf 10805813389)) (node (lf 1548349) (lf 16577200160) (lf 1548349) (lf 1548349)) (node (lf 15638241445) (lf 8560226083593100328986) (lf 15638241445) (lf 15638241445)) (lf 3162371)) (node (node (lf 125906229502117) (lf 774704905331245084) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356162593) (lf 5682227753418909384712) (lf 35738356162593) (lf 35738356162593)) (node (lf 68726792478765) (lf 129756331606096) (lf 68726792478765) (lf 68726792478765)) (lf 3408193))) (node (node (node (lf 1188972293469052932) (lf 3277185) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1062952877763625100) (lf 136352864600176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184725470322766) (lf 8559982881516640485388) (lf 184725470322766) (lf 184725470322766)) (lf 7852564533)) (node (node (lf 10671546515) (lf 94568603549726) (lf 10671546515) (lf 10671546515)) (node (lf 16443154597) (lf 1112492471449255948) (lf 16443154597) (lf 16443154597)) (node (lf 1008926177661403294) (lf 7674584203072756809742) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 1139548161054703804)) (node (node (lf 105014166282383) (lf 126458199326806) (lf 105014166282383) (lf 105014166282383)) (node (lf 33538661785629) (lf 1153057305031344160) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108016365787996386) (lf 114359947362336) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3162383)) (node (node (lf 11745419399) (lf 1135017067730141212) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728433) (lf 8559928836122088685576) (lf 141300197728433) (lf 141300197728433)) (node (lf 1135037413930401964) (lf 8707908152260916215888) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3178833))) (node (node (node (lf 1155085) (lf 917515) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 1117019159479058534) (lf 131403519221903) (lf 131403519221903)) (node (lf 696403) (lf 7674584201973245181964) (lf 696403) (lf 696403)) (lf 2040055)) (node (node (lf 12416458905) (lf 126455112319016) (lf 12416458905) (lf 12416458905)) (node (lf 2023575) (lf 1153057303689166860) (lf 2023575) (lf 2023575)) (node (lf 17248821457) (lf 8781587005880947834894) (lf 17248821457) (lf 17248821457)) (lf 2105473)) (node (node (lf 35736342732825) (lf 17046683760) (lf 35736342732825) (lf 35736342732825)) (node (lf 103915996946589) (lf 12617932860) (lf 103915996946589) (lf 103915996946589)) (node (lf 13282196226605860044900) (lf 8781695102167609573408) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326241)) (node (node (lf 89464347826477860678582280) (lf 7084387486198430908456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15302492360) (lf 6493974564656153624584) (lf 15302492360) (lf 15302492360)) (lf 1144045712428351662) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 7084387488397454164012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1794255) (lf 8781442887394336833544) (lf 1794255) (lf 1794255)) (lf 62129454063665)) (node (node (lf 1204243) (lf 1117015862219309152) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678124) (lf 846775145363636232) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1794139) (lf 8560226075896518934540) (lf 1794139) (lf 1794139)) (lf 8255266875)) (node (node (lf 33537051025421) (lf 136351119769646) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622809) (lf 1112485875318915098) (lf 16711622809) (lf 16711622809)) (node (lf 13134604257418382426148) (lf 114359544709146) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 141304359002337)) (node (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 1112518864292118608) (lf 12953575611) (lf 12953575611)) (node (lf 7449960547) (lf 103365904662576) (lf 7449960547) (lf 7449960547)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 1008911877164236864) (lf 130304007577765) (lf 130304007577765)) (node (lf 909391) (lf 6493893502061884063756) (lf 909391) (lf 909391)) (lf 1859795)) (node (node (lf 116558702772370) (lf 92369446043676) (lf 116558702772370) (lf 116558702772370)) (node (lf 1482931) (lf 1112477078286237708) (lf 1482931) (lf 1482931)) (node (lf 1567320846086340636) (lf 8707556835206096961550) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 8389566525)) (node (node (lf 846764701413228684) (lf 125357211287616) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723839311931) (lf 1112503467907874848) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547813) (lf 8707908122574102265882) (lf 16443547813) (lf 16443547813)) (lf 3178761)) (node (node (lf 1026919682631049378) (lf 6862999529118679597084) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 70922862567457) (lf 7674476113383164837896) (lf 70922862567457) (lf 70922862567457)) (node (lf 13429788193594314407980) (lf 130857453863016) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3547567))) (node (node (node (lf 92369178402950) (lf 10604339230) (lf 92369178402950) (lf 92369178402950)) (node (lf 34637904994319) (lf 9150548947436481200212) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229322191048) (lf 6051252709085342334988) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16712114389)) (node (node (lf 1253401) (lf 138549069316126) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 1112516660705427468) (lf 1564857) (lf 1564857)) (node (lf 1144034166482518174) (lf 96766553096206) (lf 1144034166482518174) (lf 1144034166482518174)) (lf 115457138711704186634747966)) (node (node (lf 10671579279) (lf 15033303136) (lf 10671579279) (lf 10671579279)) (node (lf 95509714830349899919622172) (lf 792723702357032996) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1108016365720846502) (lf 140748226822176) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293455)) (node (node (lf 1384489) (lf 9150611967044938924060) (lf 1384489) (lf 1384489)) (node (lf 141300197695649) (lf 5903651732698609958920) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826572574823) (lf 9445795929609149972560) (lf 69826572574823) (lf 69826572574823)) (lf 3293521))) (node (node (node (lf 9887652997285959254020) (lf 17046790270) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176731410598) (lf 1144052852273938544) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1761367) (lf 9445471633052583362572) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 1269787) (lf 95669054717996) (lf 1269787) (lf 1269787)) (node (lf 3825639465) (lf 1112477078420455438) (lf 3825639465) (lf 3825639465)) (node (lf 140752589553824) (lf 8781713106670514438158) (lf 140752589553824) (lf 140752589553824)) (lf 70927023808625)) (node (node (lf 10625756950164884652056) (lf 6346382606463792283672) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7084401006900703232156) (lf 15570722920) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136904835916005) (lf 96768029491236) (lf 136904835916005) (lf 136904835916005)) (lf 3326245)) (node (node (lf 97318121824393) (lf 9298023796645367906344) (lf 97318121824393) (lf 97318121824393)) (node (lf 179226167328774) (lf 90169080578056) (lf 179226167328774) (lf 179226167328774)) (lf 62129856946257) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 1135017068803883052) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794187) (lf 8707800026287440527368) (lf 1794187) (lf 1794187)) (lf 111830139851395718072385586)) (node (node (lf 10403111059) (lf 92369177608216) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 1112516660436992008) (lf 106114751783085) (lf 106114751783085)) (node (lf 2056411) (lf 8707908114877520871436) (lf 2056411) (lf 2056411)) (lf 16980598971)) (node (node (lf 2214830093) (lf 123157382692916) (lf 2214830093) (lf 2214830093)) (node (lf 94905178124558541550665754) (lf 936833392875012122) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676963) (lf 140747824168986) (lf 15906676963) (lf 15906676963)) (lf 141304224751809)) (node (node (lf 88255274414894044227608610) (lf 900812294920142876) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819325103) (lf 1153057308252569680) (lf 12819325103) (lf 12819325103)) (node (lf 15906726115) (lf 130853695766576) (lf 15906726115) (lf 15906726115)) (lf 3522871))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 9298276011418640646208) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 8781289767206029213708) (lf 16040730831) (lf 16040730831)) (lf 8389599349)) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1112479277309526028) (lf 1482805) (lf 1482805)) (node (lf 15101288607) (lf 6493974567954688507918) (lf 15101288607) (lf 15101288607)) (lf 139105067180221)) (node (node (lf 18144022421519) (lf 139650862661696) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064438813) (lf 1112516662047604768) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449944167) (lf 9445804907121590779930) (lf 7449944167) (lf 7449944167)) (lf 3293449)) (node (node (lf 6912548903) (lf 8264979100320919928860) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268288241712) (lf 9445363544462503018504) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307900350637) (lf 8707709976285125509168) (lf 130307900350637) (lf 130307900350637)) (lf 3260743))) (node (node (node (lf 109962438312073) (lf 12483387450) (lf 109962438312073) (lf 109962438312073)) (node (lf 11142112670088899641358) (lf 9150593984532266614870) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 123159329751240) (lf 7674566187574735667212) (lf 123159329751240) (lf 123159329751240)) (lf 16980549813)) (node (node (lf 31338296188937) (lf 98967321215016) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564851) (lf 1112518859728715788) (lf 1564851) (lf 1564851)) (node (lf 794657) (lf 129751902421006) (lf 794657) (lf 794657)) (lf 141304358985967)) (node (node (lf 7010483411371519295630) (lf 136354743648356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399599773) (lf 1044933530847346724) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731273498665) (lf 8781442900588476366880) (lf 57731273498665) (lf 57731273498665)) (lf 3277083)) (node (node (lf 26940786647049) (lf 1134992876326748188) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595480224) (lf 6936669400828223897608) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826438291503) (lf 9445804952201567518828) (lf 69826438291503) (lf 69826438291503)) (lf 3178845))) (node (node (node (lf 918828892453707914) (lf 85771236016156) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1071961176664227982) (lf 1112467182413004808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510272597) (lf 127552744914956) (lf 6510272597) (lf 6510272597)) (lf 113643749955258445950943288)) (node (node (lf 85232590957989897477251082) (lf 123156845821996) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 16577052686) (lf 8120705081) (lf 8120705081)) (node (lf 6913024035) (lf 7674566195271317061658) (lf 6913024035) (lf 6913024035)) (lf 70927023611969)) (node (node (lf 106113677893785) (lf 7895981166252251250712) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808193998979228) (lf 15838666860) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904835899593) (lf 129753378816036) (lf 136904835899593) (lf 136904835899593)) (lf 3440943)) (node (node (lf 97318121808009) (lf 1117002670025932840) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399305) (lf 8707601867903835865096) (lf 14027399305) (lf 14027399305)) (lf 62129856913457) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 101716705222793) (lf 9150611973642008690728) (lf 101716705222793) (lf 101716705222793)) (node (lf 876623) (lf 127552476479496) (lf 876623) (lf 876623)) (lf 62129722695761)) (node (node (lf 9961593105864873598986) (lf 1008898684836642856) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62125695688745) (lf 1112479277041090568) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120885273) (lf 8560081960708442816524) (lf 8120885273) (lf 8120885273)) (lf 1121531563521933496)) (node (node (lf 8043492070650799079562) (lf 105564793733166) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622745) (lf 1062947927880466446) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 6936714446720102334490) (lf 15504007331) (lf 15504007331)) (lf 70926621089857)) (node (node (lf 8265006124671624773784) (lf 1035937875659374616) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 1112516663121346608) (lf 8523358271) (lf 8523358271)) (node (lf 9150634525732254580904) (lf 8707655926492527198244) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260721))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 59926672416781) (lf 9150593961442522431532) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432077) (lf 9445777875628221857800) (lf 14027432077) (lf 14027432077)) (lf 2007219)) (node (node (lf 14295474323) (lf 13423018008) (lf 14295474323) (lf 14295474323)) (node (lf 105564995961004) (lf 1153057303420731400) (lf 105564995961004) (lf 105564995961004)) (node (lf 8389402709) (lf 9445804899425009385484) (lf 8389402709) (lf 8389402709)) (lf 16846119099)) (node (node (lf 10537361549) (lf 123157785346106) (lf 10537361549) (lf 10537361549)) (node (lf 9224227824150620029082) (lf 806234503990509600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132901) (lf 8560136011600552755226) (lf 130307766132901) (lf 130307766132901)) (lf 1157564759124213952)) (node (node (lf 125905692565667) (lf 6862963500321660567580) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325151) (lf 1153057309863182440) (lf 17114325151) (lf 17114325151)) (node (lf 1941613) (lf 130854501072956) (lf 1941613) (lf 1941613)) (lf 3309885))) (node (node (node (lf 1188972292462395396) (lf 3473791) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062952877965025444) (lf 1117015866312949856) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1712209) (lf 6493947545257412608012) (lf 1712209) (lf 1712209)) (lf 8389566549)) (node (node (lf 10671562903) (lf 136349911810076) (lf 10671562903) (lf 10671562903)) (node (lf 12685090997) (lf 792710503654096908) (lf 12685090997) (lf 12685090997)) (node (lf 17114554527) (lf 9445453619753585475598) (lf 17114554527) (lf 17114554527)) (lf 1153060609606975724)) (node (node (lf 10805829787) (lf 16913072252) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311925) (lf 1071944680231256096) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777123) (lf 8781388857392947822624) (lf 131407277777123) (lf 131407277777123)) (lf 3260685)) (node (node (lf 15503532199) (lf 9150449837458353291292) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744801) (lf 6493893499862860808200) (lf 141300197744801) (lf 141300197744801)) (node (lf 1135037413930598604) (lf 8781695110963702595632) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3244363))) (node (node (node (lf 1155211) (lf 15033524320) (lf 1155211) (lf 1155211)) (node (lf 131403519221927) (lf 9150621013826612281444) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 90169349013516) (lf 14430134419) (lf 14430134419)) (lf 1040503)) (node (node (lf 10268893321) (lf 117659019165736) (lf 10268893321) (lf 10268893321)) (node (lf 2023615) (lf 1152998479011143692) (lf 2023615) (lf 2023615)) (node (lf 6510223393) (lf 8781496933888400261134) (lf 6510223393) (lf 6510223393)) (lf 17114816751)) (node (node (lf 35736342749209) (lf 138553901154406) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557073053) (lf 1153019921904435236) (lf 106115557073053) (lf 106115557073053)) (node (lf 62129454227497) (lf 8781587015776552484896) (lf 62129454227497) (lf 62129454227497)) (lf 3244321)) (node (node (lf 57728186064937) (lf 7084324435803647606824) (lf 57728186064937) (lf 57728186064937)) (node (lf 15369674953) (lf 9445426594857286320136) (lf 15369674953) (lf 15369674953)) (lf 1144045712696983758) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3309933) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 6862999537914772619308) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794253) (lf 7674638242969750470664) (lf 1794253) (lf 1794253)) (lf 62129722499121)) (node (node (lf 927837190347636870) (lf 1116998270033264704) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62126769446953) (lf 16577003528) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967193) (lf 8560136003903971360780) (lf 8120967193) (lf 8120967193)) (lf 8389615707)) (node (node (lf 18143888236557) (lf 125356003328046) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 806234503587856410) (lf 16711688377) (lf 16711688377)) (node (lf 59930430971941) (lf 9445471640749164757018) (lf 59930430971941) (lf 59930430971941)) (lf 116061638510494949099438144)) (node (node (lf 11208532131) (lf 7896161310237346398232) (lf 11208532131) (lf 11208532131)) (node (lf 4228243487) (lf 1044949474772582480) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 8707800041680603316260) (lf 7449976939) (lf 7449976939)) (lf 3391797))) (node (node (node (lf 122887) (lf 3424633) (lf 122887) (lf 122887)) (node (lf 59927477723149) (lf 9297996781644673400884) (lf 59927477723149) (lf 59927477723149)) (node (lf 663631) (lf 5903597691702104670220) (lf 663631) (lf 663631)) (lf 2056419)) (node (node (lf 14295670937) (lf 136349643374616) (lf 14295670937) (lf 14295670937)) (node (lf 483379) (lf 720652909616037900) (lf 483379) (lf 483379)) (node (lf 1567320846489043028) (lf 6936669404126758780942) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70926889492541)) (node (node (lf 12684894365) (lf 116561118134336) (lf 12684894365) (lf 12684894365)) (node (lf 35738222026805) (lf 1112485875721568288) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443613413) (lf 8707800036183045177370) (lf 16443613413) (lf 16443613413)) (lf 3318163)) (node (node (lf 810742502202319010) (lf 9150359765465805717532) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 35738222010401) (lf 6051162634893771505672) (lf 35738222010401) (lf 35738222010401)) (node (lf 68727060930605) (lf 130855843250256) (lf 68727060930605) (lf 68727060930605)) (lf 3440961))) (node (node (node (lf 92919001325703) (lf 3309953) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709976289488437388) (lf 138551887888496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1513271053890756686) (lf 8707556834106585333772) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7852433461)) (node (node (lf 14429642899) (lf 102265185058846) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 936847138179645452) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1144037465285902494) (lf 8707601871202370748430) (lf 1144037465285902494) (lf 1144037465285902494)) (lf 1153060609204256956)) (node (node (lf 10805829775) (lf 14362214486) (lf 10805829775) (lf 10805829775)) (node (lf 68723570810925) (lf 12013830180) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076870068535266394278) (lf 127554087092256) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211535)) (node (node (lf 15503581351) (lf 8412670146501176623132) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728417) (lf 8707502788712033533960) (lf 141300197728417) (lf 141300197728417)) (node (lf 9298226494919463764140) (lf 8781695128555888640080) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211601))) (node (node (node (lf 1206980094170578948) (lf 1138800) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 1135033558256975974) (lf 131403384938639) (lf 131403384938639)) (node (lf 958549) (lf 8560027917512914272268) (lf 958549) (lf 958549)) (lf 2089207)) (node (node (lf 12416393353) (lf 11275206696) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 693632411363393550) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101206689) (lf 8707908115977032499214) (lf 15101206689) (lf 15101206689)) (lf 70927023841401)) (node (node (lf 53328528777241) (lf 138555109113976) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971885) (lf 16577429564) (lf 139100905971885) (lf 139100905971885)) (node (lf 13282160193960349040680) (lf 9445777888822361391136) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195173)) (node (node (lf 97318121824421) (lf 7822284270745919422504) (lf 97318121824421) (lf 97318121824421)) (node (lf 15302557896) (lf 6936696422425988169736) (lf 15302557896) (lf 15302557896)) (lf 9372022478413690945710) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123400) (lf 9298023798844391161900) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925327) (lf 8560136001704948105224) (lf 1925327) (lf 1925327)) (lf 70926083956785)) (node (node (lf 1237139) (lf 1144037459983581280) (lf 1237139) (lf 1237139)) (node (lf 11216124835161333678120) (lf 1112492471180820488) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1007707) (lf 8707800028486463782924) (lf 1007707) (lf 1007707)) (lf 17114833147)) (node (node (lf 1946378253) (lf 138550143057966) (lf 1946378253) (lf 1946378253)) (node (lf 9150449853405299277976) (lf 846775146571595802) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307766132963) (lf 127553684439066) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002305)) (node (node (lf 55528357437477) (lf 9150548914451132366872) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 1071971072536854608) (lf 12953575599) (lf 12953575599)) (node (lf 8255299691) (lf 114361021104176) (lf 8255299691) (lf 8255299691)) (lf 3408183))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 9150593972437638709312) (lf 103915728511117) (lf 103915728511117)) (node (lf 647183) (lf 6936615359831718608908) (lf 647183) (lf 647183)) (lf 1859763)) (node (node (lf 116560313385106) (lf 94568469331996) (lf 116560313385106) (lf 116560313385106)) (node (lf 1532083) (lf 738667308125552652) (lf 1532083) (lf 1532083)) (node (lf 1567320846488993820) (lf 8781343811501069385742) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 8389500989)) (node (node (lf 1302559) (lf 12885819456) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 1044923081459916832) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 8781695098869074690074) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211529)) (node (node (lf 1026919682631073957) (lf 7084360458003596869660) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 35737953509409) (lf 8559919828922833928200) (lf 35737953509409) (lf 35737953509409)) (node (lf 13429788191944845590572) (lf 140753058660456) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162439))) (node (node (node (lf 109961364447366) (lf 11275427880) (lf 109961364447366) (lf 109961364447366)) (node (lf 61026184060943) (lf 8412724220483030745172) (lf 61026184060943) (lf 61026184060943)) (node (lf 1008921229322191048) (lf 87970325725196) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16712114357)) (node (node (lf 18143619768329) (lf 139648580960286) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515687) (lf 1062926485121556492) (lf 1515687) (lf 1515687)) (node (lf 1843297) (lf 103363622961166) (lf 1843297) (lf 1843297)) (lf 14093889002893577470014)) (node (node (lf 12819095707) (lf 136354475212896) (lf 12819095707) (lf 12819095707)) (node (lf 95509714830349899516968988) (lf 1112492473059868708) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1908841) (lf 7674638256163890004000) (lf 1908841) (lf 1908841)) (lf 3326223)) (node (node (lf 22542605918217) (lf 9298185919634883772444) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197630113) (lf 6051225685288554807304) (lf 141300197630113) (lf 141300197630113)) (node (lf 62129856897071) (lf 8781713156148537688168) (lf 62129856897071) (lf 62129856897071)) (lf 3342673))) (node (node (node (lf 94568470126730) (lf 702645114081869848) (lf 94568470126730) (lf 94568470126730)) (node (lf 1071953480082833550) (lf 806221308240166920) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 712787) (lf 96766418878476) (lf 712787) (lf 712787)) (lf 8121131113)) (node (node (lf 32437673631771) (lf 105564659515436) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 806234502782550030) (lf 8120639541) (lf 8120639541)) (node (lf 6913040483) (lf 6051252716781923729434) (lf 6913040483) (lf 6913040483)) (lf 70927023808609)) (node (node (lf 10625756967207516225564) (lf 8264898033328603856920) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697964) (lf 16577790056) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608659657) (lf 103365099356196) (lf 128108608659657) (lf 128108608659657)) (lf 3375401)) (node (node (lf 128104984289447) (lf 1008916278968844328) (lf 128104984289447) (lf 128104984289447)) (node (lf 179227241070598) (lf 6493992579054663139336) (lf 179227241070598) (lf 179227241070598)) (lf 62129856946225) (lf 3539303)))) (node (node (node (node (lf 89070240874630) (lf 3359091) (lf 89070240874630) (lf 89070240874630)) (node (lf 26941055082509) (lf 7896161321232462676012) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925259) (lf 8781587002582412951560) (lf 1925259) (lf 1925259)) (lf 2023669)) (node (node (lf 10537345171) (lf 95667712540696) (lf 10537345171) (lf 10537345171)) (node (lf 106114751766697) (lf 1062947927477813256) (lf 106114751766697) (lf 106114751766697)) (node (lf 1794203) (lf 8781695091172493295628) (lf 1794203) (lf 1794203)) (lf 17114816747)) (node (node (lf 4093911069) (lf 12080513076) (lf 4093911069) (lf 4093911069)) (node (lf 105016045559963) (lf 1112503467505221658) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307497681061) (lf 7674638252865355120666) (lf 130307497681061) (lf 130307497681061)) (lf 141304224555201)) (node (node (lf 88255274378863047984037892) (lf 8412471988117571960860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325087) (lf 1112518865902731368) (lf 12819325087) (lf 12819325087)) (node (lf 16846266603) (lf 140749300564016) (lf 16846266603) (lf 16846266603)) (lf 3359035))) (node (node (node (lf 747680011046158471) (lf 3359103) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 130304812884133) (lf 1008923977697722454) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448463) (lf 9445372553860781031436) (lf 14027448463) (lf 14027448463)) (lf 8121131109)) (node (node (lf 2080579607) (lf 105563585773596) (lf 2080579607) (lf 2080579607)) (node (lf 11363464596172608782372) (lf 9395658764) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 17114603735) (lf 6936696425724523053070) (lf 17114603735) (lf 17114603735)) (lf 141304224719085)) (node (node (lf 34636831121423) (lf 15034024032) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860077) (lf 1062947929088426016) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274535) (lf 90170691190816) (lf 7047274535) (lf 7047274535)) (lf 3326217)) (node (node (lf 6912598055) (lf 9297996768450533867548) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241696) (lf 5682236760618164142088) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104127639725) (lf 8560226095687728234544) (lf 139104127639725) (lf 139104127639725)) (lf 3293511))) (node (node (node (lf 1138699) (lf 12886040640) (lf 1138699) (lf 1138699)) (node (lf 11142328850567662002214) (lf 9298185957018279116896) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 123159329734856) (lf 8560009903114404757516) (lf 123159329734856) (lf 123159329734856)) (lf 16443547861)) (node (node (lf 2214797321) (lf 102265856147496) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 1071933684510515212) (lf 1466535) (lf 1466535)) (node (lf 8657838161) (lf 130851414065166) (lf 8657838161) (lf 8657838161)) (lf 17249067259)) (node (node (lf 1318945) (lf 138553766936676) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 1062939679261089828) (lf 139100906021037) (lf 139100906021037)) (node (lf 66528037642343) (lf 8560136014899087638560) (lf 66528037642343) (lf 66528037642343)) (lf 3440927)) (node (node (lf 57727649128485) (lf 1144000075715706908) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933327044768) (lf 7674539163777948139528) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 110621361578709332567834702) (lf 3195229))) (node (node (node (lf 1171471) (lf 1116978478823964700) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 806229004821676040) (lf 1450033) (lf 1450033)) (node (lf 8120885333) (lf 129751768203276) (lf 8120885333) (lf 8120885333)) (lf 141303956185273)) (node (node (lf 85232590957988797898440714) (lf 11543642156) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825541145) (lf 1112485874513608718) (lf 3825541145) (lf 3825541145)) (node (lf 15504023779) (lf 8560009910810986151962) (lf 15504023779) (lf 15504023779)) (lf 70926889590897)) (node (node (lf 123708011454621) (lf 8264916047727113371672) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 16577822828) (lf 1564735) (lf 1564735)) (node (lf 136904835899561) (lf 130852890460196) (lf 136904835899561) (lf 136904835899561)) (lf 3457327)) (node (node (lf 128104984289445) (lf 954855487496159272) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638012041) (lf 8781388844198808289288) (lf 15638012041) (lf 15638012041)) (lf 70926084202577) (lf 3342697))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 286725) (lf 286725)) (node (lf 128105521225897) (lf 1035920280788975656) (lf 128105521225897) (lf 128105521225897)) (node (lf 876635) (lf 129751499767816) (lf 876635) (lf 876635)) (lf 62129722695729)) (node (node (lf 96217938911367) (lf 1116985075893731368) (lf 96217938911367) (lf 96217938911367)) (node (lf 62126769446959) (lf 9127223304) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120967253) (lf 8707655913298387664908) (lf 8120967253) (lf 8120967253)) (lf 1153058410315186360)) (node (node (lf 8043618171440365453450) (lf 13423198254) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 1062927585371848718) (lf 16711622837) (lf 16711622837)) (node (lf 15772442787) (lf 7674584209669826576410) (lf 15772442787) (lf 15772442787)) (lf 70926620958785)) (node (node (lf 1008911880453079196) (lf 109961364242456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341807) (lf 1062947930162167856) (lf 4228341807) (lf 4228341807)) (node (lf 1117020816129196200) (lf 8781442902787499622436) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3309873))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 1035922479812231212) (lf 33538124849165) (lf 33538124849165)) (node (lf 1941709) (lf 8781713103371979554824) (lf 1941709) (lf 1941709)) (lf 2056439)) (node (node (lf 14295670931) (lf 123155503644696) (lf 14295670931) (lf 14295670931)) (node (lf 105564995961000) (lf 1112467182681440268) (lf 105564995961000) (lf 105564995961000)) (node (lf 6510256157) (lf 6051225688587089690638) (lf 6510256157) (lf 6510256157)) (lf 2072701)) (node (node (lf 12684861595) (lf 12483166266) (lf 12684861595) (lf 12684861595)) (node (lf 1126003273486450842) (lf 12013797408) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16443580645) (lf 8707709964190497603610) (lf 16443580645) (lf 16443580645)) (lf 1157564758855778496)) (node (node (lf 125906229436579) (lf 7084324429206577840156) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 1112519965682810988) (lf 1581121) (lf 1581121)) (node (lf 68727060930667) (lf 140750105870396) (lf 68727060930667) (lf 68727060930667)) (lf 3350935))) (node (node (node (lf 9740061028098481635332) (lf 3539327) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062946280693858444) (lf 126457259884646) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513271053890756686) (lf 6936669403027247153164) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389566517)) (node (node (lf 10268893319) (lf 138548935098396) (lf 10268893319) (lf 10268893319)) (node (lf 12416622757) (lf 792710508217499660) (lf 12416622757) (lf 12416622757)) (node (lf 17114521759) (lf 90169483231246) (lf 17114521759) (lf 17114521759)) (lf 1153060609606975676)) (node (node (lf 88521357582479) (lf 14227996756) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221912093) (lf 1112519960582537248) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407277777063) (lf 96767761055776) (lf 131407277777063) (lf 131407277777063)) (lf 3293453)) (node (node (lf 11745419427) (lf 1035937875927810076) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 6936615357632695353352) (lf 106115557171377) (lf 106115557171377)) (node (lf 1135037413930598572) (lf 8781713125362212110384) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260747))) (node (node (node (lf 1171595) (lf 15301959780) (lf 1171595) (lf 1171595)) (node (lf 105015240155279) (lf 1117018059967430756) (lf 105015240155279) (lf 105015240155279)) (node (lf 981902380739747986) (lf 6493992581253686394892) (lf 981902380739747986) (lf 981902380739747986)) (lf 974951)) (node (node (lf 88520954929289) (lf 123156577386536) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 1153019920293822476) (lf 1368215) (lf 1368215)) (node (lf 8657838113) (lf 8560226076996030562318) (lf 8657838113) (lf 8657838113)) (lf 17114718399)) (node (node (lf 53328528793625) (lf 16643981424) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472877) (lf 12013928496) (lf 139101174472877) (lf 139101174472877)) (node (lf 66527500738601) (lf 9445669802431304302624) (lf 66527500738601) (lf 66527500738601)) (lf 3277089)) (node (node (lf 57727649128457) (lf 774711502401011752) (lf 57727649128457) (lf 57727649128457)) (node (lf 15369674957) (lf 6051252706886319079432) (lf 15369674957) (lf 15369674957)) (lf 1076488969238724782) (lf 3514795)))) (node (node (node (node (lf 9518673074317735018500) (lf 3342701) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8560118009301034123428) (lf 7084360466799689891884) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925325) (lf 8560081958509419560968) (lf 1925325) (lf 1925325)) (lf 70926084153425)) (node (node (lf 927837191354310794) (lf 1144019867797536832) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11215908654132681343016) (lf 806241099449761800) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1549304248956272664) (lf 8707709956493916209164) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8389615675)) (node (node (lf 33537319477275) (lf 126455514972206) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 12013748250) (lf 12416524441) (lf 12416524441)) (node (lf 107598678076773038304280612) (lf 96767358402586) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 116061638501487749844697152)) (node (node (lf 15235063971) (lf 8265096191712208519192) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 1112516665268830288) (lf 8523341871) (lf 8523341871)) (node (lf 7315742819) (lf 9445669804630327558180) (lf 7315742819) (lf 7315742819)) (lf 3424565))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 9298023803242437673012) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 6051171644292049518604) (lf 7449747535) (lf 7449747535)) (lf 2056403)) (node (node (lf 14295670941) (lf 138548666662936) (lf 14295670941) (lf 14295670941)) (node (lf 417827) (lf 806232303625043980) (lf 417827) (lf 417827)) (node (lf 1567305452923551772) (lf 7674539167076483022862) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 8658067517)) (node (node (lf 103914654638221) (lf 117660629778496) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026797) (lf 1112492472791433248) (lf 35738222026797) (lf 35738222026797)) (node (lf 134706081079461) (lf 8781587012478017601562) (lf 134706081079461) (lf 134706081079461)) (lf 3547567)) (node (node (lf 1026915284316102818) (lf 9297933718055750565916) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738221944865) (lf 76974940848136) (lf 35738221944865) (lf 35738221944865)) (node (lf 13429788193594314408036) (lf 140751448047696) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473729))) (node (node (node (lf 110512261111943) (lf 10201686040) (lf 110512261111943) (lf 110512261111943)) (node (lf 1433647) (lf 139651399532656) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756686) (lf 8781343810401557757964) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980582645)) (node (node (lf 10671546503) (lf 105563719991326) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123072213014) (lf 1112503466565697548) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1144037465285836958) (lf 8781388847497343172622) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 2089087)) (node (node (lf 12819112095) (lf 138552827412566) (lf 12819112095) (lf 12819112095)) (node (lf 68723570810909) (lf 16577232932) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108013067185963174) (lf 129753110380576) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3244303)) (node (node (lf 15503515783) (lf 8412724189696705167388) (lf 15503515783) (lf 15503515783)) (node (lf 106115288670369) (lf 8781289765007005958152) (lf 106115288670369) (lf 106115288670369)) (node (lf 1135037413527748780) (lf 9445777915210640457808) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3244369))) (node (node (node (lf 1206988890263601156) (lf 16644137080) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131404458745999) (lf 1135043453861691504) (lf 131404458745999) (lf 131404458745999)) (node (lf 1745107) (lf 8707601870102859120652) (lf 1745107) (lf 1745107)) (lf 2023655)) (node (node (lf 101715631349897) (lf 136350717116456) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 806229005224329230) (lf 1515577) (lf 1515577)) (node (lf 17248821409) (lf 8781695092272004923406) (lf 17248821409) (lf 17248821409)) (lf 70927023841393)) (node (node (lf 53330676293661) (lf 139654620758136) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971869) (lf 13960110160) (lf 139100905971869) (lf 139100905971869)) (node (lf 13282196226605860044840) (lf 8781713116566119088160) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3227941)) (node (node (lf 92919941079177) (lf 7896071247040891846696) (lf 92919941079177) (lf 92919941079177)) (node (lf 15302557900) (lf 8560009900915381501960) (lf 15302557900) (lf 15302557900)) (lf 62129856946281) (lf 3408231)))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034107016) (lf 1035937877001551916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1695883) (lf 8781496930589865377800) (lf 1695883) (lf 1695883)) (lf 111225898279995991730552880)) (node (node (lf 1269907) (lf 136348770959472) (lf 1269907) (lf 1269907)) (node (lf 11216124835161333661736) (lf 936847137911209992) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 745499) (lf 8781587004781436207116) (lf 745499) (lf 745499)) (lf 16980599019)) (node (node (lf 4093878299) (lf 102266661453876) (lf 4093878299) (lf 4093878299)) (node (lf 1531963) (lf 936833390257528858) (lf 1531963) (lf 1531963)) (node (lf 15638241507) (lf 129752707727386) (lf 15638241507) (lf 15638241507)) (lf 141304358772929)) (node (node (lf 55528894308389) (lf 9150593950447406153752) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575583) (lf 1112519963803762768) (lf 12953575583) (lf 12953575583)) (node (lf 13355992209000642732130) (lf 127555160834096) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 130304812916909) (lf 1116998268758130752) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731087) (lf 8559928838321111941132) (lf 7449731087) (lf 7449731087)) (lf 1728691)) (node (node (lf 116560313417874) (lf 95667980976156) (lf 116560313417874) (lf 116560313417874)) (node (lf 1466531) (lf 806234502648332300) (lf 1466531) (lf 1466531)) (node (lf 15101288663) (lf 6051252710184853962766) (lf 15101288663) (lf 15101288663)) (lf 114852675792889672658419772)) (node (node (lf 18144022454287) (lf 136352327729216) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064504349) (lf 1044933530578911264) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 8781713113267584204826) (lf 1892455) (lf 1892455)) (lf 3227913)) (node (node (lf 1368103) (lf 9297969746852769595420) (lf 1368103) (lf 1368103)) (node (lf 70922862534705) (lf 8707493781512778776584) (lf 70922862534705) (lf 70922862534705)) (node (lf 13429788193594314358828) (lf 130857722298476) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211591))) (node (node (node (lf 109962438189190) (lf 11543863340) (lf 109962438189190) (lf 109962438189190)) (node (lf 61026049777679) (lf 9150593983432754987092) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912791199944) (lf 6493974566855176880140) (lf 114912791199944) (lf 114912791199944)) (lf 16980549861)) (node (node (lf 2214797335) (lf 94569274638376) (lf 2214797335) (lf 2214797335)) (node (lf 1515671) (lf 1062947927746248716) (lf 1515671) (lf 1515671)) (node (lf 794705) (lf 114358739402766) (lf 794705) (lf 794705)) (lf 14093889002893308969022)) (node (node (lf 10671546511) (lf 139653010145376) (lf 10671546511) (lf 10671546511)) (node (lf 106115557187757) (lf 936847139790258212) (lf 106115557187757) (lf 106115557187757)) (node (lf 62129454243941) (lf 8560081971703559094304) (lf 62129454243941) (lf 62129454243941)) (lf 3162395)) (node (node (lf 26940786663433) (lf 9150620974244193681436) (lf 26940786663433) (lf 26940786663433)) (node (lf 7121298999747529801888) (lf 84671522357256) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826572574767) (lf 9445795942803289505896) (lf 69826572574767) (lf 69826572574767)) (lf 3227993))) (node (node (node (lf 112160656171146) (lf 864776899690758172) (lf 112160656171146) (lf 112160656171146)) (node (lf 1071961176731410574) (lf 1112466082901360648) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 712727) (lf 103363488743436) (lf 712727) (lf 712727)) (lf 8658034793)) (node (node (lf 50029859659795) (lf 13423181868) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362543145) (lf 1112479277443743758) (lf 4362543145) (lf 4362543145)) (node (lf 7181475939) (lf 87971265249306) (lf 7181475939) (lf 7181475939)) (lf 70927023808577)) (node (node (lf 10625756967207516209176) (lf 756688307798474776) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401697948) (lf 15838576691) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108608659625) (lf 114360215797796) (lf 128108608659625) (lf 128108608659625)) (lf 3457321)) (node (node (lf 128104447402121) (lf 1035937876733116456) (lf 128104447402121) (lf 128104447402121)) (node (lf 1468229559387799558) (lf 6936714436824497684488) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 70926084202601) (lf 3211625)))) (node (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 8265096202707324796972) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053962173398220938) (lf 9445669789237164769288) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 2056437)) (node (node (lf 12147957907) (lf 98966247473176) (lf 12147957907) (lf 12147957907)) (node (lf 864788446912544936) (lf 1071955126732570632) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569883) (lf 9445777877827245113356) (lf 14698569883) (lf 14698569883)) (lf 17114816731)) (node (node (lf 4093878285) (lf 138550545711156) (lf 4093878285) (lf 4093878285)) (node (lf 138001394393243) (lf 1062947928685772826) (lf 138001394393243) (lf 138001394393243)) (node (lf 15369789605) (lf 8560081968405024210970) (lf 15369789605) (lf 15369789605)) (lf 141303956119745)) (node (node (lf 88255274414894044026257412) (lf 8486258964412544385052) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325179) (lf 1071984266676387944) (lf 17114325179) (lf 17114325179)) (node (lf 16040943843) (lf 114361826410556) (lf 16040943843) (lf 16040943843)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1035945575461994582) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958095) (lf 5903651734897633214476) (lf 1958095) (lf 1958095)) (lf 8121131093)) (node (node (lf 5838675991) (lf 123155772080156) (lf 5838675991) (lf 5838675991)) (node (lf 11363716799950966136882) (lf 12013633548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101255839) (lf 8560009904213916385294) (lf 15101255839) (lf 15101255839)) (lf 141304224719037)) (node (node (lf 17044242358287) (lf 15436677222) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860061) (lf 1112518861070893088) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927779) (lf 6493992592248802672672) (lf 7449927779) (lf 7449927779)) (lf 3178765)) (node (node (lf 11342766243) (lf 8265006121918684200988) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268019740704) (lf 5903597689503081414664) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139104127590605) (lf 8707800048277673082928) (lf 139104127590605) (lf 139104127590605)) (lf 3342663))) (node (node (node (lf 106507) (lf 1638539) (lf 106507) (lf 106507)) (node (lf 91277957943850287122137102) (lf 1117015860944175200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839167571) (lf 8707583855704349605900) (lf 5839167571) (lf 5839167571)) (lf 16443547829)) (node (node (lf 3825475609) (lf 105564391079976) (lf 3825475609) (lf 3825475609)) (node (lf 1466519) (lf 1071955127001006092) (lf 1466519) (lf 1466519)) (node (lf 6510223393) (lf 8560081961807954444302) (lf 6510223393) (lf 6510223393)) (lf 17249067247)) (node (node (lf 18144022470681) (lf 139653278580836) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021021) (lf 1062947929356861476) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129454243881) (lf 8707709967489032486944) (lf 62129454243881) (lf 62129454243881)) (lf 3490079)) (node (node (lf 31338833158153) (lf 9298275991627431346204) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602263833815416992) (lf 8559982879317617229832) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 110620845065368920025317422) (lf 3277149))) (node (node (node (lf 9961448981879698046982) (lf 1144000076588236828) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 26941189365801) (lf 1112477078017802248) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167513) (lf 130851279847436) (lf 5839167513) (lf 5839167513)) (lf 1153058410315284712)) (node (node (lf 102815008792731) (lf 136350985551916) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 846754803257671694) (lf 8120639529) (lf 8120639529)) (node (lf 15772459235) (lf 8707583863400931000346) (lf 15772459235) (lf 15772459235)) (lf 70926889590849)) (node (node (lf 123708011454617) (lf 9150359763266782461976) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 16577839214) (lf 4362592315) (lf 4362592315)) (node (lf 136904835670185) (lf 140748495257636) (lf 136904835670185) (lf 136904835670185)) (lf 3506479)) (node (node (lf 101716168319113) (lf 963862686750916648) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 96766150443016) (lf 128107132035209) (lf 128107132035209)) (lf 70926084202545) (lf 3391851))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 128104984289417) (lf 9150620980841263448104) (lf 128104984289417) (lf 128104984289417)) (node (lf 1486246157188972554) (lf 130851011411976) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 70926084186193)) (node (node (lf 783713206178758790) (lf 963869285632622644) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416605737) (lf 12013600776) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510256153) (lf 8781442889593360089100) (lf 6510256153) (lf 6510256153)) (lf 8523849851)) (node (node (lf 8043618172539877081226) (lf 117659421818926) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 1112518859862933518) (lf 12953526441) (lf 12953526441)) (node (lf 1053968771944571042) (lf 8707601877799440515098) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 116061638510497148659695712)) (node (node (lf 1008911880453079192) (lf 1117002668952191000) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 1112518862144634928) (lf 4228341791) (lf 4228341791)) (node (lf 1117020815994978472) (lf 8707709969688055742500) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3326257))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 59927477723173) (lf 1135001672419770412) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679501) (lf 9445795890026731372552) (lf 1679501) (lf 1679501)) (lf 2023651)) (node (node (lf 12147990681) (lf 126454038577176) (lf 12147990681) (lf 12147990681)) (node (lf 105564995944616) (lf 806229005090111500) (lf 105564995944616) (lf 105564995944616)) (node (lf 8389402653) (lf 84671925010446) (lf 8389402653) (lf 8389402653)) (lf 8389615725)) (node (node (lf 103914386186381) (lf 138550948364346) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126004372998078618) (lf 10738393120) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134705812644005) (lf 8781496940485470027802) (lf 134705812644005) (lf 134705812644005)) (lf 1157563659344150720)) (node (node (lf 125905692598437) (lf 8264916049926136627228) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356260897) (lf 5239505895649074839560) (lf 35738356260897) (lf 35738356260897)) (node (lf 59930565189677) (lf 127557308317776) (lf 59930565189677) (lf 59930565189677)) (lf 3375425))) (node (node (node (lf 1188972293469052934) (lf 3178881) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877965025420) (lf 1117019164847833190) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 184724396580942) (lf 7674539165976971395084) (lf 184724396580942) (lf 184724396580942)) (lf 7852564565)) (node (node (lf 14429659287) (lf 139648446742556) (lf 14429659287) (lf 14429659287)) (node (lf 12685058213) (lf 1112485874379390988) (lf 12685058213) (lf 12685058213)) (node (lf 1144037465285902542) (lf 6493992582353198022670) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 1153060609606910140)) (node (node (lf 10805829783) (lf 138552693194836) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311901) (lf 1153019921635999776) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407143526567) (lf 103364830920736) (lf 131407143526567) (lf 131407143526567)) (lf 3326221)) (node (node (lf 15503515811) (lf 1117002669220626460) (lf 15503515811) (lf 15503515811)) (node (lf 106115557105825) (lf 7674485120582419595272) (lf 106115557105825) (lf 106115557105825)) (node (lf 1067481769849749676) (lf 8781695117560772362300) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3342667))) (node (node (node (lf 1269899) (lf 15436177510) (lf 1269899) (lf 1269899)) (node (lf 131404458762415) (lf 1135032458745348196) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 6936714439023520940044) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 10805780617) (lf 125355600674856) (lf 10805780617) (lf 10805780617)) (node (lf 2023591) (lf 1152998479011700748) (lf 2023591) (lf 2023591)) (node (lf 70925010214945) (lf 8707800029585975410702) (lf 70925010214945) (lf 70925010214945)) (lf 9445881521099734106302)) (node (node (lf 53330676293663) (lf 16912449648) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472861) (lf 16577331248) (lf 139101174472861) (lf 139101174472861)) (node (lf 66528037642281) (lf 8707908125872637149216) (lf 66528037642281) (lf 66528037642281)) (lf 3293473)) (node (node (lf 89464347826477860678582308) (lf 7084360464600666636328) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14228750536) (lf 87970057289736) (lf 14228750536) (lf 14228750536)) (lf 1144045712696787118) (lf 3375461)))) (node (node (node (node (lf 1138823) (lf 3211631) (lf 1138823) (lf 1138823)) (node (lf 8560081976655523119240) (lf 9297969755648862617644) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679499) (lf 8707655911099364409352) (lf 1679499) (lf 1679499)) (lf 70926084153393)) (node (node (lf 7600842271574514024582) (lf 123152819290123) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11216124826914795126824) (lf 1112485874110955528) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1549304248956256280) (lf 8781496932788888633356) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8523833403)) (node (node (lf 2214830107) (lf 11677859886) (lf 2214830107) (lf 2214830107)) (node (lf 16711622825) (lf 16577151002) (lf 16711622825) (lf 16711622825)) (node (lf 13134604255219359170596) (lf 103364428267546) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141304359002361)) (node (node (lf 1017911383462019235) (lf 9150539907251877609496) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523341855) (lf 1062963873282097232) (lf 8523341855) (lf 8523341855)) (node (lf 8255283307) (lf 8781713118765142343716) (lf 8255283307) (lf 8255283307)) (lf 3473717))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 109964048597056) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465167) (lf 78074720927756) (lf 5436465167) (lf 5436465167)) (lf 2056371)) (node (node (lf 98966516727954) (lf 86871887822876) (lf 98966516727954) (lf 98966516727954)) (node (lf 417811) (lf 720652914179440652) (lf 417811) (lf 417811)) (node (lf 1567320846489042972) (lf 8559982882616152113166) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 8389566573)) (node (node (lf 12684861581) (lf 123158187999296) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026781) (lf 936847139521822752) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676901) (lf 9445669799132769419290) (lf 15906676901) (lf 15906676901)) (lf 3383707)) (node (node (lf 1026919682362613922) (lf 783712104586002460) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 70922862567473) (lf 6493884492663606050824) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429734148749317144620) (lf 129757942218856) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522881))) (node (node (node (lf 110512261243017) (lf 10470121500) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189316623) (lf 8265105231896812109908) (lf 26941189316623) (lf 26941189316623)) (node (lf 184725470445649) (lf 9445426597056309575692) (lf 184725470445649) (lf 184725470445649)) (lf 16712114405)) (node (node (lf 14429708439) (lf 123155906297886) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 1044933529236733964) (lf 1515699) (lf 1515699)) (node (lf 1144037465017401502) (lf 9445471634152094990350) (lf 1144037465017401502) (lf 1144037465017401502)) (lf 14093889002893577470062)) (node (node (lf 10671579287) (lf 126458870415456) (lf 10671579287) (lf 10671579287)) (node (lf 68723570745373) (lf 792723697793630244) (lf 68723570745373) (lf 68723570745373)) (node (lf 1108016365787996326) (lf 130852622024736) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3260687)) (node (node (lf 8486285992611741450374) (lf 8486529180390187106332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695665) (lf 9445372551661757775880) (lf 141300197695665) (lf 141300197695665)) (node (lf 1957999) (lf 8781713142954398154832) (lf 1957999) (lf 1957999)) (lf 3260753))) (node (node (node (lf 1206988891270258698) (lf 16912572540) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 855780697969049742) (lf 1144050653250650224) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 2007253) (lf 8781388846397831544844) (lf 2007253) (lf 2007253)) (lf 2023639)) (node (node (lf 828750302635278472) (lf 138549740404776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362543157) (lf 806232303759261710) (lf 4362543157) (lf 4362543157)) (node (lf 141302345375905) (lf 9445777878926756741134) (lf 141302345375905) (lf 141302345375905)) (lf 70927023841345)) (node (node (lf 53330676293657) (lf 139654889193596) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905906333) (lf 16577593424) (lf 139100905906333) (lf 139100905906333)) (node (lf 13282196226605860028456) (lf 9445795903220870905888) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3309861)) (node (node (lf 128104447402149) (lf 9150449844055423057960) (lf 128104447402149) (lf 128104447402149)) (node (lf 179227241136206) (lf 8707583853505326350344) (lf 179227241136206) (lf 179227241136206)) (lf 70926084202605) (lf 3424615)))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 109962706419756) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 8560226073697495678984) (lf 1925339) (lf 1925339)) (lf 958563)) (node (node (lf 1728659) (lf 1144050654123114616) (lf 1728659) (lf 1728659)) (node (lf 97318524526761) (lf 1044933528968298504) (lf 97318524526761) (lf 97318524526761)) (node (lf 1794259) (lf 9445669791436188024844) (lf 1794259) (lf 1794259)) (lf 16980599003)) (node (node (lf 33537319477261) (lf 105565196386356) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104751533025091634) (lf 936847139119169562) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 128108474425509) (lf 130852219371546) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751841)) (node (node (lf 88253503491431971867082756) (lf 6346436651858344083484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 1153035865829670992) (lf 17114341567) (lf 17114341567)) (node (lf 16040960235) (lf 129754184122416) (lf 16040960235) (lf 16040960235)) (lf 3473719))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 1135012667536048192) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712335) (lf 8707502790911056789516) (lf 1712335) (lf 1712335)) (lf 9224480056518695862450)) (node (node (lf 116560313417880) (lf 98966515908636) (lf 116560313417880) (lf 116560313417880)) (node (lf 1466515) (lf 738667312688955404) (lf 1466515) (lf 1466515)) (node (lf 17114603739) (lf 87970459942926) (lf 17114603739) (lf 17114603739)) (lf 141304224768237)) (node (node (lf 34636831121435) (lf 138551351017536) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860085) (lf 1044923082466983968) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274595) (lf 9445795899922336022554) (lf 7047274595) (lf 7047274595)) (lf 3260681)) (node (node (lf 3154452519) (lf 7084387479601361141788) (lf 3154452519) (lf 3154452519)) (node (lf 70922862469153) (lf 8781280757807751200776) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104127639781) (lf 140753327095916) (lf 139104127639781) (lf 139104127639781)) (lf 3227975))) (node (node (node (lf 900812294652502150) (lf 12080734260) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61027123585039) (lf 9298185950421209350228) (lf 61027123585039) (lf 61027123585039)) (node (lf 123159329751244) (lf 6936696424625011425292) (lf 123159329751244) (lf 123159329751244)) (lf 16980549845)) (node (node (lf 1677910025) (lf 95668786282536) (lf 1677910025) (lf 1677910025)) (node (lf 2023609) (lf 1062926485860220940) (lf 2023609) (lf 2023609)) (node (lf 1056865) (lf 127552879132686) (lf 1056865) (lf 1056865)) (lf 14093884496544902529086)) (node (node (lf 12819095695) (lf 15301738596) (lf 12819095695) (lf 12819095695)) (node (lf 106115557187741) (lf 1112503468176310308) (lf 106115557187741) (lf 106115557187741)) (node (lf 66527500755045) (lf 8707655924293503942688) (lf 66527500755045) (lf 66527500755045)) (lf 3195163)) (node (node (lf 57727112241161) (lf 1116978477548830748) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445602264933595545760) (lf 6493947543058389352456) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61030076833839) (lf 9445804950002544263272) (lf 61030076833839) (lf 61030076833839)) (lf 3277145))) (node (node (node (lf 112161729912970) (lf 963856091493089308) (lf 112161729912970) (lf 112161729912970)) (node (lf 8781505959783715618958) (lf 806222407751811080) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135254360342678) (lf 114358605185036) (lf 135254360342678) (lf 135254360342678)) (lf 8121032761)) (node (node (lf 85232590831888008332066826) (lf 117659287601196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 12013649934) (lf 4362543129) (lf 4362543129)) (node (lf 7181492323) (lf 6936696432321592819738) (lf 7181492323) (lf 7181492323)) (lf 70927023743041)) (node (node (lf 106113677910169) (lf 7822194189957278826520) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298010295745849426076) (lf 15839158380) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136904835915977) (lf 127554355527716) (lf 136904835915977) (lf 136904835915977)) (lf 3408175)) (node (node (lf 101716705222821) (lf 109962437984296) (lf 101716705222821) (lf 101716705222821)) (node (lf 15638077641) (lf 8560027915313891016712) (lf 15638077641) (lf 15638077641)) (lf 62129856913489) (lf 3228009)))) (node (node (node (node (lf 2483101701) (lf 3424627) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350157) (lf 9150539918246993887276) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712333) (lf 8707908112678497615880) (lf 1712333) (lf 1712333)) (lf 2007267)) (node (node (lf 14295441555) (lf 102264782405656) (lf 14295441555) (lf 14295441555)) (node (lf 864788446912544936) (lf 1112519958971924488) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16846119067) (lf 8781713105571002810380) (lf 16846119067) (lf 16846119067)) (lf 17114816699)) (node (node (lf 10805813403) (lf 139650057355316) (lf 10805813403) (lf 10805813403)) (node (lf 855787295844221082) (lf 1112518860668239898) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 134706081112293) (lf 8707655920994969059354) (lf 134706081112293) (lf 134706081112293)) (lf 1157564759124410592)) (node (node (lf 88255274414894044227608580) (lf 9150341751067296202780) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819226783) (lf 1112519965414375528) (lf 12819226783) (lf 12819226783)) (node (lf 16846282987) (lf 127555966140476) (lf 16846282987) (lf 16846282987)) (lf 3522875))) (node (node (node (lf 9740061028098481635332) (lf 3408255) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884109) (lf 117661166862422) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695887) (lf 6051225687487578062860) (lf 1695887) (lf 1695887)) (lf 8121131061)) (node (node (lf 5838725143) (lf 125354795368476) (lf 5838725143) (lf 5838725143)) (node (lf 11363716797751741530148) (lf 9396215820) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 17114603727) (lf 8707583856803861233678) (lf 17114603727) (lf 17114603727)) (lf 141304224653501)) (node (node (lf 10551816850933027127318) (lf 1638512) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 35738221977645) (lf 1071944679626792992) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449927719) (lf 7674584212968361459744) (lf 7449927719) (lf 7449927719)) (lf 3195149)) (node (node (lf 11745435815) (lf 8412580074508629049372) (lf 11745435815) (lf 11745435815)) (node (lf 106115691323553) (lf 6051171642093026263048) (lf 106115691323553) (lf 106115691323553)) (node (lf 139104127590573) (lf 8781587024572645507120) (lf 139104127590573) (lf 139104127590573)) (lf 3162443))) (node (node (node (lf 122891) (lf 14228217940) (lf 122891) (lf 122891)) (node (lf 11142328850567594819598) (lf 1135030259722092640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150867) (lf 8781370831999322030092) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 3825410057) (lf 13423149096) (lf 3825410057) (lf 3825410057)) (node (lf 1564839) (lf 1071933685114978316) (lf 1564839) (lf 1564839)) (node (lf 8657838113) (lf 8707655914397899292686) (lf 8657838113) (lf 8657838113)) (lf 141304358887615)) (node (node (lf 35736342749213) (lf 15435956326) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138605) (lf 1062939679999754276) (lf 106115557138605) (lf 106115557138605)) (node (lf 66527500754985) (lf 8781496943784004911136) (lf 66527500754985) (lf 66527500754985)) (lf 3178785)) (node (node (lf 57728185999397) (lf 9372080982320913285148) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295867593) (lf 8707556831907562078216) (lf 14295867593) (lf 14295867593)) (lf 110621361578709332567638062) (lf 3293533))) (node (node (node (lf 9961593097067773902854) (lf 109962438205480) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62125695688749) (lf 738665109102297096) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120967255) (lf 140746884644876) (lf 8120967255) (lf 8120967255)) (lf 9445854497302812360888)) (node (node (lf 120407194837147) (lf 138550008840236) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 1112492471583473678) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 90170288537626) (lf 15369789603) (lf 15369789603)) (lf 70926889525313)) (node (node (lf 864779649745649816) (lf 963880281621315608) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 17181335680) (lf 4362592303) (lf 4362592303)) (node (lf 1117020816129425576) (lf 6936768495413189017636) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178801)) (node (node (lf 128105521160357) (lf 8486529186987256873000) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557309112456) (lf 103363220307976) (lf 127557309112456) (lf 127557309112456)) (lf 62129856716849) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p31471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6600788710702056c0338065018605641cd88590d1e198c02d886f06f60b8c26286d310760c6441e884f0f4e399a262c6e902ce397a1c7c06700ca13121c0c00f0702216c6cd805b0832105426888710dea19bc730886d02ce21ba1c0c00f08321054266885b1cc21ba402d815b00ce018c428889310de0e04098835d0e2e02a4053832910b221b442f885705f218f46ee833d8f520af2007c38f00b6003c2d5886f0e220cf22d5c00f09d2016c4378d9b0cd6059c72a886c871f003c2608e6110b50cf60ad84f082cf0c4470740f380ce01941ca80cf02b1003e007885a80b7016c43180f302ce0cf4426416785ee02a40b3433d80ca056c033816510a20e540ac80cf0902218217bc319109d059e02d88630946217a079c05b02b6218c42d8701001e059c0b7816d109a39ac427405b80b60bdc42d405b867a03cc6cd815b07b20e3c1ed82e3072e016c2d58871109e1bac729886d0ca21a022d5c15d1099016e18c838f067a03cc0ad83db072e03441ec8d9b05ee134c0ba8761106a1cfc2d5813500c6019c62186a50836103c02d86a91a3e01ac0378021042e340429785ca8b57366c35280650d52337c2d5887d0dda21e22d5c41b081e0d8c2e4438f81e6366c185830910da2134375887109760d562418860867b192c42840f385ee03cc42d431980ce018c0878119188503ce38e87150dd2192c0ad806700c62144438886b10da198c1c786870c721b4c41d883f107a20e441b879d06aa04c440d884f10b20cf415580f306310d5619486b50b5621541b18355109e216408782ab0631192e17b815b00ce019425e864b10c2216c1ca871d02b221b406184831099192e0ad82f70c96216a736c06700ca398e16a82d102b1192e03380651cc50bde17b8d9b0dde192c26088708c97192c42842f78dd2192c0ad806700c6214426088710cc61a1c73683830da6213441d816905ee20f442787a702620ca41dc4e6d90e21a1c331806702b60194061815906f60e6c42c8e6b0da60aac198884f107e20e43ce810f063139ae0338065018605641bd88711cce198c34386d30f4e39a641e883a8c970e940ad806700c604cc1c08e690dd2398444981310652029c054885710be0bbc32582bd0f520ee2734cd9b0dfe21aa733c06700ca030c053815910ae0e6c1ca88591bba216a732c7b31005398e1ca83db05aa05624c7cdef0e79222e2be888a88bf117c23b44c5873e09bc1728158802f1edc412874c801f056c0338017001e10540328167098a0e8c0ac898f10c605bc426416790a2059c4314e6190a2058c426478d905a1e323cdc83d0f35224e427889310a12f460898bd09cbf216c43686f510e138ce0e1854c8a27144c31b478b8f160af237cc3a10bc91bce37986f89c03079c1668e010ee51c1609f82cd1c661d6a379c6f30e090af615482bc9cab216c381886a9127057c42d488d82f6019c0318e5486db019c0318015016202cc1b681308eeb20643ba488998a6043c6204705911a1c1444947ab8f5620ae416882a9053195436246f38de61bd4444481b80ce0acc40d478b8f1620a272ec1711cb71cfc72cc8350ec11ebe32c86c48e5b1cb43d7481b87220c7a3f8c8190fe119fe3348653060a19fa397c72f1036186272bc4fb0a991ea63d4878b90721e2a3c8c72f0f220b3240bc819102d39561b381309ca700541b080b29ca31a4c36182350d890b2e15882ca9c9f35c46cb822918e539361158d909c970e14724c68d062f0aac18b42758d261b9a139c27305be09d2365c97d090a25da0e7c18b039d1b1e365861d0d8d391e334864f1325391632a86c91c8718ac2994e4185660c7a442c6691c81220e32b86c89103220c4428485110127be1bf89ed877a0b3470087a6932319a44c849eb8cda071c281854a87bb27bc4f6847b13d50f661ee82d107b1390618786510d0529be51a8a6d0dde29ba71fc30d042504a609480749c7b02a403ac06300e938ee184817701dd1fe61e783c105d51cae39587f89c73018c11e842900ed1a16185868484bb097471bc2cd1c6b1de4719c82d0f29225e334888a9123018c213807691170c3c34246f9912e224437c888a8feb201441a87f49c6308bc03b499590861dee40c877a842b070c2a7420f841e0b4c10a4993861e1a0a4c7c0c30182132420c801a931b26344c7899308f22652717c3110d0926461888682931b262c4c8847b1319262e23f8485131538b6032808a9c57193c33e4e298e7e20d43c04deb80c637aa713c7430fbb20443ee4e25803e07840214e238b2e1072710c0e7015d1dbe3f1876e9c3f125c31b4e1d8b2e171a70dc02b1c33094c7064e178876115270ac49b083901b602e806c9c270764708c0270085383e32686809c1b017c0404e0b840e0152704c30907b5381e41c881c8f6720cc3d94e058be616ba701c2cd0f12380641e879084f30e4c13c4dff83f201526fec02b010137ee10080549bf310846fbc43908a9285629c8a149beb1cf46f9c8330e9137c607282ea9bdf20cc3aa4ded90161f8c3a24deb884601da3b6c8250ed937a621d808a9bcf142c2d7445b881a104c229445988b2102422d409b8136006a2f4c43d0bd13796220808e9bc7109c1f44de183961542503cde114d2158c5034de18aaa15645044ddf840a07cc1754ddd85de0cac1dc4ddb89e615020d0c1a10035) (ReplayFast.packedGroup 6 0x38061298dfc9bbb001c03f498b803202ba101c58b04a6177a0f8c1f104060baa42fc02b07e1212e012873d1be63832424c01d1c0120ee2158ee6907310ac224483584423b42419c4411d7120b621e8e66904b10f473c4823887a217a410c4411d05207e332883a903b018c71848198916262a2a0c6650a8119e633086788da7198c36946d58cc61b52367c6630d9d1b5e33186d68da3198c36840fb80c203ea07cc06101f103de03080f68107017c04142bb85520aea15fc2a9057d01f602f807c80ff017c03f481186fa3772035c05d00d501be02e806e80e3017403847fd856639d23d8c43f1d7d1e7e3d8879e8f4b20b43fe4793905a1e4a3b8c7a50ee11d4e3d287528f2f20d43cb476b906a1daa3f5c8190fd5200641c881c8f8320e43e047e990721fa23f1c7e310951e8e3f187a28fff204442447d790221f5a3fbc8250fed1f5641287d48f6f20943db479590661e52006c8330019186641186188ffb207c30c47c5904218622cac8010b291f0e3ff85948f831ff42ca44078f8a101a3dfc7c3080d1e5e3e084068f2b1efc20342cd8f2e0b323c9c79505991ca63c982cc801b1ca40064dfd8866017c6fe41678cd2059a719c66d1c6509d633582749c5f19b472b4e2b8cd238ba6f4c6691c551a163348684932719a44c942158cda0852080c067020104160338104820f019c083408780ca021a6f2c0651bc9023e032808e864f0acc193432585660c92373c66b0dcd040e033810280f3018c03c407380c601ca341c6690d0519f6334867c8a9b19b42a64de18cda37822a8c66d0aa1152633685488a9f19b42a7418f856a063a044c065011118a60328de880ef018c03b408b8882022a2a5c6290a95391e21d888a8af715ec7234efd8cea259277dc26105d5204e3f188129df3145429286369def0ffc1f44ef5888209a42f24ef3849a1772775c0e71dd53bc61e68eec810300ac02f87330e961ed4020804300fe02041f880bd071606dc700418180be1ccc3a5804100fe034409981809ddb00cc7764eef877e099c1524ee780ba3b9a776c03505d53bae77580b09c03218402082fb1c0115a629c85689dd700440284ee988fa0102773c01d1dcd1cee3d2873a9dcf01ac3a3c7470f4a1f4c2244ee5845235ca771c20700b13b8635984ae9dbf009c4304edd81b613640ba4edb804e3ad2703c2cd0c32381c3c941ff83fe0baa045c065007209ac0454ed98d8e24da74cc3d10b65082610482ea8f330b343d887988eaf20d43ab4e59808e1d9674c876499f3045408d8cf88fb739643ed4ed7848e06ca76ac41f07cd3afe032849b02a23afa769ccf718ae043c6224cf78232044c67b4ed1844631d2767c1e5008d3b36399873f906a1cfa765c4eb08ad3b260d3820e9d8f0edc6d24ec5876e1aa449b4ec384463682750c01d1d4121e603388789d83121c2584ebf820600440444ebd9c520a4275dc03100a13ae636f826d0bcd3ade39f88350e663ad606d8040987b046c08e811518793ace35989369d63108c22b4eaf89be12ba191c2b306453ab61d682909d571acc2d847ef905a1fba3c3c7a50f0d3aa639186c90c9a1c92753c4ed0dba1c8a752c5090add3a8e33d87209d4307947084e9f81b600fa40ec81d0c313a76091809501691f9600981ac8ebb1f943ae4e9b82663a02046c08d0bc2107271ac2cd1c6a097a74cc8110e6d3a5e20f83ec9d2b1b8c31b4e9383ca036c0234e9181b605c2747c4ad100b394c3e54049900a20d43e54047809200040234e8d883e0fdc2284e8b85c20f5271dc0c31c753a263a18e5502e93a1e0df827086430acc19047558eaa20cc3af47698f4a1da222fc66f08bd3a162cf859d0c6d3a0e0a5885e9d0301940464e7f875a05ca73ec013048e06b273dc1af058a0baa42fc4ed10bd39e636e85e69cef195c31b4e758d320c82739c30907a939c607582ea9cdf108c0944e6d81ce014a735c42300e9399e27484568f4320443d04e618f4a1d1a72fc0311c59395640887649ca720d43ed4e0f899a132c24b84778cde11da273c4e7089d21f6031887c9bb7046c257488d884e14a41f4488b80ca21f6018808890f3025424d810290e30074036486f8cde19ac26848638cde19ac263454b85b618cc2a54861803a010a3acc8110eb1217e36e84cc90b7215403648598d6608ac08e85b11bda01ba1e8c80b0fbd0f0e1e183d105d5215e15b82b5003521566f685b08f0b1f8c3c248518fa61f8422384010959213610480eb00ad20f60a2814905d520ee0dc8dda90371374227480b8fc6202a267c30d01dd132e267841109951f1e209841709911ea604a801a8f4f0c3c109431f85660c7a3cec0410e931d2441987308e6b009438ac06d0e031cfc41a873300811bce3e384068d0301b4223864b8e8e1e943e9431f87360c7a31cc6690d0116ae334888a870301b418cc74100860bde412873480b70c1c028400f85ee003c02d831902b603cc43783670e260f6218cc00f00b6223443740f38832105426680f3098d003e02d800f10dd05b641a8804801f003c0ad83811cda0c642d5815b00ce019420c8415098e033c0ac839b06f6218c42d887110b205b40b786630d1e213c42686d3108a1cb473345ab8dd21314379431980b621bc18c838102b612f4736800f0b56366c38b835590da0d5442645ab8dd2397c262c6691c1d)) (q (ReplayFast.packedGroup 6 0x2ffa853c0370ff11eae33c87ab077142962368faca147042425750a18b36166484ac46f1e453ea61ff90951f5236746c8908f003e426c6b9509f893642760918ef0a13714a40fd83ed045e06cc0568078a133424c84bc64b20c142566ce90951f5121467308850a12b10ac83087cb0e7e31d4849c01d212304640355071803a41c2847c42b211b138c76d9065a0b6111a7d4d0651f51422e36e84f10f8d3d5621e8f54a1133d4c3984fa99f522ffa843c113210b12542564fa99f5231d2841c11f02863bc27d4cd9d08563ea2840d02520ff19a42bf4fa9803a351c837806b0212044c687809509363ea283ec2291b4141ee0fd8231054d41e62908e1ca0ef10fc0a58088a0eb14a41f650738eba04fa838c06d20df1cfc83787cb088d41be013873d0e821ecc17b804109020fc2836c3d3054d41ae26e8135085e419c22350698ea61f4a833c7c91be63c02832c1291a8d418e09a807ea0c31374223505d8c0641723dfcf110b161efa82fc7c90889417600f8fc71072416e39d87d2a0a31374428504f8dba132a823c42b20a220ea7f0c52f1fc13ebe215801d208e3ebc82750598f6e1f3282bc64b00d5413e01387330f6a413a82ac8050965414e21f84c8a0a3009c035873d0e821ecc17b904f87e6157476f504d8b5e012441c504b8fa21122824c5af1bda01b2823c01d208b20e4821c64b00d9410624a8796a07f052c75f503d9d7e09a441e83cd03ee0a723bfcdf30efd40ee6f9901ca073004402b503783fa07b40d0903581260baa7f4c24d1fd140ce1ff8de2a0630c84817c6a1083940b635285ca946719d4519502b83a20a82814cefb02ab0554044502788de11b4812cfad0b8d408e24c8497201540863cc8830a03f07140c7501d805610cc03f47bf8f6e1efa80dcf7708393cf604a8e9d1e7a01ca7ddc3fb1f75406636e85e2a02f10fc80ac15710f91ff608287fd0205386621a8e18a0271aa426f84b28d3f0bcc33c439d8d3e0e74373501187360412807c76502e1403624f849d201714642958636a0131f7420350078ea61f82802c47907e1400e09a8f00a00314a40d74fff838e140c0c74ffb80623bec0f88ffa9ffb0bac7fdc0eb1d7538162c58e04841307d41044ff9800e0fc277dc0891df638b27fbc26b04da0baa786c0311e193fd623e81709fe705540ab82ea9df70e7c77d4dff806237fa231c46308ed3fc604a81049fdf3fac76d4fed883a041435083209fd71ccc39f8f089fd304cc04741a5834a006a3cfc79f0c313f9e01b803905d53dfe2128f7e9fcb102c24f849d1fc73c6c1f64f1188623c427f0c23103653f7e7d6841c9fbb38c42684755892a04d407b875502e13f6e24a81351ea203da7ecc0eb1dd93f5e00981ae8ee71e443b981e89fab3a147a34fd38dba13c27e8cecd1db53f3e0b88e550e9d3f360158433026a042c7e5c07f1bea01aa7e4c5971e8f019c7a347fd87361ff27bfc52f1efd3f1e0f08e109f8b036c7874fc3885204a27e0c429047a01e27dfc429046e01e27dec21b00d93e563298f949f7710947dcc52107d128f629c8a3c9f6f0c1c106488b829610fc4454fb58882022c41e888a9f670c041654a258a722892782c4411e093ec6218853907dd3ebe39f806c9f5b166c2cc86369f57197c1654fa98286040a7d3c0e71e193e961f9824d0a6a17927d1c6a509553c1e297823103f206b40098f069f431e141474f9f893e3bc27cec42508393e6e33a87069f3310947c74f979e6e1d2401f4f95860a18e27c9c09708c93e4600c81ac9f1f14bc1f44f8d843607647be8ede9f170fcc00b8dfc9f13086c0ec88711d9a21827c3c49d0c6d1fa6766806c828b3afc134808b0292051441e8ddf079a0a92286c7ed0fd214327c2c1411e593e0e1cc87fc9f033df47504e7788c239da7bfc5970462171a7bececd10e13dee39f88709ef3110443e4f77893218da7bac48109591e963d287c29ee707c40284f718e961cfc0374f6f846e224273bc6971ced1fae35285c28a3f14bc1f645138a3e144a3e2c7eb0f893db620484130b8d3dae044803705d53da60e880ad03653cde21a8f369ecf125407d4df181da37c27b2ce6100d53d8e29185c69ec3109429585cb0cae0fb27afc7b50e7e01aa7aec6570d893d6e3d987309eb3109429085c69eaf208c36e8f349eab1b742634f539be601fa7a8c7590e9e01fa7a7c42702513d360e882a49e971aa430485b49e93142c2b54f47887a38527a2c3e71e87196c2994f4188ce0fb279fc6a90c1216c279ec0b10cba06a418182ca9e77109c03a4f398f4a210279bc0251c313cd620b85e28a2f063428b4f3387a605fa798c01100263bb416281af07c602ca797c3d3030d3cb608f8ef09e5718b423b4f29840e0a921fac5eb099614d423883f49e4f09941904f25892a03e2791c46d0c6d3c8636b8317108b1e7c4224f1f8b623c7620284ae9e37147429886369e33126c41145718ae213ec2994f178e5a1862072c0e503e13c5624a87949e27124423384ac9e2314e41f94f0f804a0102786c1f900a13c2e3cf83169de3025408143bf877e3bc2784c01d00d53c1e07380509e0b09a47164f039bbe0a92780c02500fd3bfe11188709dcf09a47404ed181c203a417545178a2e150c2834ebf84d23ae62208e809d0700947064e7580da00047064e57899a38c634f839d0641) (ReplayFast.packedGroup 6 0x10ac838502b849a40aa8f4c24911e9479e29490cca3cb00747508ecd22953c9e24f8e811e4e47128f1c4c10bd13e3e7d48f8ea107126c84151e1884a0fb28efc42b23bb0bdc3e690ec9f7310941fb8fb88f9f1f743e750f38e7e43ca28fc4250a3d45f60f0801f22f9419e217906720c1476e04a8106a3b300747e251d7885e41828eac43708ad474e02f802b0f7d47461fc8454a39f162c2f685aea39b180c41c51cb87f2472620f8df6a38f00c478250e787ee0fa2368c21b00e10e260188e4721ce45da0bbc17722650c5e1c4868f062e211436851c5812a0402769cc3d1da518ee31d856505fa19e2810c0bb2041470e16381b08f570bd42b3863f0e061eaa2e6c6510b99191632282bc8e331c6418584c4a0fb35cc83e8c74a383030c0ac51bf845235d28dec64d0cf945a611681aa9ee7051c0a68f729ea710bc7a98f089fd7043c0414751886a1d424c7c49522d2263c0374653803a00947f58042860b194c18251b3a36603da8ddc39507ad0c161828682a3730c1432982caa36f10cc7d251b58f261de412d51b3880201fa2e4c6bf0b9146c62ff844ea1cf0e7c029805521ce03ac0df82ea9c530a54714806ea35f19444c851ad8056005e00b8f10a35725048d4ce2b112e0162186c30d05d5469e1b183d8a34b046403751a384323ab27dec0211f794686085806aa33f048c03a519d843245528cdc77f051d01f601f828100f9466611c8076a32f0eb476e5195875a046c76e5193847201e28c8c3ad02e9463e00f8edaa2f7009c8bd88388ea31d44706518d80563c428c5c4e3088946260688174a30f20142574029805204e403f5089a11201023a8c7511026177a7e3c01f1f8d4616218914ea30700ac78887bd0ea610d4706454989f615228c0c675128145fe7ad8044a2fb10bc012844922f7416c02151799072416c76f40f9892a04d407c5177806218a2708c0271c223d6c7885175879645ce0958188810704d40b987610ebe1d5c6f9808300fa100400380f6a2e3046c73f516f858e06aa8b6c1250f6145ae0f6818b0355024e04980e3016545a608980f69c4f389c03751678a5a146c31b5165887e0222854c40b21512156359858b10a9458e15583870f3145861b286c6a2bf10b42f8844a899310cc264515d884211528adc42d089145662918429047a38727d2c02b1be61ecc7d28e0ca2af10a411f8078a2ab0eb414a5153884620728a8c495021e03da270c4e1088d217e1fd83e889931ecc6f9802b10be01fc23884c8a29f009c1f9514d83b2010a8a5c22300d9452600e81191fdd0f0e0448187006e00e41e151478a4617127b2c4af1eca1f8287ad0f500e145160f28860a26b138c06d9135089d450e35f85c4a283046489fd0f500dd1a1e34386cea27b109c1f3513b82a2041a89cc60d089d1136270844ca26f10c41f84a23803202ca50eca23091228723c7c3972265079e0f3878f057d1f3e3e78446a26b416c023513386120f5a898c2e105a203ba832d065008144be21b8452a25b10b4895c5ff08911c56012801d0e2944a61f990590891449e2159060a24b00640d751239fae0142890c43310bd447e2178446a23b089403851178cae1b0a887c09f003528a61a28349067228a2505ca0b065e268419589a4865f282c1978335141927e6115911693eb443c4fc855b13e9446e6d7822b1b3d2846620822b1a29282e4d18a0b068228426dcc21f1c9a365a51dcdb9147544665208c84a22f08946bc47ad8ef61eb2060c0c50182006a889c42f1c191e76012879d1c1936e61118a409b0f00ac8644d7f8abe2502646c417082219b433585ea948708ac1148d7e948329046dc82251b05290610f821b1b0d28ee8898c8d130f086463640c98192006a4c0c02500f925fe4bf8a3b130211fc4c34a3b89061204521497f947625fc2458a4093df0a040db89eea22b10bc2245113844608741108c668d3f18fc34f511190562052887c5670aba291a886c4170822442e336866b0bc52966012804294ab04440374a51812602ba20cc41905ba293e01d8856931b37cc6fe4819931a2064527848108fa2952527ca51090e296240cc4891032120c5275035816e02c41589034a2133bb402b51078c2220e2882c43908a1440e2c5842d0f294406305844aa1ff16943ca4f53804a3d4c39e50fd8f96418287dc2230be616c2264c133099143e66ee80f6a1ef044c24a80f6a1eb389c25650f38f9643b2878c02b07e543be86f8870a1db135422350eb8216088c03750d98e7e37cc86c806aa1d3108c22a50e7819a030c02950e58fb212ba42ac85500e1438e0a08088a1c310a403a50df803a0094741807f10c201041c580bb04fa06dc42450dd81d6436e16180aea1b3000403f50d7804e0fc24c9c4411cbd17362be89928b8b171420685cca1ab006c42b81c505d51a5634a86970839434e00981b0a1a309b40a48e80a19f15ec44283eaa0931c94391864d13250d86010850b209105ee0bd836107ad433620f83e8a197182c41c50c9885e11248348e0ca18f165c2e450c588421142861c021045201b2860c4410bc942fe21685f7089142f636e85e8a177009c85ccf110bee42d285bc56b0e561eea85ad059107142ce1178078a163046482b9060a15f136c2fd8444a15b165c2e1478f8eea1e3a808d0111de142ae36e8724a153105c2e34fa99f52))) (q (q (ReplayFast.packedGroup 6 0x4cc80e532b84ce0baa994c22b17fd4c7e01b8395263d4c9e6fe85d321e14af609992bc9bbf377c1505325845234ea98fd07f263d39ee94a8013006e39ea991c3c505494c8608487b0a63f4b240d7531d817a0102964c2b125913ade01281191d6e01aa0b2c06d0e7e1f2c39e8df3085e1cd47808165223d4c6e3d88d12a633042c68953178f661cf272dce5b00d54c5611681b3053e0f247ca41cf8072073a989c3c9053d057621787cb0f921f3439f8df305ee3c24780815d1e1d4c46068924089cf181c27352eb84564baa794c3d31e514a6630d86250cd64a62987c141020d4c36090817ea61707ec153523d845a48f2984c2291af54a7e354929ea60f19543614a9795322a5c1755305891225aa981c60322294c062c585ef0b594bfe2c585ed0b5942260129088a5fb19ac2f445458a8a47aa97dc2c725e14be600c80b4a5ef0ac41598370a5eb101425552f38822102c22a52f1931645ba977c22b19a54bb60738ee2a53f17bc94f52eba5ce2ffa974c6690cd61c92973c22d24594b962179042909310d4012873d0e8237cc17b807f1c1a21240204379845a0de2971c58b0be216c2970c58b0be216ba42ac11d10a919668418ca48a4f149c32c81b2a5bf092414f4981826609344c041838266060a424c0bb0716095442452dd82323abe3548eaea4e7198c33285daa4830b1c93951fb804e47ea7fac5f124813ba692a80271dd111e623c8ff4a5b7042c0b852d982963d5a7dac0311bf503b601880ed1f694b5e3088daea5ab0f2c0908182a5a707947084dcb8be618146e552d1876e05d2967c18d00354b3612382c105d54b2e0e5854ea1ff43fc25752c985fe0baa963c2291ae14b1610d8d78a587443443752c18112004405782ff02fd4afe16280b6a57b11c426852bb8be23662216c4d5220617c4216905ea573088435985b4841308246f88058a56f14e42b552b58d66045425752498a6a3d5a13ac71304e903b60769248a56701242da4d65875e3592958c5f31b554abe2c584310f294ab62c584310f2d4aae742901aa547182426f92a2a55303bc1888940a54f09342f452a58d420c92951c3b70d521c32286c18d0a0d07560ea850ca207018488152a184421acc94fc58b0b614a7611086b31e3f046c78f529b8a2e18da7f8c47d07dd207e0918ff08a1b13cc28685408fdb20043f6881ea5331b24390529786d206ba881c4952205026604c801aa52b0ac415a81ae847308e49465293856e0ac4059529180064542947c5f724014a36097807283fb07f40f682eaa5170494082528981860baa756c2211d594a1e1638246a50b180c2f88dc2a50717fc3088dd2a5030e64138410d821a39fa93fc2211d55492e21f81512496041a93cc49524f149f64058f4aa4f749d42da5279821e12b26f2c26d02ae379293bc061092a462c2a2d1030f9107fe0f781fe839f15140e75275852a05b43c05273812a049405751db8936476a938c39507a949be09191c4a4db0edc14a526b822e05ca934c4df076205ca933c0650062215a932c2651d020e541515263858a06ca67bc069187a33da930c55b12b1055601b8154a4bf125408984aea4bb0044083525b8cd619bc0a584d086f30b1c09583c706f13bee01c8efaa4b309947405257823a044c69341498462148c0fd907f03660ac40a44d5f823a357a0a4cf6d02920984132883d079a081415341499c5a3a0415080370292377a821d0430891495621890d69cf310fc13485971cf1494e0138f10a47b07dc91e5029887e00c48145251856e0acc0824cf3822633ca927c141011210447c2524d887e0544044524b80220222924c1fd00a146068f89180a48f025409282c701693e1e24f8f869cdb00c473652458956119c05b52438816105c2e5524180da10b43a3523f887e052c740523d858206ca91dcfad0b953dae32e82ca907b20f47b5507f8cda41fa91cc5fb22f548de15082a3060e084291ac3c5054d474e0718eba8c97192c8c54fdb8862474a42ac22b10a927be17a89ee9e2b043c7ed4755821e1d5273ac0611e291eae14587aa945310bc73a498f8226263a197ca29065d411e00e904686c308a41b04f3d9e7a48c2857c42d215d3d5e21e8f56840717cc101485980ba216207cc10f01f129561158a549b730ca46dc4a438446290a910c2231c993b961158ee488330b6c20c417b85fe05ea84dc42721353d8e1188f628a0b14149105233885208fa0bbc39502ed43c621990f0a1a311048684f1982863c6240fc559103d48c621383eca45f031c22f45178b3a145a916c2c7036548ae4b689390dfa25ba914c43723f1489e21b84eb23f1489617f83daa447080402c52218d42168290fc4211c39487615782ab1ecd1be637c85e2a43714a41f55219884e207290bc4dd095948561fc90cca427182c22452118c0a16ba907c42b229d0396907805301ca0152907c035006637c40f88058847f08fc03b520d825e01d270dc5970bc9005e0158433002e386a905c5510b0148261888638a40f462c32591a49c170fec70552058f96480e21790eca40314e44af51ff9f5a40b28fec243112143f621790fca3f73ba41f851f98842115a0c0c0250301027604e801aa3ef008c75a51f5847a172a8f9c1230f6147c6328867ca3df394c0b684ad080a16ba8f6d1b70e6147ae21685f10891479e1fb91e6a0e3) (ReplayFast.packedGroup 6 0x7e4997489d964a2d9444e8dff05664da45399381085629ec08582cf05ba138c077844725261f2c2338e5321094da66ff82db05b20b3c16e82b305620adc215937527024da40779293015e138c233810920c212547475375885642629adc22516d1386e16d82d9113f0b3c16e9366913b2d946ff8a8716ca224411984271ede18bc31186c926a6227406d8e1a913b0acc15880db113a227c19b88ac9c37110c7d488a2867b09a42208e1a85df0bbc195833d10214d4e16782dd01dd22e615982b1117222dc19588baa69b03bc0575347951a17fc54e533b81620c0c05a52eb89b2412a807d00f008d4a2e284846707d50c7604a831d2515412e08d93748a4f149c7b783a71a9a149c4488217084e4a341d384311bfe09ec2c58d490be2412c2d885af0d6614247d48de2a09717c4405904aa31f0084822504d8a5e3bda4f5cdff17cd149e6ff83a717ce0e9c293918f13d53fd617b92f08a4f0e9c2188ff513d641c4293939d209a085c00e80271a9a109429083ed268e42a4236846f2676111c3e587c90f9a1cfc3d982f71e12483c0218109268214d40e892512101413600e93891a75149e975821726a6353429781fb228e3d6428f852708da4132975c22b1a8d463e85d8d4a9feb0e9c6294bf7803a3fd24f5cd49074f2fdc1d389eb1ede37fc60284310be237fc26e84450f92440c872d1f317a92fde1d384311bfe27ac8728ffb231e2fdc85f87cb0f921cfc3d98f1100024d6c0354bf7983e046483084250f963bdc39f852f00d600845fb518fa3d61f2c3e4873f0f66046403580011e22300a872c4311bfe3fec8728c05084a14841f6906108ce1f2c39f8e53234a085c2e286a526b61374259504d83f64cbc82650e5a3d61f2c39f91a504522fc429481fb25d5423635683b10e11381e1d58a4498d737fc60249eb874e4e121d5c2150a9227ac0d643a7874e3dbc9468dff04f648644488217075631ac21890610f9a0bdc8c78d7898d7109c2c591eb1c0e1f2c284816d1bc64b8c3598fa8875736a46ce8f3b02124dcc3598d1109b2018424a92af21c90e9e21883ab21320eac2188dff074e10949a68ef70a5e423485d8c6aa69b1094218827b0a420fb41f4846708da11bc9be93991f52423455c8ab526994e662189399211b007c846539995722ad426e906102363eb43e585c31ca64e429bec553046207ec7b19399209b41fc7d643a7875610c41d390610f921ecc9298c78874f0eac1d3939d086241843e682f70f923b6c00f8c6d220645b461f453f812a04c21d3c43120c21f243d9920f0a7a14fc33292550fa61da43e5816d1ca62aec63d8c750b1617c49be84dd023612bc2d684b31dba11d423984930c8e0e9a703c5f120990eae8a48c76874f0eac1d38e06a73f0fb4236934ca5e3007416380271dbe01040e880d125e14e760fd852925cd4e6e18480eea67307ec99c5399a65e07ec567539783f6148c38c505f89ba417a9cac665229d492e0a88fdd24954e4e0a8808ea0a7126c0a89052a7231a94259530b845a4c2a9c7c3ff1f314e36837806ca71700849c4c4310be208a48215387862a041a92ed25d011d4e166ff8c00a707126c0a88102a70305448ed4e11803e38429bfcdff17e14df63598c749d5f12540878eaea6f7009c3dfc4310f7d38460f08e10a6f31acc6d24f0d803e3c329bbc6a9260142de29c85ed03c2142c85b9184a2ff009c0f0917f1e2139967888e650b5d4dd635984b2a40310ec22b51c789fa16827fdcdff17593c3676d82290fd137fe7fd91c726ea3c340fc8ffb26ee2dec01893751bfe3fec70583f916de17c4336920116e54dde28f82310a5e02ac0d953759ff64dd48e3d1c716f94dd69ba93771ff617dc29c866d12bd4dde0188e0b16e63fea9bad3750062382c7fd86270c3610ec1fc921522ba14ca9bacb6f1ff54dce0918f3a9ff700c403288571ff51fee79d8053015244f2088c11122391dc62b587710ff54476010911ca6e313f42d0861d0a65229e24188a6a6df39d43ec438987f20e2291ac23524694a36119928ca6db15ac3fbc7f70f994dae3598c4482ab10fc0aa536995522a9c175536795822af417553658a724d8e33a85f514d14c3608c9340a3a705049864ffda3a63ff29b0cb3b167a0baa9afc343135927e677289f8a45313a4914535d82560b1c1b8535b82322f9a5e8c11917a127de08c8b2293eb27d45248a450abe27da692c11d02263492082c49b02094d661b480b293f327e46d041f7886a42220f5c1f703d60baa6eec1351bba45426aec11d023235729abd08319614d561ab8106a6a7351c1128d3aa6a310ac22341c9a1aa0724175534f97fe08945f847198b8a171c70e82a70542166438c8de10afd4d3611a85c50d8240929a5c119023a32ea9a4c31523b541be215906ea68f08d48a1534587220a920c1c42f223e060c03f53438d5a12ca9a0c11319e94cfe0898cfca67b04d48a8533b89b6354299cc52325cd4cde08c816ba1fa01aa0b0c16102d64222815c73d0e8237cc17b902a8307134c0c1502b94b240ac741533582262f52995c13320753f6602a8fd900b14a9e1f8802f0e5140a629a92a69f4b10cc21e8fa484c7098c9954ffba05210fc16a82d11ff54cce0998100a1fb1cfc87e5331824a3bc222cc4e908b1161633686690b094cbe15882b503554c2e1e4930aa65b)) (q (ReplayFast.packedGroup 6 0x18be317816b8f961f246f9842f02ba0acc15b816b161a019c42b8023023e4ccc03f416b8e7e01340ae8a55169605ac5b4462f82ba0f4c02685a30c5e447c98184d316b21b74754816b825605aa0c1c04d10ca221c3038af716e20134114802100da1cf46f9819100d2168c0ae8dfd049a22e40c183c7049240aa0c1c04d004208a4036873f0f961cf46f98dfd049a05742d18069032222e439a80250e820bdc52c81d101a2060c14f812b049122e60ae8b7f1e522a1a44fc0bd04b9221e010804d04524112432c04d0c97180c010822906c2100c82140f78eae03da20dc23103f6148c0d94381825a455a1b8c2d904dd05ae15982b1078e08b41b8404d96ee0134212864b1172227c29082db05ba01ec01d885708363d6410b886507da117c7b7816b150e0b641679367003e0094158806d0e6a0e0439f81950f96221c240911e91732dc4325804d085e2a1c012816b23ba389244fca87113e2a9c70d489f80f60b6c16e803b161505ae44f8b4b05b60b6416782dd02d64d9a44fca8700f60b6c16e801d113e00ec42b841b1eb2085c9c6489f96960d5616d82cf274222e41188212809b421444f863505ba11dc3118fbb059e1a0c31982db0a9a013448b835512be157c475491792c223b42ae896486ab156c2b388e8809b0134027835510ad227e7dd86330c460b6c167854d127a24fc2ad8683128121060ed88de8c97210457b864b113e2a6c034842524ce0b6c16c82cf05ba2a9c5468a91122e2a0401081db208a2a5c9a386130a42165c5148e1c954f41c454dc21727420752548d26700d20b6c16c82cf05ba2a3448b820b03aa2a0446a8021208a18449a38613152e165c514caa113ef1dfc2dd491780d24e8c28f8a912756119c08e885180de135442848b9856a0ac429781ae913f10940ae81291c35192e15a82b700ca006c011926702ba2a6c5c2864b16ba007c0ec80430e661cfc7de889e8c97499c54d815d0c96085c838889f9e9e2b52325c2db059e0ad4158864a90832bdc5bb88b9108227dc44f815d05660ac448b935a93ef3dbc70d4917878e04ac1b848b99ede0b6c16c82cf05ba4d9c10b8841113f008444ec06d1bfe41bc54348419ede37fc420821704622ad48388a8090834e845a5481b85660adc0a0812102011dfe35f824083ab2d9410d8b4a82c3076476f415d83aa05740b0926715362cec9ba877e82bb0584933815d0efe088c16782dd05620adc40d87cb0e7e01bc084934c9037432c0ae464b836206ac294821282c3227416d82d9059e0b749b381d502ba05845778b030446192c3e5873f00de43ac084925115d9192e0ae81d502c22c0c305881b15dd05860ae81d516ee182c2178b250c96057459281d516ee088c03690eb00020584586478d8f961f2439f8df314511706864800125c90dde3c6884083ab10ac0ea873f0f961702025c04b003507563bf81d5274a057413d806f1f7a04244fb823b06ed1006200918a8eff0b6c16c889d113d17068308b248b77109429085c2866b1dfc14641d582ba2c945b483ad113a09ec9d6824105b20b3c1ea82b50562075458e85bf035e24cc100861116e107560ae8b2516d20eb444e827b275a09040c882d9059e0f5415982b1163a245c49085bf0b76170449889330c920cd445c81d501e204c20eac15d0bfe22740ea8aa71e8e2b720ead3a500de1cf43a087b305ee057430885ff0b4609ec9d78edf03aa483a9d7ca7b1e8e4d1a9d6c15d274a2c9413d82d9059e0f545b483ad11e54e9644e815d274a4eae70d821f16d14e9644e82db05b20b3c16e936702ba086c5a593a384764e829c4c2cf05ba0ac415b934c86ef0b6416782b305620dc41bb86bf07b5227644e90ff884e483287ec60b22f5436606d8898a10b2ddc7dd8b709ea718440f2917a913b2da444e815d164a09ec16c82cf07aa18bc31183ad0d922c7615982b11627245c4908337126d22760b5815d164a09ec16c82cf07aa0b6c5a58b69075a22747dd820d16e2076c46e489d969609ec16d82cf04162a1c0ec88dc82d708f49d0415d96ca2274592816b02b92c2e031885682bb2bdc2178f5302ba04d408591d702cb1f2c86c87c882bb3d4c015815d1616059453d816115352c2e0ae8f5321fa2c2c037810924a10586217805f05660adc928810900de1cf43a1873f1be61f743e5807f02662c4c083415d9ea6085c0ae8b77042e08a4543908516950576217801d02ba40ac22381611e112c4e24884dd21fe462a0b2c01d02c92c2e58e90c31616421411682171626045c0374f53a7324e240318f53274a10bc6f9807f02662c3415982b727454e269cc9388a74b008c42b5399885e4e947a945a58e9637cc3e48e53085e017c26e810f092a462c3cb85a5095d4e166f98f538f92475a0b5cb25113a2d9416d82d9059e0b749c2939926ce2bdc0858f5302d64ea610b93a7a1fa01ba0b5c10b210a2d2c010816a9ea7042c09a8f53150d4e966f98def1bb94e669c28b25113a4e629d1c49b020d494624d9250a07740ec39e539995ee4e2421791d702321f2c3e4873f1be601ac03780010042085c03f813327324e8615a82b10a5e06c29ccc2b323b62c2a9c4c42f05662a9c03391d710ae1f240118df300fe04cc8ed53859ede2d929bec7c921d94da61fd8207227a4a4e71e8058a0030ad41589000a0570074217902aa10b) (ReplayFast.packedGroup 6 0x25ac4b38567126e1c0c6d984e90e4d032606488d0836b39041cc9344832b06d47ff82fd03a2198413d844312ce065417282d305be07340e58e410136006c48982a50c52249c45680a1070a0f5c0ac82ab123a1ba446890210fd906562a685671aee187c27d895b032a247416582ff05d906d613d8443036a06dc489829912ce0bb649b87030ace38bc2a7895b0b9e26c431d41e79286454c94691b9123a09ec176857903ce19244ad42eda2a64a347b782ed11de17342bd923085db0bb4178895b0ac6259a178c64f0ae2258c2ae896685db46e448e8d77032a256c32783e31322251c05988ad019611f44a641e78aa615f42bc857711de256c4b182f1032a06e40f3417b814e22b2066c4370846467c9468e41124e01d46f591531cde018c4b3888708aa13a40bd8937019a369437b870312de25ac25f869b0b561b9c2f082a482f70a6414d817b22660f5c48988ef123a22b4176830b036e02ec4b5866122c620c43f686f1090625bc25d894c819b0cac48e80a7237222b44b581630e063542064c423233e0ca4720892700ea454c73780c9019a24da064c2ab1bd6454c13d832900c60a6414d891311de06dc1c281770192198e274888682ef259c0ac888700f613a426084bd237605dc4b7894d05da22b433185d5113d0336194832b123a02b405391b9128e4c1445640c986520b5416e82e505d203341eb80c9126e187c19593c785962472818c2431bd53f7e8118fde8ecb043c3aa8135000605c43b28fc4903f126c84e881f02a62a6c8185351a04642a28d6d0230b723e7288ad01d20d24d42888c49b23b64cc472b506583c2194a7afc4371d9528b600e8f5f21e128ae2cb843d1f39283e2339390941b109421b83f9242a3b5432d902308da3f7a4f6c5e70bc6072c2a649bb87f237e24dad059222912768d68a0a869f009c832434d8992105c8db434988424b921a3c49f093a3be21a2c429233d0d061a08345069e0d2451643458682284c1a68a0c86830d141a38341141d26c688886148697199417a81b913d90c06158830105d50ce61c38e4886670ce4199834b069226ea19cc33913620d3c515433986760ce44da478b8c7e1e2c34f53c585a60b940774f8f884a3e3a709c01f1c254eae9d593c383b207946bb53ab9826076c5fa4db99b724eaa96ec42325b9114e20f84528ddb1b343764a8d84362a321d3c15b074d073e0f781ce9b97182c6e552c784464b1a941c60b25054a1630592849e7b048c79e4203886a080a6fbc4231bed404604a90108713499c1c452c3887a4b0a92dc43f24b5118e11891468197032c2314b2f82ba2cba5c7c04d171d0206219808087eb10f41fa4fed80ce3fb29e0c69b08394efe3958738a77b136489f51ab8cea46aa8bfc01f22fd4eee2368ef8a77314a410083eb036602ac02b4ba188562e8470053b7803a41bc784524f8062493a9dac09502464ece24d813302054ec6099909ca75f00ac36e843d1f17179c2f1824d0a6a3e2a79ac6dd1eaa10f479a53ad876e183c4994e75886a39d439e90910002000c78a52058e7e48129d5d2211b414e960a88a908943128487d53a187f624fa3fbc5ff03b620e428587f7256d4de61fd888c973b1f2c5ce87c8a6d3109c9b4514d803e45329b3c4290a5e456477b534783ca4d1a9adc75b027d4d3612990c89bbf3c1401b826924ca377a853cf050116429a9a3c611226943f60ec90fca0cb10ac83253338c6214ca981c21d03354b9621c8456a5bb0ff422a50fb8b1643ea936c60f24d9216e11485ef0b16216a968cde923e20fb2962c7491d9d114e1fc84528e0b0e2c38252978d524de28eac1091cd509be168826ea337088c962519381ce04ac0bf511d823a447285ac4770c621532842c67509ae1c1a2eec5ed0a72162c21885dca0bf4a5c0d64a4380220152520ca43148129c6009805494df28a41384a558c6a11da376c6ed14de29c452a46ed8de21bdc3768a3894e31c0c37a86fd14e140ae8cd8e0ca0033984848431d893e0c727d1c50924613cc691885c308ce3e8a794c49b26613c761f483e70cb613f42994e1b887a17926eec21700e52e862ff8df320bd2e763ab8df31bb92e166f98e1896ff00c492644658c6e11b42324b778e961ed43e58b7690931cf46f98f3710912dde993911496d349340a8938100724a047404b638b1617cc93f4b618ca21a0a5aec73f11ad2d660a884cc96771374305918b0f96394c0b6929c963b13c449d4b0d844646943a2874310161f7479f840525b92c2e27491049607395476e4aeda0463e7255ac1131e112a9e00e80709537049c8c94a918062021a281c1c70a061532505c135203926de03787450e86202c3ee89b39e3a16ca072c0e501ce3e9c0fc8f308fdb159c34f44f38cca13cc3f6433f8a5e4852197ca0b065e0cfc4d8832d13650cfe19f8333136d2a361128d90818b030c062808894ab1bac49b485b8d52216a064c18f01920baa227c5ff1c3241a42274a299c5a0e7c04449179fae015a25fc4bf096e107246bc11300d522e601281351e2a000c844488788464752432c4df25a118e63288638850b23ac46e828511ad18be01092e4830742d4907416b95ee060c317816b009a17c43018b610e6a2e72317c1830c5e2bdc432816b82d64452432c04d0c0e180c5b18735174118be0c18af70c5e2d2c39ac1fb2001)))) (q (q (q (ReplayFast.packedGroup 6 0x6ca20ad1b70e790ade5b282b7082a18ce20f854b87f225ba20acdff0a950ade3198415056e2dc220ac41f07ee385c20f82db05ba105422a4633856e2dc45b28b6d009a22ac39a863304522d2a319cb65115618d45b687350c66227231ac54b16c9179636e8ea8856f0adc2f24633803a008454045e585b60b7401d86330aa6153431182cf0d06215c43588670ab621b22a5c99f1155105601d8414856f2d9415b903f088209a4319855305b615342f2840d05ba0b3c077863508ee188c3418e8123c6115c1ff897e856f01942a98b651156188c167854b056e295c20f843b08ae1a0c42b802314c22a7429c896114d217d44a449618cea25262748aa0914f2584453894894c3188c16785530d06154c2a58a6121262d0429c84e926c62d1a530c01d0e7a1d043d982f724a63ad45a04a5782ba149c5c942b7856e168c026922716d90ade5b288ab056e281e20f843b1d950ade02e8b8f140e0adc52d8a570226298402e87bf004641da530d0471539296e1599380856f124424a82b714af29ec85d8b20856f0acc15b930e940f249c5034a458a7217b45224a07952a4dec5c94a018c0624fa455ca01140e2b2c52b83f7159e188c167868307f2107c53982cf05ba10dc22b84e909d62b9455680ef0cea036c4554a579402281c5658a53883e25ba503c0b916d9280e1fd92ec85630ac415b93530165212e4258870940305747a78abc93ff09c471649e9803a4b4a4f3c41f21cd277e054805893ab21c46f68e0493a704bc73549d1848a23c24e7c4232331273612984352055105620a885693970dbc0c449c780562e124dac2b1056e38824d9c24506e51e2e179878a93630acc15889e7066e27a24cfc16b16d926760968f3a924f0acc15b8491092a44ec58b491d923a0cac4934049809244024cdc52b1fbd266601a805492df10dc22a46eb8dd6240234ec69d1c3d258e21f882e92b732243548c84929b043c62549479c9e0874631491382324cfa462d3251a9912961ca83931521128e25284a28e5b466c72741ed83da1cb245fc89f1892046467d48ad85ce3bea44fc10f0226316a443cbaf1906078463248318cea3122417c0390111128e4e989cb094627320b1c82b02c62742415c82b1336155c4ce482b8abe15944e7477b8ef6096a413c71b07b1205e46288c70dd6230a33cc679138d205645f88c30aca22c2408c4290b8512a66d0811b022a33f2252c4a9094a129c52b44a994a612a452d47ed831a18da3e7c409081613323bac755189204546454755823a367a396c18b035907c60f88fd88e2f27644ee86f113bd1a7e7e680030ea919e64cc855f138919860be80ee8ab33a5c1ff416393aa15644cf40c98192281c532816314c5192611586b3136d09861308ab102362b22130c119023a2cb20e0c3910641021e01c8261010d06f60e081bc8c7b20e482c91208bc3007475b43a1882e13443e385e1074213a4373463b8b3e107230bd0010fc118561fd80310ff511e6256915108f23fe214bc427052d17562748e8c8ba71254760925e8b4b135c354925e8afb11bc7f14579848601ca2bbc02b1e2217dc4da4571886644849d78471082e3d5227dc59704d23a0426085e687af00ac2198f8a877b19f46f4864d0b850ee621d91f886cf424c08c8e88861b10bc09a85a500fd0bf622080310116014c02a8a29018a0c320dec1bd00350bc627f801a85db38dc12c42cb80ca110471142ab87ee47220f9c7cf0965067e26e905520c106661b386c6800b067c0028198817302e40f986b31ede02e40f986ad0cc636da14bce3d227907ce94680b91ede368435481e98cc636920f3c46f246106d630e8e42832b13fc0c7417b9ca605b44d94177a0920a920b1c55d1405032606481631402155c50241638aca157c53040c98ace156c2b089fe8173032405c40cd886e399a064d28d1ede1b1c06480cd02c61c44443416389d21c92066c6c70e2e221a064d28d1ede1b1c38d88868173108c8cf8deb251a09ec73781e712d6259c06480b90dd21bc4381896f126e38c41cb82990536249c1eb891311de0aac1c282d5036e0332064c2f905fa24dc14d88ee817305dc4b384230aa6079c4b5866100ea467c6f5928d04f639bc22182ed104e20bc40b8615019224dc14c829b122623bc0da85d5036e249c4b782ab070a0e5c3c880b90199032613d844302ee154c4b3842300ea079c4b582ed105e205c30a88310e5a1dd441386611bd64a3406489630ba61744489896f052e38c4477892703720aac408837d0f2207a448e83bd01a605ea064c27b088605dc2a98967084601d40f3896b05da20bc40b86150b9e20c4396919f1bd64a348a9819512260a5c6f081b50c3e249c408837d123a0ee41de80a7059622b41688163019106561d285cf12ce09ec12685d5054a25bc0f982051c621544493861f10224f1a0bbc1e712d6108c03a8deb04f6259c0bb88ef052e0a6c489893705f21c0c0ca85610ab6256c4b184fb1c6506564b38443032a258c0e182ed105e205c30a85cf0a9d0bb633c869f0c7a24740568946832b06ec2e982f082ef259c0f3896b084601d48cf8deb251a454c13d8e6f0886018c0e882fd0ace06544b181b9036a249c15582ed0532244c2e9838505e21ba4378896f072e0f5c16a80cd82ee033446842f18c2a20543f7882b0a82185c33c42ed83ce) (ReplayFast.packedGroup 6 0x10942978ef703f61c622bac4430a4d106e2208597083609a411881fb0bce0a7c34993390e261eba201c11f23890abe3ff8782855b0ab4157800c8387070c2ba8e2e88033d141f443898d52181c1c48467080216c420184050896139e40284aa8803202440587dd0fa2100425543898c0e48c428492b309cd07368c083891aea136421584470f96394c0e68cc500c62d345a58061092a043c3cb84af095a1624233843f084e48c420e90231af21acc87f8d72871307346628b4d017239ac6b88109025e37ac6b98243075a0e247dc8bf12786396606d8e591db9073678a81cd1ae93c5678a8133026a427c67f41cd817235c48ea8bf121d6073467f51d58866036c45c9181a6e633fa875c095024639ac6ba93b31e2b00ac03f44e5805610cc78a80031f990736219802b20c61d3c72a874d0f6e1d2c39f813507f24d6420f81cd1aee17547dd8d7d1af20edc27290eb02e6475463141cd8aa646346bd8b0b230235f20e3c1c7039a006a9b6c50b26da4732894c42b225115964ab856512c94f3661081db17f53dc60858f7114154f2e56191b58c0633ec31e8d87017e46d2176c38d05d946d61c591b4954f483c98b88708633007418c8aa694e700745394ddf844e377a9e4c117045601ba745c7c910710b5616a8e8aa78f2f7c5f7939917954ee667c8d9ca2af049c8ab53af844235329cbc2d705c60f523c7c7130f1d4e1688c8dbb1b96372288cd283250a3702704d1991b21290660f86b3182505f60be8e08930f3684520898722314d8e6c9825319a94d7e16a82e5042547d623b80cf0999002e085800a9df7166c77d45c9846a172234ec66b0d39392e21491f48cc337fc5ff4309861219822eac4370ba90cee19d8e4aa1c710ec87150c5887243120ccc71b033141e62129078839f09ac0e7535987f23b5213ac39704e9020600e80809e6310a47984849803a21229a9c433275d4b0607492c0a4ef17c493b4e7b807239ea9a2c3fb27714ade2fb92b6a53319a494c5269823649a29a1c75d0ef9131618784c49fa33f44036533fa24211c47ee53278c161d1a992c495255d4c862ff9042a63f37cc3d99326a61f036c3cec01d0f394c168db87c8a367074406880508e9307943a4400b801600246f78df323654b4e21f80650c77126431d499b884a266a949c03308ed26864d0935f13493c762068f1ca513165c21c85e6a4e3136c9a152099c6215ca8ddc421237547e67009069225946ce09a91b2a37713bc90051778c1a366a8b3c4951ec9458e21c913b839638bc2f15139887a178a873c49922cd42be05980b12371423e1828885016541661b78f5ca0ab05b472984db0d5240ae97a8f3e96b30e9414582848d971a6436444878d96121c2458a1e913b13546a9409980ce00cc04c4573893610fc5ac43938ae61522063c3090726227417580c709a1409e1fd854c9fcf0e541c98e8082f305e4739429b860e0a6c1ea435f85fe0d7c1ea47478e8e01ba701cfe7011d19167018644a04331543058c5c9cc7398c93841cb8bc6072c2f35001884a14bc2e34ff9884a0f9a3b9c50300350bd61bf81b705ea1dca7efc5970bc53e2e26f93429e4f087c6d04efb8d6e170a714c3ad022e38a2396c7ed0e5a31ea765c33713411fb639689468093136c0248f4a8d831ae4360851f0a5e11b43f68e649d83135421786808ddf19d4915896b0dde24d275bc60b0446410a753c467091d3a9635290fa9d1b086c82145bd84d20a8a2dbc5b70b7a1072058d35901613a268118a2a9ccb08ec8e145ad880a16b2727c1d9003e1d22721c127046601ca71bc2df05a2084a1bac32706e918662cb8421077913d6320868909ea186203fc42f270a01fa719c4910955388e00f908e9c43126c0814df7804e010c2ae920e9be3081c77781f49bc3107c1fb8e1686c3162c1b0480384463814401880d1be6398470c80012295377e10e8d909b6f0d1c84e4cfd9f0a050408f84111e4d33ee80e906923992e4e4628c5281ef03dc3a54b858c22359a531c22314c63532592c437092e1072531ca63043614bc69d4a63843e086c10b8d3b1a8e171435286b90d821afc6a88b851a922c946a784db084a41e46a58a630f96394c92f8fc919e92c9626d8b29164a42bc3e58e532386497c0c68cf50c6e11b49234b859eda34ec90f85c50d7e2e145f391e71a9e27a46a54b85a43e07b45c98b85191300c45144b859aa2353c2fe827b196e09cc5c24b939aa2353c2fe827b04e245dc65b8b8584a6243a5b8c1a725251116747844496833bdc2418ea48e93009452c87491c310ff61fe8df6965b13543404b218dca099c2f543c987921c82572c4411bbd1fa601087e91f8d2b3e2c585ed1cc92a76114887086c317b41b04a818bce14042a64a7b8a5e409c28f44fb887213ec1dc4a73804e47b40214a6389b644e252bc11314ad298624a811309aa017422387cb0e7e394c3cb806f0b52497a3fed32119e91a5e34b87fc94af1ec467a499f8b2e2094278497f84624e5a4b0c269039e11040fd8f051d020a94009931e929338b401b82a124ca07aa458c8b111820a2c45d463986161c7431c489d873e4a2218fc651241106f60de805681fb03f418f486b8d664b8a433c4671f45082605880b3058e04c20fac1f5006a00cc10441f580a601540fa8df08e6b0f4c75346f38b1610d4379463583f6)) (q (ReplayFast.packedGroup 6 0x359c5c98fae8b93023c22785d10b2e1edc48085c912ae078421e8a7292af173c2158b3716663efc22384db26a635aa2e4ccbd03c2411c2129179269618342e48cc29203316c6158fc722fa18343988c610dba315a3dbc5d1011e113c013833d0a6a483c3de873b1c4a352a2e8c08f1a9e38446a54275954e023c13a8c5d003e4e340c88b9284eb2a9c047844f04ea41e42cb8217046a17443db801f197630ac837911c84eb113c0478575196e09d410b890118a63dec5bb49018aa6135448042758a42154c2158275167e2d0c8104901803e10ac340911f155e2aac7df47b7885610f49a991b70e7a1f24438844709b631822e8c42b067a14d490787b50f6e1cfc3e68871088e136c73c8c6084eb007c01385c512ae4c7c398804303a20a84153824d04ea444c3a687b7241e1744480819312b9255e00f917b11f6064c4ab4aa7954e023c00f844f08563dbc6b38fc703c2384439882f722f635b43d987cd0c1a483c86b84471ade14d423884d31e6937de02f801f08561f2c3e48df30f664c7c6fe901d241e435c8bd82550bae095c05f81dd1bee1e5a7bbc73b1f8d2a9e2278f77154d40868768fbf80be007c013842b0f961f243e68df30f660bdc6fe901d241e435c02181bb071602fc0ee87930f321d6c3f9854109ee1e5c24a813e9eef3bec6a64f53a6e633d2553c44f011e2a9c21584431ede35b42938cbf263e4df2553c01f154e3bec21588390f921ecc86b84711be6060c29a844309aa10f47a98cbf203a315c8db813321153d4e1348ebf23c6254277dc23720f12a9e55388389bef1e4c24a935a954f1f3417b87c90f661f2c7298d4d1a9e08dc2908fbf0b8a042426a8ee92721023e6fb8d3b154e023c6a591cd0f9a0bdc62990471f5e042408e821725e2351a6fbcaa71a76023c227842b007a110c6fb8f531df63dfc62e801d187a43b277dc027088600f40478d3b1df63d4e9c78d669bef2a9c69d808f089e20e43e682f71bee3dfc62e8d67208e3ebc0848d5d042e4bc26fbcaa7011e113c013803d088637dc77dd0b91ada10948c04df790721f3417b87c91be6060c332842b0886316c5998d69003a411429390df197930f63e487cd0f660bdc6fb4bf79fa61342553c44f243234ea31ac3ff2279023e2278c3d1a762fdc7bf808f1a9a314c31a860720e208ac6a8930b1a8d18d601388390c6a1f241268df3222632da047c44f1efe07ec0e782690882023c62986350c0e3bec29a8aa7042e08ac6a893131a8d3bee00e844f04d214a40fd827b007a110c77a857f0b02103498a8fa904564e3231ac01d0a5207ec0c190450a6a08ac2bf93151a8d023e29481fb20fe057462e801d20de21c410b86350fca0a7c04782ff1fe52fde2278d3b187a154c013842b007a110c2ba8d4f0e2635342f891eb03061f243e686651be60bdc629805d003a2fdc15690df196d15d622785751a9d315e0138df30f66444c814920e987b113c84d8d3a88c71b7489d441b8836118a5a2c42b21d92cae11782690882252254dc1330922427244ed06f21851ffe1d782948f5f14bc2e2444f8856110c22787af0ffe007c54d8c551aae08a444e86809537007c7c681d9204245ea3ffc7ff1a9a432c3e5873f1dfe314a3d7c7af1a8a113c54d8d4d1a76432c3e5816d0c16060c29a84272332351c110927f0d6616242da85090a1a48c4213806302ba2ca421e81e708da4aaa54dc427165620e43e587c902da37cc6a68d4f1c02440c9508cf51a762a6c8f98cba9657182c2ff8d6c889f113c3d7d1d51a89113e3d7844f0fff315469e801d0856110c44e90ed20de1a043e68f09042e0bdc084811d25e23642227c7af084a00f4221844f0ffe2cac00e904d18a12cae01e84431ea62d123ffc597084a057422185210b861ffc00e83ed1562314432b851708da18dc26a8efb18c213c430989508fff41e410b842b165a165c21285210b861a9483c842b02ba2ac4628851f0476119c32b8c5709aa43b43e58e53096611b47ea8c3c889f009c22787ff003a317c85c8c5a8fff10ac7a98b2b0ffe316a227c425004e05742908f77003a0fb45588c5f18a217fc2274f7788563ddc5318b2c9eef009c0ae8ab118be31442ff851f089f13540c1844f0a6a30ac032843f08de11b47d6850d1eee3e725a0ca6320891ebe3d785971682007c9b393cf1aaa3f1c0f0873122f61ecc306920f2272366a9e7c01f1c2607647a9873122f61ecc309920f1ad644e629a86dd22714d9e2cb80630856110c29091d5113a4f3a5a0c7af085210ac01e844327a24f4c9b3910703ca18443e887c90f9a1cac3d982f721ae2d040235367807a110c9b38d3ca7a700f422193671aed4f462cb80630856148426a93cfa1da1f2c72993399e624c862488a2aa3ab10ac8ea47af8f5e4c8499c85ff1a894ce600f917b03b23512990c42b1ab247568ee8e128f5f10a4013803d08861ebc8c090b9209a35da8c0d04d1a852d169c78d76965735647a98d688f5f1ebc290923102ba460411e90010b8a166c2cc8657168a17fc5958f22968b05745a28f228f5f10ac3d7823d1a751ebe290923108ce01cc08484d50f5e11128e2cd690bfe35528c0cd430bfe34f2875c4251c3a3d160328e889dc304747704b4da14e0a941028ff2969716d4002834305291ffe53193208f5f048c24a8cf48f0741e41ff47138462) (ReplayFast.packedGroup 6 0x1f1e20b8bf70f8d192e047832b1bfe12840cb88c518a62b945538b3f0c9634ea59fcd771ace2406010822912012b96047832b1bfe12844628cb70b2e29f2325c64b1a992a9e65a8cbd0c9632fa35cc2350d72431a462cdff0ca332dc6a585771a9d128604784a106560fec10385851bfe2314294885f07d6161c204840d0ca2145c0ae846d0c6e32dc4abc6e307ad231619588c512ad29f69018a57887a4c12462cfbb118a34ec489c0210f59240621e842b00da1a0439e84d306991ff636e84f1099117061fd82070a520fac05581ae89430cac04789571bf612846a785f10b1621649ce8d46894337ec69d938b1a9d023e6a289570ffa128404789011226295c531860b208a000421584490f921ecc1f98535196e37cc80e81330e8e04242e0824d14c2386c67a84171de1295e5318a57208a3534531842b08921d1c2cb852f000210ac3e487b307e614d428683f108e237cc28f8a6302ba110c236846f14fa1e3480e824d0266267c5948e95099529f6297842515e230ac9a549139ade2f9a2c1c66d0cd2160a480c95714c61ff42508901167e244a1fac133049a0fd252bcae50c22184c5538cbc9227298c2158913004235dc6a08611084a1d1c7e48cf29227298c03690450e7e18443e59203197924064ab808f1226182c53193a11201244e4ab8a63011e24047dd8a7c920310ac52b8be4909b12e426187248ffb35142508957109a1ff44808a6312262b9430884250596165c28f84912002119c26a823b227e04746ad491388562e143a381090f62244a5c2c42b084a1d1c7e493409203298c4808b3f8c1641140108d3a9203298c21589010c22295c6bb4901885641140108d41084a0b2c3a3849b19e52136480803112ae12847dd83fb167e080429481cf00ae0fac42680a908561ec45308cf496833fdc5c2484d806221340718de526c12cfe4808fbb12ae29f43fec60b14c610ac53087fd0e8d29f64ab8a630856350452bc021165924064ab8a63094210ac047890117da18445e8490194c610ac4808de717dd240653e844100ca057421282cb0b2e14842dd8695120200841f68be508de118494d490194c61eb62158b2c8943255c0478a571a8a24043058d4f16822ef42508b3f197912861fd87ad09412406480842b14c6353c2ff8b41177a350c7dd8be91979350e2ff8a6308562fa465f4bbd8bfe298c2158bbd17d3094c3c6844892032fa46ab8cb91ab23eec4804a57811e255c52b8e79006201946a18d5923d64e2c3e88d3d10263a2c6aa85dd049a10fc7164d4394ae255c215819714c6182c7478d4316821d1c08487b1117d3a3e52b8957011e39e4018806509423a2e1fd820100ae14a41f5910f031606349054d43885629843a38cf522da357a250c60b14c612848c78d428943182c531805d085647ac3a387cb02da12849564e7988562fa45318de78c162f463a381090f622f425a0d0b900022d0252bc957011e2f9c6a28dfb1bce298c21587470212295a6fdcfbb1a99379e30891c49adf0fec3d6c5290402330c91183eb01563f5a12fc3bb0f5a097a661c3fb1bf530ae11d86c10b952e160ae8ff31d712dfe1118d44966f126c9aa8e2085431cfc3e58b4484f307e46ff82310a4641ec15081ed04f1255e0cb8c52888b180c6f3442f8bfe4d320cbc42f112208cc79d8109032e2dfc9b98cf5092a351c35984d512ad10be213920d032e111459b8d450c1610ba59bc44511220cac6ab8b3715ca4de41214a7383a20012222c445084e165c7a38a7296ff3dbc6a64b4d8c06473428592b296971b7495e4b3f967e38025a1c5891c352cfe6f98e8a8b2b3c2c2ca4b37832e3534217c42f08921f2c729816d1a8e4ebc359927f0b6a1014284923108ce13542554b339be62c9e3e49202832f065c65b4ae58c162e12557c4d51d1e480a4f5c24d13d52aae4b08d9a94e7065c67a8a73196d2a9e4b08d6a94e7351c08a849512ba25846a849eb8a6a386a4b0c59726a5257635684db12af461c88f49018aee3552222c197088922767a88f24888b10ac65b8d4f1a8a3804834912a832f023c4f590ff032e110419590151122022c031815d088a090c5948869806240dc7fe44459a8a065c21382cb09220cac01887fb07f63cec084806302ba2ca46a5842b09aa184422287b788ce3a2491845d18a16076c5a540ff9ef210a416580ff00e915d63518324870b076c7a44197832e0cac4488d4f16fe43fc67a85a304864de48818d4b0f9242fa195c08f17cd065e79d81091122085c0478be71a8a35346a785ff1f7638e49198d4b1a76351c0ed883921721f2c3e880090002001c3ab876b0f0a065c14a832b1ece3d4a13ac205264503f62948960811f023c13a905d1a96023c13a801f113a314c2ba8275011e03f41c245c9968a113e00f8027089d0e161c28cb6889f1f2415687c91f7e1ecc332920e870b173c5a2805f003e009c3e482ad20ba2c9c7df40fd889e15d413a808f04d203f40e9825d8cda4bf20e9c26902ba022c5a68ebe81fb09ec2e7807b04d23afc0ae85c904663cec07e81d30c0e35420e9c01f004e10ac41c917b030621a448789250f921f340e981dd0cca0ab41c287b305ee097498e90d68b9311045728077081a442a2bac275011e15d400f80271a9e17c48f581830f92199465b805f055a37da13acaa7011e064413a85c918ba))) (q (q (ReplayFast.packedGroup 6 0x2ccc6fe41278886480c3e4843d1be61ecc8db8dfd21e2105c126853509923f4c2f440c382be023c2d780c3024e246463141938d52064c98049db844e1acc08d817a923300ac18684dd1882126c63e915f0f9605b403f891902664cc463a47fd8ffa13420afc0c3024e31e40618127185e057c061812713b637fc63949db82be16bc06181271bfe0fec3058947130d057e04780c3024e057a4c3c245142d16be061812718f50e2626e91b10fa61da43e887850bfe261c6d0811b075a45540ba81d101a2015a093cbd1024e4dcc04793991a25049e047812713b62f4478a8389084e217c1fd913d0b5e05745ec8e4316ce2a225ecd36923f916be233850909ba10ac0ae827b1742182c880821d0f9605b48f785af02121624039842704863d1c5be8a888713109c42f850927324da4686939909ba10ac5d0860b220208743e587c9071205b46f985af1bfa16241268d19104a345a5e8c9db011e049c5e88bd926e62f745f2ccd71bfe36525eec21d09ba10ac88087d30ed21f443c2860b19ae344c0879277173a11046d84bd9884e023c21583fb10be185489e8bd917ba057459d8cd315f22a225ecc3fb227a119c2158bd917bb4da46684bd989ba44043e58e5324f2329a5e8cd770c2a33125d2c6b309ba462c3e58e5302da3c7a5cec0311cbe21f41268133051e46cc0b849db824e023c4ed9399173a2e949b98d30974b023c9cc8ba516664ed480e4ba5a6d2347a5cecdaf02ba0fec5d28ba1084e217c599901d1bfa04cc1268b9c8af3048c5448578974b137489e84671a2a282c8039278973b2e7484e8c8d068d2e765d28db693b7049c21389db19d637fc54dc07721fe090a4edc61513b64da466f49db811e18541fd913d084e217c0ae8b0708ce1374215846d1df241843e587d31ca61da493c8cb1068e0c744ed8da0951311b418e8ef893b74ec48b847ab8c1624fa0e9c60b2741049e0938d771806388c0474127811e074c3d58bf1180a276c093808f09ba10ac5ff82270d66046c88f819f0f96119c7d1817a950b1acc213913d07d2119c2848e992095049e0938f3a93b700ac1868bd48f57419c8358e23276a33fa3cfc09527651ad662b908b236d074e04786b50f3e1eac0e94919844e21aa3d5cbc1011e10ac93b90e483a7023c5f887ab03a5218e134825c83a7074c60348378d66376a0e9c4dd17fa2f04545889103a6085c1c48c088f572f04215808f09ba44043e5821d07121eaa1f7c6650cce0fba3d5c08f180e10ac59d860b09ba394c5428a8917fe302409791f30dba2f540878495065649e44ed84af0b1a163c234846b1e721a1a3cfc08f180a1ad671181cc8b23119c8254479824602548088fec86fb44f411fc46724f105a621e910d10c503fe91881e71e45030e06180ff1f763dbc63c40ff818603fc0af808e82cf3e94616415f975a388c63140ff811e1374215844302be35dc1ff90610f96394c89e846724f2388c07f415f846e10ac047852100e647842e281378212119c3cf40ff868a2f7206ec43d0d2a2a9a061c08f026e03fc06e80c31aee388c5d940c3888613742cb90790b7608fc19486bf06d60d6c1b2836f09e224644a8892f124622f40b4837d02be229446780c302ce133c4a987ab11c908fe120907881ff10a42c88fbb047e365404780ff023610ac83087d30ed21f243d987cb1ca6018c26e83ad22e205d40998f7908f2448423e9321095911e6047842900c613740ae84791f9232ba23ccb0124f2119c74491e081ff10ac83087d30ed21f243d987cb0eae394c21484dd01fe33849cc8fc91a4503fe2148f3b1ef20b2c07f81090266124423c8d228b23018c04784dd0856110c2c88d7707fe4c8489e906108ce1f2c3e68e5305ee48cc256811b1b22384c609459180c6023c26e8597085641843e58e530a424ce209bc08f15362e7406ecfbb18f10356729810f092a49e419584af08d211ac2c8859317a21cbc40088370d6a0edc432817301aa037423e8137254d2e765ce8d77190623145d94b9d82ba2e747118bac973b13746378ab918ca449c5d085210f9630b48f08e5300ca119c236846f087e49e47d68f9d093630fa54dc08f02ba2a6c7dd8d771b2a10ac8308fbb09ba2e745ec93731a252f6621590610f9617fc3e987690f921ecc3e887851ca61374087927906562f449198d9e97a30eb48d181750bae3fc25cec7d30ed21f2c7298fbb173a34cc8ab8dc7023645c4099909d1e263cf25cecfbb173e1f2c729842900c62e7493c8ced08ce01dc8f0843f23592a6e0478a9b1aee388c6014a9b811e2a6c5e88e2317f92f46047842b20c21f2c72988c50a424784233834509ba49e45ea4a9b811e10ac83087cb1ca6137454d852123c2119c93c83451a012a6e047842b20c21f4c3b487cb1ca6137429091e108ce49e45de8bd31536455c5fa4a9ba4f22f4c08d9171153612b25dec42b20c213743e687d505ee1f243d980db241e011c247c48f0a6a0744338857e970b046c7c54b3fa70245b41904ae5875a3b1a553c43d2216387c20e479f8d4a067a19cc79f06712316893905b1c25194621482cb00ea1244851464b9f923472250c11b021e2f62195c0612081065e3f29344811f12840478197065637fc3258c531a9619447bf8cb70056173c13d8d4d0c0633ec864863d225202fc29d838b0856096c3be8a6120e5) (ReplayFast.packedGroup 6 0x10ac83087c90f6637cc3e887e309ba48cc015807f273237f48c690f10266093429a8c3318ae3f040918c2d1a1e165c21e89610bd6311468c4c57885641843e487b321e214d46f98dfd049a4e643e887e309ba48cc2148d7b0b2e10f44b08fc90bd6342c6818c458d9a4232619c6110c1a2aac3894c25a57e40d25f4c43d08c52576248895c973701a42a98b699e9e04da323c5bb03ce037621e863b01ba1b142a190188b6b136c61244f38fa21e143e5816d1ca61acc110927f167616d4147858f0c8e13ca59dc6b325ea49fa31dc43d0c75253624c841c8303134c0c0441ba1063482117c43f272504de061822f026e106c6b78c7890cb3eec12393448d6b08ec916441b818608bc09b8bad011e449c3e4841b20ce04cc117842b0f66435c2388443087a1ad23eac5971f4916065cd91da8837030c117813718f2023c2159061018608bc09b8c2f0186023c117813708361f243d987cb1ca6137422187d50b0214d49078bac8b0309a40fd827b0a523bd42bf8581081a4c541f685911f511f56061822f026e106c5d6808f018608bc09b8c730f921ecc907853508821f2c26e842b08862cec305895109e21b742f18bdd0b120caa20dc0c3045e04dc215808f02ba106c5528c370b2e16ec28f86a50d82119c0cf811b1865106e3e687d50f921ecc04784dd018608bc09b886503f6106c5da920f0a6a3bd4294840d0afe0fb43388b6890cb1f4c3b487cd05ee1f243d987cb1ca6023c26e80c3045e04dc215815d088614a45d08bb515b2321486b920f08e214d406d804703a2055443286dd0afe17a433d8ff690cb3284278886520a625325d0c44100ca165c28f85bb1f3a119c3528e3297374cc47184b6981b63a9a58fc51f1f3a39dc2dd45d98266427c6864137a432023c09b84270bb210ac6ca8b3b0f3f46646cf45d9885641843e58e5309ba0574294923108ce49e48259231084e46640f3846d16d63f5468744a98fa61da43e8878508822e7209bc4a9011e04dc26e85d9222a4e64099909f1a611766254808f026e3f049cc8b688953023c09b915927324dcc68a430d8822105c71885ea826f10ac047830d095233ac2cb8fc10a5e147c09b8e4a8953137421591590a5248c423384470f96394c93c8c56861b023c0ae80630882109c90c830d091e2e6c6e084a9183e405403b808b10d112a621391270fa61da48cc8be8891f165c11e9000861b1104294842b20c21f2c729851722b20c34918846709ba49e42138063023612b4248841d0b3e109c03180ff103e2c7a186c2391b4108be061808f0952123c1178c2f09ba31f45d0915f0f96394c1868c7318f214a41fd83eb08ce412c9ce8c74861b2e846398c7909ba457c3e48df3203a04cc6fe85f100560c345d68c41030617649ce91db1c6225a2117c08f045e1e7a2d6c5ad111b219c825479f99ae017c01584dd061a1e7c8af87cb0f924ab46f98491203a04cc84e8d128f3f13746228d330f3e4452117c42b011e110c213852926f222341f68467195e00ac26e830d20c21f2c3e48e531be6412c6fe824d19e22e84704822f03f642cc7d481091c864c4c8098d1899e3109c8cc919f1a4d32be294842707da119c215808f09ba41843e58e53209649e42139199233e32aa612c6a90e111c4e84f8d20891f12a40618c2518f231ec04784431f761c4c2478caf18f9123e28f846709ba10ac83087cd0faa1f243d98fbb0a5230e45d38c31241e036c2ff848f226932be5d08c72984b023c0ae8427184a32bc6e98ceb27322e846988dc1024642ca657c42b1f8214bc28f810908ce067c3528e4b1b6232bc5d08f6f1b2932be2cc859b160203fa612c4dd085614a49bc8e392462119c83087cb1ca649e46128c571742426c6cb4c57a6e632c2612cc2519e234d401393b500fd31166769399024634ca616c1231a2d2f4664f8bd1176d2da60918d128953023c5b480c3095230b463e4bed80ca2fb2616c42b24ee110c1d38c7316762f7663a916d18812da606184a917ba31e4047806516d22ed45f6c0311d152da626e843f0856110c7dd851f176e119c29390610f96394c93c8b6917512f7604780c30952110c01e8bdd271e32625eec42b224e1f243d990d708e21f2c7298bdd18f52fa68ca8da097bb137421f851f08ce49e45ee8329023612b4248924b18812f76294815d087e2ef45ecc15109364e048b68fdc977b147c237846d084a3114554823b0d8248ea40ec53508da11bc7d68bd88953109c254808f177a2fa45de881d00f610ac5ee8b3b17ca30325f4c81d250a110c01e88390f96394c0b684dd206614242d68bdda33247cc5ee45ad8d6616b441b4bdd8856371c93b8d22977b14a41f6842b09c6111c3e58e5308ce49e4825919923e6343a254c43f0856023c2718bbd084e48642548e39183e44646e0906100ea01dc3e887d30212085c3c28769173912a60478bbd084e48642718443007a036c1ff8f99227a119c2544bbd811e2ef421384e3087e0194215852926f20fb42338bdd20c21f2c7299279103e2f7a5eec467047a3f04084819f0d4a451a5dec427177a023a254d1270f961f4c729876924f246648f984a91b42464468f4bbd8a520fb42338bbc97b3143480d4bd19f76326a599c01f21f924666bb8fbb17f516be84f8d0082bf2b946cd83b11b21049e252829a8187057c09380c28993)) (q (ReplayFast.packedGroup 6 0x17ac37281f48b5b16244a385b082cf04e4069816718f2136e0698fbb18f50fd60158df30f6638341fa901c8513136c88087cb00924a2c82a416781a631e40e98138827b102c24b8ef910bd04e609c813d02ce0a245f98c0d181e41e401082171d810a260b3813d24061f2c39f8fbd17e1059e09e813901a62ed40698bb30b2e16ec83c8baf02ce184c3bf8bb882cf10ac52b8448827b04f42e7816724064dd400e802b00be10ac3e587c90f9a113c39f8df3055a0bdc5a890ee82cf00ac0b3920303031f2c3e6873f05ee21c4144886082cf007421591791072410c3e4827d131904f609c85cf01a610ac061815b027a32146328ac3158a3efc22384db155504f609c80c302b6173c0c08d770b9e030c0ad8181027a184c0b3418180be17220b3c0d318da31c42cb89f720f104f6061815b00be01ec2e780d310721f242278c6d0b2e059a09cc181027204f42d68bf30b5f481486145ad830204e409e81090ad710ac128c223264d04f606980c3175e182c0958baf175608742d1824b11f504e608493b700be173c06980c302b604f4061811f027106060c0824f04a224045f942518446182c3178bf0849f034c5d64181885606040ad9099026d0606215808f01b2093c00e8eb703022d445a78d010ad62ad2127c08f00be173c0698139027b172463241398056173c069842b0c16432c59990c903061f2c3e887c9187e2adc5598251049e14d419587e31be616342c7901d0a8204cc09e87f30fe23d5c3cc8843027231c20c0c2290302430a2b5c73f01010606340873f030112a637285e688bb071c81344458b3a141a06ac42b0c1611243e487b30fa21cac3c287cb0ed6087406a437d9f421ce2149c63b0bc907366f987b31bfa43c412784f70a821fbc3e1413b933a47f209cc3b50dae16d206cd083011d034e09c80d316d210ac06c8f6f1bfe4a347a7808f20c21f2c669816d1ca604ec66c40d9884e04a40478f6f251a073490c80d9085641843e682f70f9605b4729813b1af23f1c60241cda51a3dbc21584270252023c83087cd05ee1f2c0b68e5309ba09ec22181cd2166042409182931f520df46554293885641843e5875715d61f243d9816d1ca6137409d8bcb160a32c485d90d7241e125419592790a6e12bc344864308ba1e920e6c29302760732149cbcb1f8e332a0e6cd731f8e2f1206cc6611ae641746d040d388562da40698427233238e406c8d911e9e023c83087cb1ca605b46cb813b89ba0a4a06cc0d302722da42138611220e1f4c3b4813b1e9e023c26e80d91e7612a408481cc81b33d3c0478e39084e466406c91070f9605b43088e5309ba16b49a38bfe81b33d3c04784272332368488387d30ed2137408d83ad02ea45c405d87d10f0a18446028b7916ea079485d80d9030504ee88387cb02da394c3088e39084e46647a7808f09ba33642d68cd281b3036409d40d381a60bce2138a9a81ab142c06a42938c0616b209dc53b05250356308842b03b645542b580050ade0a5414786650a760aa431f82f3057a0dfc3c48791005a11d41f840d396d204e45cd842b0b4648cc02680d31e9e023c26e90610f961f4c729876b0ed203546c8811b19a204ec0e6c031087e405c8b28e5f02663a1c0b880d11d7504ee2148077042e046c2cb8f79132611041658651011630cc099826d2216124479881731ffa14241a18a7281ab2e6c09c8b6901a63d3c0478f3b0212048c0e6861108563d3c04790610fa61da43e487b30fa21e143e584dd0852168c026923303b6467406a8077042e10fc5ce40d58eae394c2d1806315d62bf457f8cab01aa49e43db8ce281a748cc214806308863bdc7e1808f21c2042409180d31ae210ac83087cd05ee1f2c72984dd08863f1c5eb927908ce18d2069c42b20c21f4c3b487cd05ee1f243d987d10f0a1f2c3ab85a3009a184409d844503ca42ec86b920f008e199c29d80d901a616bc1498d8916a63a22149c4dd075a45c4149838b1c6916be90e8b08888b2efc5418bd30656162421f8aec8277184421590610fa21cac3c285090b4601340ed88c5233a4adc60a8a931d1104e66168b69027204ec30191cd19f61f2c0998e5302da109c7a79199011e13749cc85ad088a048c6874445a33221e4687413b80563d3c047807f273233aa09ccb69185a10ac09c928d0276180c7a7889126e6023c10b9399174a343a09dd28d00562da485c8c2d00c610ac2218da1084e3d3c79d9373011e0424830807f27321f240998d351be61ecc21e8dfd2242093423887c7087a209420e895d1a6d04e6015842b084e3d3c04784dd20c201fc9cc87cb1ca605b467586030b5a04e410b8079024604bc6ef8d02827300ac85c8f4f011e01fc9cc842b20c21f246f987b321e214d467586030f96394c0b684dd0b5a37f4126813302721c4c2d78b43088904e621590610f921ecc878853b0cca1f4439587850f961dac015807f027604e40e686030a1619145a64ceb826633ac0918d1499d721e468a4caf90f2347a322c1db052a00142b782f905521912622c409081a46da5b4c06916d130b60158c45217210a42158f6f0252023c8308c2d00fe4e643e887c902661e1465787d50e2532be01590b9246618440ed919d1b4610a47e48d0e98af3a2477b4c45885201a4094813695d7487457544a980ea01dc0848217095130ce7b78d70985b) (q (ReplayFast.packedGroup 6 0x85c8d24029853a138c21584470f921ecc6f987d10fc61f2c729873f027209fc9e484cb005237f480e8a0b224204cc17a8bf51e522f4a17ac667049a4f24271815b1aee09ec221820707f604648d282170b5a2c24681931309e2342c4f986070d52404c17a847b0e1916b624d93311dc9164e6ff8fbb1995132e5f88dff1989106e86e8eec853b09fc02e842b053a00ac20d801d20e243b43e487cd1be61ecc15682f7229e199486f441b811e35dc09c841b14062fe4290908323c22f4c2338113092a2aba20dc1391aee023c5018389885629848418bd2853b04e4047827f1aee0a7400e82a1a0de3c240848cc50f622ad467f429da6fe280c5df427f804209fc1c480210272023c48982250542106c265829d1805132e1e3920323264cac3e4441ba4061f2c841873f11ae348a150c02102720a84601841b00d6235c084931b19ad106e010906e854309ec5f2427f80420a8499b8139011e244c13f829d8836480a13fc2170452089413f8c050a42132a13fcfbb040e36841e3827f053905d60ba80d12211106e015802100ba10ac3e4844f0f660ab49ca8df68543008409c841b0b260a848388217044a4dd40478027085641bc26a90ed11ae0d3c3e680d105ee21840e885ad0a42109438c45ad9b420f1c8e98d148b270084287d375011e41bc46b84e7a106329a253d375011e41bc46b9356883700842538dff083631ac29087ad0997109413d82b7269e2a2c9cf44a78042106c2538fbb1781129e2158bcb09aa0fec22387cb25da1cfc848808e883710ac87990c2867309ec15b82070b0a37c2150c22920e10a264458cec839b43dc09984ca8273034c0e68c73039a04e41448dc31b0a00841508c1126ea023c83788d708350a866c2802108563eec6e2822916590a260e6833905122fcc00e906f09cd0a2619c81cd00420e240478289181a41bc150428980422d9414484250a420fb4236846f089a41c410b82251b22450c6cd85fb2472060c0e885352101113621584d5088e420c3e58b5d17ad0ce60e68d7100420ce40478389885642c219cc1cd004210ac1448fbb09aa111c3e5873f0543420c46b8d1c8513034c21584d50e5a1a020e6c1cd054235dc0e681391af60a242ff915b0f9237cc70087cb0e7e1ecc3ab8e5301a610ac2268bf11f760fec5af8b5b199600c426a8e6d011e481c08c90910712087c000800322da44dc1f98d0708e614f424a927922a20cac92f80fb08d6164c19c444d809a17fc83891790306074429a82171af2109429091e108da11bc84042898bfe456c3e487b30fa2204c3e5816d1aee017421582230b6a162c75b854525c24b8c93980010d16190489b83f308e614f428787e70e5e4e8453f41f5844610ac70082530e961e3439f816d220201bc25392e2839b059c061813901a610ac26a84470f921f346f982f71c2607345e88e0103ea0a245d941f583ea2e9c7dd8c36839b10ac26a84470f9a0bdc70987c91be6034c0e68c9b17663804144c88b1869073610e842b09aa111c3e682f71c261f246f980d3039a380461781f591162eb20e6c4d501a610ac5db83fb0512034c65184ed127504e609c81cd03ea11342d8842b0b5a2f9401086352162023a2d6cd95004210ac2d684d50d02085c1149079181d16b68388217045216b22d8cd770856135422387cb0e7e139c5f986351f76023c6c192c72349139e9ba8ab5011e420c680444d83ea073409c842b198e33740108b2d042e08a483c8cde83eb073422682a11aee034c21581f50c6a3eec04784e3088e1f2c39f872d234907d621584e70b2e109483c85bb042e1a9483884d51f92111c0fa8bd289cf10ac2738bf90446182c530920701b22f4a273c01d20de466c438444d839a04e422682a185423ef2226c42b1aee135422387cb0e7e11345df8fbb07f61eac665444da6ea2ad432c808e839b04e406180d3039a30c46418c650c6a2ebc00f80d30856135487687cb0f921f3472987b305ee453c8fd90830a6a310c96c8495065612ac2c486a50b76256a0e6c0c301a6073461a8d7701a610ac26a84470f9a0bdc709888b1765073606185e50c6a110403280d30856059c31781cd0b2e109429085c31f3a1a9424891d5177213547a084e70899073606981cd0b6118be0a5806525b2208431792c30a86102c20b8499092e01342d88aa71df21aec2e1463587f639b2317c0d3039917960698c2e8b930744145918900ad1136309844c8b6b10ac00e8eb68b63034c2158bb5186e0764709801f029645ec39886130f663284924914e8b5f034c63c45ada0f2365a264c21720f107365998bac82cf034c631413982ce10ac0e681391aee008426a92030d021f2c114873f1b82235c212864a827307340b381391f7613246c1920300421f2c39f88d72122036468f44c987f616bc2158443087a13549018a610f9234046f987b32106126c80e912116962c720e6c167039a16b46bb41cd82ce073409c41f5900a497a0e6cfbb07f607d40e6827f849a13220e6c5cf0b5a0734901808f0f960464482873f00de09fc49f45ada40a3ef20e6c42b09aa480c3e587c92106394c683925f06561a240e641f587f63eec305822301a6261a0b3c1390056034c21580c302ce2d946418ac71f760fec642843d24061f2c3e4816d1be61ecc706901d21e2093409985351eae256c6cd86070b5a) (ReplayFast.packedGroup 6 0x1f443f1872b0f9602f406981db1f92258402486cd18822aec63f832b0cea15bc385870709ea0ed43cc41d7827202f4069888b185d0366014842b09aa111c3e487b3017a034c06c80d3005202f406a81d7185e023c21f8065005210ac26a84470f921ecc3e888130f9600142d1804d017a034c10a8ac7190e096429c8fb1188611c424d815109a23e7436685890bb5085605e80d3042a31f212cc4251ca60cac93c858908ce3e7481183ec842b00a421584d5088e1f443c281db233a1f243d9872b0f96394c05e80d30a723ec42b6847b24f22f720ebc139005210ac26a84470f921ecc3e8872b017a154c06981d7187230c429c85f71f62076c2b68675090630ec276894f042a039c4b941d7911604e6014842b09aa111c3e480050b46013405e855301a6110c53a842503ae04e45db8597087a46dc5d3806518ad04e6014842b09aa111c3e487b3017a034c221918d21722e9c011813883af00a406980bd0886154c1ff8baf041e210206fc0290c22183455540d9a31a31f206ac5f70c22321a002c00501b1012621e84d1082e17aa017c4ed0531001605e802901a6180c8e6850b0fa21f2439587b301be001413d802f03ad00b63548f9a800b00a48e687d10e56180c28580df0f921ecc05e80d3005a096431e90f10cce14ec9e591cd0f921ecc87885370c0618f423986670056432467d838b0fa21cac28580df0f0a1f2c3b5816d0856076c10e80d5009217442b78b4d052a001433986a707760aa478b4259805247343e8872b0c06142c06f80bd01a600a40168c730c06142c8e687cb02da1f443c2876b0856076c10e80d5009217449b6828f052a14ec1bf825e83bf2edc6ff8c38805f47343e487b30fa2204c3e5816d0c0610ac29c918d0b1642e497f93770bba176c01786a7071a1b4c4ca8258805b02f401480d30fee2b0c562802c83af075c31e90f10cce14ec55d91b483af02f40698bad033f02f4069829c81bf077c33b856e805b180c28591cd0f921ecc3e8872b102610ac29c918d0b1642e495b85dd0bb600bc01681df05d9036605e80d781a631ea05ec02901b202f4823811326ea0074013805d08561354876834f0f9230f406f80d71be60ab48bc81831b0e40740eb86650e0902f606c801d017a0a8206cc0d904fe165c53e819e81b300a40cf92030f921ecc878853b0a6e37cc6fe901d07161f2c72984d50aee036413d842b04b61ddc3be875d05ea2984195925f0d121f0217ac19f24061f246f98dfd203a0e2c3d99121017e1f2c729873f09aa0bd405e805d0856110c09f815b023246941a5849109361e5c25785a91a0d0d2e3d9912108e237cc80e8133087a1ff217ac029033e15dc05e842b1b1e480c5308cfb0f963424099873f0936420c998808f2792362213fc0bd0052067c2bb8d7a833f036405e84ca828f2fec6ff8ccc81b3036405e8d7081b3036405e8029220e1f240a385770faa35ea0a3c02901b2168c05e81470b9e165c0cf8cff084a3d1a0cfc6110856044c001821f0e8d051e01480bd085633145f88d7b111642e404780012161036605e8d710052051c2bb802b017a034c30891071b0e18f489487cb0f920934238853502da37cc80e813301b2386c21e8589082e13443968d790dba3cfc6be40d98052441c3e5873f017a10ac6c78a61044634248d280d8828f02f46b880bd1af200a488387cb0e7e02f42158a610446469404783892106222c65240bd805210ac05e91dd1f8d02f62158029017a0084858819f028e10ac01084d5088e1f2c39f806b11ae09fc0848dff0f622f5213fc0210856135422387cb0e7e235c85884e7011d098e8418caa828f10ac0148021216202f40a3819f8aee480c3e587c90e7e37cc3d988d71bfa40748789121017e0e2c29d825b268604fa0a3c02908560084858808f017a135422387cb0e7e235c0a3844d004210ac85881939116023a0a3d083195104e683b852681f7412483640f78232067a001c8390f961d5c39f842b0226125419588d70002000c89490f701f614dc34883870b2902f601086111d1900a601480bd0b5d030e07b901c817b02f40148166817b064c05e805f04fe00a4061815b085604e40a3844f09c1051e069842b15c62b9c81041398052030c0ad827f017a064c09c827b003e009c15b83d309da4ba417a86dd26a60a6439284170e6219ec4118f550082010c0a380cb08be03440e88263215e0a7a17ac0d308562b6c56f9020853310f41a64193817a09fc01480c302b6017c00f802701a610ac87687c9055a2afc6fb40bd827200a406180bd01a6179481f8c7c817b09fc09c8029018602f42128521003e009c01e827b056e034c21584430bca052c91f843f12c609941f483ed08ce43b43e587c90f9a394c3d982f7229e0104021853501a207442bf907f0e3220f411a82990cf63ea40bf8c7f021249c205ec0d318f6007c01380d3085617c42c591eb030645ec3e587d10f921f340b688130f660bdc86b8041017a120417a819318fd0bd6332815b04f61ba41e984ed111e28c4156834b13de0e0c2ef419383264a7a14ecdff185d09fe01480d318f200a412783fb027200a497680c280530a749ba813904fe35dc14e842b0886138c22387cb0f921cfc6f9802905ea4074505813317e23eec68391a509364cc44fc42f59aee164c5df8bf9074e148421289191c3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1401485970a3e119c800821710a105762cb851f08ce1094297808f0b8604de35280f681e3147c2378031088201942cb84250a5e1a543629095106606349679001206e02940d740d9800a02f62cb823b200101fe10f8da2805f039c920402980fe00bc015802902b604dc85c80d880ff00bc015802901a610ac9cc906100fe1f240998df30f6637f489090f1049a11c429a80bc81af476c7188048817b3104024849b0b0100be0698c2f017a00ba06ac59d212a0f9a05ec02902b604dc21590610f921ecc8a78553088600f41ff87cd05ee055406d80471146157c954402f8052056c09b842b20c21f44409855301a6110c01780bd01aa03c40ae80d7190e32142ee842d049a4e9462140d781a600a40ad813701aa03c406b415d87fe24fa06bc029085641843e5816d1ca6137406980d7253a31f42168bdc81e300a40ad813701a631cc06980d5175a00a421590610fa61da43e888130f96394c26e800501a631f429c851f08ce49e45ee811b22e2485c09984051de62a4205ec52703bd00be0698ffb005e10ac014815b026e41843e487b307de00140698c7320c21f2c3e8878502da394c26e861118f64a7455d8bdd01e2043c24a832b1d5e12bc2c6858f0b5231fc01686dd24f2173c0c8846b08d21cbc4008789107e0afc367891f058e073a017c4410052056c09b842b20c21f2c72984dd00ca154c0ae800501a6110c2d1859704fe3e7428f852f006212442339217095649e408d86a5177a490c04a849f04764b3c5649094805b078c1d982948053074c90181d3017a00a4016827b0b9e023c06987d10f921f8c6f987b31bfa407489090f1049a06ec099838b017e11c43338535005e01243668abb18fe096c26a86070d52067c3bc41d381a6023c014802d207e30ba0e7cc41036231d20cfc7070e120be43c940bd81a631ec01680291efe0012016c02d017a073c21592030f921ecc8a790d708e214d490187c91be640740998dfd049a001429480290a2e034c02486e303a610341f68abd033d074e7d28028839f02f401681d301a631cc21590ed0f921ecc86b8473229e1354014808f000a034c3058c2f0a6a1f2c0b681cf25b2097c860858924fe0a7212fc7cb1ca6173c126826d15822aec55e8c7f09e63b443548bdd18ea1254163812b2489074e02680050a5200a428b808f01a610ac26a90ed0f961f2472987b3229e435c29a847103a630dc56c844125b2052c8418ca118961254195858904be0a641f483eb0816425437184d08533073c28b90c104da3b4461283df25a6425212fc109025612bc127c6ad1b41074e28b851f17422a9421e90950dc63f7a05ec005005a14a401480d3017a074c5d7920310be31143e441d384be00b40e9824e84bf00b406984db175902f6016800501a630bc05e8bac805b00b412f844301a600f41ff802905320a845008c82854300a414c842b21961f243e687b305ee435c2d78443007a0ffc0f288df008e433c241894084bf00b40698c7301a631e4069842b011e0014221803d07fe3e6412f90cb0f921ecc86b87cd05ee1f4439587850f9605b4729860b030614d401481e5008e1354241847d0ade2cec28483e9081a386c126828f0b4e30bc14ec32b17b9097e01380d3000a06442158c9915a62b5c64281e50c22441c89484d50f961f443e487cd0a6e420c729872b0f660bdc62590d7008e12541958473090611f4255856f0d1219043e28510805b097c01580d300520a642d1802d1906473467d86030c7a361c89484d50fa204cc238824d0a6a1f8c02486cd0dba366c4ad8f9a805b00ac06980290856182c22490c90fa21f2412687e31be61ecc80e912121e204cc23885350b5e135402486cd0dba00b463f429981a600140268299158e3214901852f0a3e1f246f987b31bfa407489090f1049a04cc2388535009204e437190948533013406985af18f6001428f852f0b2e00ac06986111b0e44a41268535027210f42f586e3033d09fe1ff8f991769097e0698005011e00a45d68c2f24ce30bc56080ec84b3127c7c241b1892a4ad2014c0d3005231f20a4ce0b07f6004c2e08ee2805300a404780d701a610b48418c40817b0fec7da402981b202f401480050a46168c02684250a3e05242f281b103f608567b181d7a0fe42820d8c027085e034c63941499f76093a05ec029011e0014221938f000a3c1c05e814901a647e461a414981a6005c61740bd81a630c42bb8c828053001405e8523005201942d1804d01a610ac0a48ae121da1f243d9843f229e109440e851e8293023c05e8029000a052406981b10bfe31ca0d8c0050a46001428f842500ca168c02680d3030614d409c843f02ce067e560909482cf166c4a641398b32143205ec0bd0051037e0d8935f060102f601e800508864e3a014c08f1116093a002c005017a059a002c029000a477c7e340d981a631f2002c42b000a135422387c901be165c7d280d881bf00a421584d5088e1f243d980d9231a034c05e8c7c81b304e40cf842b09aa111c3e48df3000a110c06c81d7042a37f406f824d133e254210ac42b09aa111c0eb808f01b21f2c00285a3009a02f40698c2f084a3f2421e806518822b0412c41d7800a036405e80d303ae037c6398005084a00a421584d5088e1f243d990f10a7614d4890847308ea199c2388df31bfa093480e838b0266) (ReplayFast.packedGroup 6 0x59606c80ed017e00bc2d1911b005102fe01580d304f600bc014842b0c0633ec2bb863d1b0e44a43a380bf071611c412685350a7608ac12d877d0eba035c530813e81af04cc09a8da301ae343a076c0d901a609ec15b800503f208b4973916f0a3a004c2818fa7011e03b4014800516e613940ae8d1281db001406981f9045a45bc0098fa7011e4b9c28e853104f60adc01784430c06473467d85770c7a1f2409a847104fe2df40ae8d1681b3034c13d82b7005200bc6ff8005085603640768b0119c208ac0fa806f011e1d1414c880b10d633b2076c0d31bfe00bc014842b0c064bbc3a340d9800a034c0fc92e70a3a09ec15b8dff005e00a42158af902ba298465340d381b2001406983fb0a520fac10081e310ca3f5c055922281b303b40c9802901b200bc0b28d91045607ca06cc0d901db00a40c9816504c50366014802f032605946c8822b01b22d94002842b00de1cfc3e591cd1706337407692850e8d059606c80e7033d0366014808f0232064c04782791b2203648eb80290856059409981351e52343213cc02f005210ac0fad0972791036604780290232064c01780d90c062f9206cc193011e138c014842b08961f2c39f806f042e067c07180eb03ea03646ca41f5800a0b1c8b5819316ca2d9c6cc8b4119a1067e0028193005e4904014842b14c234320c9c0d3005e168c00281930402067c07383fb00ae14a43f29287122d071e163812b015d067e2158029005e088c3059207011d064e014802f0446182c2159207011e039c0c98109022604744da819f03ea071c8418d0e838f00ac00282c7248202bc05b8b0f1a2e025c2378d8722523a144f5419f885600a401782230c16481c0478193021226d4089819f0f961cfc8a58001210600145878ca71a2603b485c8d16833f10ac909802e832700bc2b5802881ef105c1fa407f838e1542017c029000a01fc01781f901ee046404780e71f4e016401183fb2172067a07bc02f1bfe00140fc80f70052064c1fd92ed011e33649d481978a52065a0cfc0f71b5d00be07b807f0b9e01340028029005e0fec10085290b06217c1f5840f08162fb474587e51fae085c16382c5015602b488490111a4a01bc39f87cb16ee44b466f402f81ee00a40028193033e044c08e81191a623684017808e833f01fc2e78005005210ac2fb90b90002410c10b83ab251d064e07b807f01b236ba07bc005032601fc2e78279000a064c0fc807f00523f84297851f084a0b24233846d1e0e023c08c804d005210ac06c8b7301ee3eb43f5419380fe01340148005033e064c1448262832701fc0148005225a1f246f98e01009a0a2408e802919a604640c942899f76147c2978f990b9e0ca411d86b503be0a241d5804f0b9a19bc29c88a6833f001428f846f08da119c2128fbb0a5e01fc02680290856036414e8b831f5a13540cf85c2853b3eec2ff8747043e0a265b981df1b3d098e08e8d9081b300a485c90bf0002415a03fc04d0052001403f80d9051204240fc8119011e039c775805907c64b9c1314289809a01fc06c8db5009a01fc06c8dff005200142158289011e0a64337866d0cd62c1c90187c902ca37cc0998dfd049a012214cc1f91dde0392144c15b00fe013406c8dff0052034c21590b120c200043e587c90e7e37cc3d9806f07e60fc429a847119b237f480e84e5049a04cc1448da101ae2842144c04d00fe00140fc844325ce14c428e827f9be640740998dfd049a012434e834a81b309fc00281f9046214bc3f280291f4e036213fc00503f23f847dd83051efe08c41d5851f0cbe119c29787e5084a00a4215846d015a3e9c0b1808f173e47fc07b40d98232023a03fc04d00fe36d406c804d00fe00a41318029000a0464089808f01ce490468a40d9809a01fc6cb804d00fe03640148da1043e01bc39f87cb000a034c13f8529040239f443240d9800a0b1c06c852907f608047eb805484ff441c6d74263823a36820f1c52904020b1c7eb8cc281b3013403f92d70052001421588390f961f2439f87b300d600041f9853501b214740c6844481b30ca4026800501b22dec0aec31d212a491a06cc0291b5e000c68a407f81b20574002851f08ce1094297802903c601fc6c88b892406135408e87cb0e7e394c236846f00de12cc7d68217205901fe06c815d03c600a403f825f823a368a03fc02900fe07ca0f1c00516fa077a0aec15d0052078c6c8811d0b2e00140149001042e07ce902806e83c70574002851f0a5e11b423781e3164e00a40028df30f66407487881330a6a04e4084811d02262dac6878f9f0c6d078e7dd800502ba165c212852f005210ac2e181e30d6e400410b87470c22184c6d941e38b2e0014212851f0a5e170c32b81d392c21b120aec597000a1094297823b0b9600a4002852f0856074c352851f08ce03dc04740d982ba03646cc41df8a3e11bc2368fad084a14bc61540d9800a147c23384250a5e00a421580d91b2242b408e84d5033f1a940f9415d800a147c2338fbb005210ac0ae819f00fe077c04781e324ae493c08e8ce283c71d1c308828883bf04640378e6120a1067e0ae80051f7614bc11d83ab0272067a0e9c12b1cca0b1c073898a839f29bc716419f96fa001411d86c1000a109428f852f0b96166c84a415d800a00a421580d902ba222c0cf80290377044c08e8262833f)) (q (ReplayFast.packedGroup 6 0x1690f85970692130489d4003800610ac04080bb000610ac0149099011e0174002804d017e0424089811d005e035c9ce825f19a6343c2a284911f09035e01480030b6a364495d8164805f10ac0148003009a16d405f811d02260adc84c808f005e001422181e30176013400180290b6a02fc084811d01ae044c15b842b2132023c0028165045a180c2f883ab19da2e7c0dd8d3281af00a400185b5250a05946c8404d805e00a40028443026e047406b80fd009a4e747c78da0809b03f406b80050a5200a409b811d02260424026800308564264047801d1b2205ac2538d1f028232ba0b5c23b03be42a457d8f85162103f60018027005210ac07e818102d503f606b80050a5200a409b811d0226042402680030856426404780270302001428f846f08da000c0c181650a6a334c5b58d0f0272096431b40d7805204dc08e81130212013405d800308564264047801d005e0014221938f1b4205ac94184a7032608b406b40bb800610ac040842b0052000c05d85b5017e04740898109056e4264047802f000a110c0eb81ef19a603f40f141ef800a02ec0018029017e0424089811d0856007484c808f03ae08b41e385bd0a1d078e6698b6b04f2343a0ebc029000616d415b80051b2205943018d950a2e34340cfcb6702b905960148003003a0014215844920861f3410b8ff48177000c21581650103020405d90ec82cb000c21580292132023c00e800502ca3dfc05f811d1b4208b41e385bd094d05960268003085600a40138005033e145c09b8113023a075c0b28da103022e1c0ae8d1e82cb000c0b2802883af00a4001801d0856410c264816a833f0134001842b00524264047801d004e00bc0028443271e05ac09b8113094e064c0c0c18121d9064e9c78b8704f2347a0b5c02900060074002842b107611248218109023a1f3410b8ff51b41059683c821720e104de05f800281b342547c94003805200bc0cf816b02ca1f2c39f813700060014603857701b105ae0cf9203033e01ec014800302d600bc00284430f921ecc8788535180a3e64297851f084a08c41ff846d08de07ec84040d981b24e746014137826e0596901819e826f04dc0028003033e01ec014816b005e10ac22187cb0f921cfc6f98dfd203a093409980d9273a075c5308bd4826f00140018f7f02c9000e001819f005600bc0c98c068007067c9018003033e0014017802908561f2c3e4873f1be637f480e813303de04dc28b8bfd049a0944543811304b62f5209bcbfd049a110c1288a870226075c5ea4003833e480c0cf802f0052001421587cb0f921cfc6f987b31bfa4074878824d026614d409b800303c64cd4796830d0805000e3e48df3033e00bc00281f5000614a4602823b1c39096e9988c8d02b9000e0fa8329203a04cc6fe824d009a173c0178029000a110c0eb8ef70a5e303c5ef8c1f0c22000a0fac02f084a30120ebd331063a491c2058461191a098a09bc07b088604dc0eb8f9904761e0a0ebcf29278d067e5a281d7033e00bc014800503ea096c53c8bcd0b1617c4216885917762f140f9c06703e5096e0fa87cb0e7e075c017802904b6036699480d900dd09e67c2825908163f9423082639e363bda12dc25b033e0f1c002822d00ca00bc1bc935d0d32098c1938a8b03e5098e13282a284b700a4032842b03ae067c01780050886149c54f81f314c22f820fac02f1782067c3e581d704b6001439f827b056e00bc0148263011e3afc0fa8141042e4cd40374263a7922ffa12dc005033e01940eb802f005210ac5308a8b03e62f520fac08b151640f20ebc19f005e075c60241f3812a09ec15b822d058e0574967851d21a5075e0028231084a147c297827b056e07cc0fd81d71eb107ce01784431ded067e21590f3033d07be06c82511c9a01ba0cfc02f0052067c0f981ef011d07ce08c8028836f088c5fe419f833e00bc014842b04a22ff20cfc029005e06dc0f1819f005e00a40f7c11321062f520f1c06f01db03b45fe41bb9f0a057420b851d0a1906de026802f000a301454581de833f00bc01480050856067c09bc08f234a04dc7938c0e826f085c047852f0a3e119c09b85c4833f00a4047802f009a00140db81190052067c03741b794f2077c5e5419f809a00bc0028443180a085c2978425271e1ad48e18e1d03be07bc00982e31eda27fa040c029003a009c02e8005032210ac39e87410e7e37cc3d982ad05ee1f2c6fe83ef229e218422482830aba020205dc02910e20074013805d000a064421587c90f9a37cc3d982ad05ee37f480e83ef10c2010413e81b701760e2c86f82fb059a42ec3bd4193885e2ff20b2c02f180903b610f8bfe81b304745ff40d7a3ba4bc2069c1c91c0502fe9db8028805f00bc002814901a500be01480bf01b21d5405f8109000a034c0fc802f239a1f243d980ed19f643c4099853501ae023c0738eeb00b23ccc1f191f10191035e01791cd0f921ecc07690f10a6a00a43018d87049a18f42388cfb0aee036405f811701ad03b606c80bf01a637fc01480ed0376023a076cdff02b64d2a06cc0bf000a034c0fc8109045a45bc97382c725f20f8c53840bf81a609ec15b800503f200bc014842b01b203b405f8193011e039c7d3816500de1d1c39e873f0c0e37cc3e58dfd203a111c126813309a60a947978ba3077d064e06c8029274e) (ReplayFast.packedGroup 6 0x332213cc005000635d42cb84412216019428b8b6d163d006611d81c70032470a12cc141080504a67dd8004809b18ec5534029876e137c0b940058052001402680f101763dfc2cb8003087a04dc20a802111ae3442050c8d7212233d2026c425000a165c001804d1ede324421e896107ae325c1de84d70cea254c43684be809b109401482b7000a168c0018b811b760134031923302523a246a9896107da47c426c8d9b01420f642788a32817710947e44049826a2272002c0290006109415b80051b7633946ff827c800b00a415b84250b46001400180bb1b3a09647bf804904f209f613e8ef684f3000c6648279178d09f6220859722163d12024c04904b109e611287e8817700a415b800304b208d405d8cd484c7135c92f4259805203c60018d928093000c6ff8cd48053000c6d38259009203c400192331b3a060409b81db005225846d6425981e2012412c80d684b742548f042598b2e000c6ba8fbd1f4a1cf2024ce3901e2000c06b81f51b3a087c08e806f0e8a1cf43f18df30f6637f480e912121e2093409984710a6a25840248dad0d9a1ab412d41f580064e8c12c40f184f6168c001800500d207d467280f11aee3ef43a0874305ee1f741318c1702ca3b7a131c425059612442cb827907da171c2e1846704821a9435f84ab09ae37320fac00304c6335205ec4250b2e14bc28f80bd2002170c2338d9d042e1a9408e806f0e861f740fa84b084c7168c00280f104fa000c2d1800501e2074c212844100d209ec2cb82790b8e170c12086bf111600c46a48dad09b2183c13140f18b2e110488584251f3214bc05e83ff0b86499c078427d8006074c7c08c0084f310942cb84410596499c885902284c704648d287450e861e1472a83b705223fa40b9425f82324ef20fac49503e909665b781de83c7083c46a41d3843635d209bc0031ae901362cb800501ae10e421081e3026e2ebc64183d7236e1cc47e38c65017a14bc28f85c30cae013209bc1e3000a035c09b8bb3084210e42cb802b07ae46dc398914d1aee02f4297851f0b86195c34981d2826f035c2cb843908420f5c8db86cd0e62211c09b85c30d262584352825904b62ee47e38c7084b7183c8424259817a3d7428f413781ae10e42cb83d700f614bc107813712c2096c30c825884b710842cb90c510fe12fa12cc5970872442c21083e304b222042cb8e890832107212cc853097d04de09b81db1755078e4dd80d683071a4c38886c4817f019c3d4404d8d261b1438883488053183c1d786ad09ae19d402682af0e1900160028cd903063dbc0c18005046e39bc11b80291376078c66e8cbd1aee2f24013801f2466338408d83ad017e3ad20f1ccd1046e48cc65b84290b2e018c21c81e3083909460f2811b075a3962014c23d0051078e1a484390b2e20b425b861915ca0f6489d81e3126508de0018cd483eb3f246564183800a30ba047c067201a1072002c005011e060c05c8080830709a46ff800315aa324c56c818304d218a42208e81011607d4206859d08ae15348f141f5806e09a42208ef50bce38bc1d181eb1cf5060e5da8c990006324c2208c6d083e078422b84e908823a040458ad919322b5465092d123c619d42a692d31fe61304476861f0d860c1c377408f8882020463d84231cde37ac735808b241a467c0478d9708463014045844125ca35346d083ad1b5e07940c188dd12661e9c76481e3926a158449841839fce0a6c1af81991c82060a047c423241a37ac1218065202a499c5bd88688103000c6d44077884e110403280771326405487f826b10d2090a026c60f0ffd0016040800509f6023c11b80d6800b01342149233000a20b40f141efa75636420f1c3490852165c2208065032603f625f9162800b013491984291f8600142cb84410006078c10781651dee118c6ce83d90142278c2df89f1136203f2050c0a11b39078e919842905963f0c2cb844100ca00c403b899310fa405442b826b03c6442c7fe820d05360c3c42641e3a4660194018885701fb165c220806522163a240c9404d800a035c0f7824118f2035c2108597009a1afc2e186dd22c5013600280d701fa07bc10784210b2e4b4402685c306ca3d7c0f188870375078e10781e303b606ea026c4410b2e442c032804c83df10841658597243e3d8428c9163157a1a720f1cc71275a314207ec4210596391c25c9200800b38e400240a182be35946a940058b2e110403280d70842442c07e8005005214bc28f83550b8611b423786950d8a18dc8dd8833031a141c2a3809d05361b742749048813b06340328e7b259e06bc04e80a1014a30920ebc0b30a7e3092002c4410b2e442c0329267006200140458a2910d103f621082cb0b2e08ec90f800522c614b428d80fd0d3906ee47588e70ac223b20c1c18311dd064e21492311022195c34a86c48307236419b88da82cb059460040bf96061cda047c08f017d02060018081042e33546f58c2e8103020410b8003030637ac6d4418398f6020610b88910101060610c8d748103000c040416b8b2e40020b2d3c31b7607846c04137a786221a07ec2cf05b6084c99740d7800631da05fcdff04d2022c91b40bb867a19b4875408f9efe2244134844115aa2b644a440818b2e1104032821718ee487c885804d957a3a22002c441000a391a017c2df1c5e1be2014c52f243d))) (q (q (ReplayFast.packedGroup 6 0x3b441e144c9a3c23fe429083fe898b08ac1b544af884e1a544418e45246112a611692fa894f4cc41244461808e147c2978f6888930c6c76841798d461072093c031024e05e4028442b8be62d8c129880d0f0e3ab220cc21f0442324a1c8c391072a476a0e2c43f0062019421490171cbe01d41388e871d76071404d43a183b6142c93d4375892a0e821b5c859080a118218fc75326590a660fe80508407087c761418f803618c40c7406d84461114036414384a631f2090c8351b7231ea06ec21f1d7a01ba05bc0031b26000c25780b708563eec00b8da6816f000c6d480031b26000c06e86a901ba1ba410180b707f646f40a140b781ba1ba405b81212352050e304814312c9080e3048966840338ac7ca88971bd2448a0a1c6751b4d048610085292436161c7ca831f122d02de09d80031b26000c05b40f78cea142c53240b781ce0374304844902421aa422486090256420c05b83fb0286112407b4143889218243748c6919220a640ed850b0ade1fd47a540f789ae03dc3548fbd0e8a1d0c40587dd1e96497c2858d28816f1ba450b8a4b22c20dac05780b7207211bc3618693098a106207bcd05094e03da090c6e91b3a1aac12586c7144d03de71385a481bb000c7a78d9318ee048406e8143022603da0a1c203021213b435f83cb0e461c9c36d86e11f76050c1ba44a782263412090cdad094e13b40904375860a0dd2253c0dd11163674215821f19aa01bc222c9c70e79037606e8d92828713b40a180e725a90a6e359849506561e543da87d90889037606e8c768407420c094412187960a6a07bd0831a5d03766d68da901ee222c25382030242044c06e4203879613b40908113210612a4696412189da222c10192b10241080e111806f0796080c6d54121824209cc6d59363135d129e4458d9d023a088c253806e81ef36a407b84af9116335214dc0e722e503de1118f1905361b74276843308d601bc099873d01ee208a255c5f9270912a6129858b0be600ac70087510e961b340b68ea50e45129e2538daa84071d14409880b0e7a017487d86a50e461b3410193251959129e39e8df30e8a202c5b18e0119cd1296099846a893f22a44a5848308fa25942e68944890f0084368446ba07601ba16ec0031b790436146810c85b70b7416d8a4e88d3076c285930288c7120c51f4461823a389c770444f8c424cca226c539140905e625281788897036c38a41a183423aea0e1ce2f03862662224c21d044631a2223c135021911160d890050961110e36488830a620fb20e3c0e7038d10be2978f6a885b00847b2442b800a36aa1fac273121d0d3e243834e8327064c1fa8da6883328bc52486f514990a0e0018d9c85030a141408b5905050a064998281121d105642488708827000c6d6440f84621eba1fac5f50c1e36fa0c9c613032617ec6e143f3855e3904033841c877f110413684a88093043c024413d893204f21ded3c327990eee08c8d5e868737a41a141978402065a1dac43f17b1077e9d181de86730fec19c43af8c320012172c2db05c904e628d8138874f168c3f641bd843e38a201ac03503790e8602f86f285cb0b94456438d80ce207a1c4c41307410a0e1418902870f0b7c01d43838c3e18ac362437f85ae0b9c1094379a24a02ba1afc8fd0dd623fa160c2c106e50d5633a8a38869f28744bd434d82a22cda199c333069a1bfc381896a869b24d437d89368697125c87343438cfe225c0d9433d926624941988966866f265c4d4828b13490cb619683370e061bdc4b6433792ca1bd44b4433392ce259437e8932865b24cc49a86f1127106ee0dd85650ace158c4ac430d962624741988343122904a66ce811d02510be619989ad1d96268a17ac6dd09da1c92176c9b9134e0cb44de42cd90f621dc2418872857f1bb491540939446024c73842af8d460c82154d3c31aa9098e356826285471d0417b8a5885431ab493483b102664e1c1a8429d804a389214dc1131a210a666488675192d0a4624a825e851b1d843af87571be643e2144c5c9051909fe8d388c084fb0eb493541938c2245da0bbce2f0bd1051613386df078205da070c2c70256038452840dda10632b205ec495022643d2002c00501ba3bec05e40dd817a0374002823520f1037605d80dc809310cc015804881bb000c6ce814519f204c400280bd04f60adc2cb84250a4216ec8f0884f08de03720a2c597017a09ec15b8005028a000c66a843d000a02f42cb8f590a4216ec8f0846f12c239441eb41458882442c0a24129822a311a05ec0030b2e001405e8063085248cc0948b65170210f431d841d092e09f2094c0bd025200140018fc304fe10f49198d9d0852018c2cb85210b76079c0c980dd10660b741678b2f152a03bc1ea80db075a228213fc597085248cc0028063087a107424b910b0c76106413ec5130c8d02f605e80d684f3000c68840bd825202f400182791aa645246054279800a165c2dd86a520f2085c00180bd18160074013806d0e821d0c17b87dd0082420c68d82418226174a05ec0bd00d206447de873d0e821d0c17b87dd02c20014001859704823e945e342418a4210941f684670b2e16ec35290790596124425584d704821afc60e40bd84f2000c00280bd0a42165c21285bb07da195c2368d75000a165c2dd80030a2e2dbc5b686370d2610f41eb40bd817a) (ReplayFast.packedGroup 6 0x144604c851118da384464c4511813200f428844d5821e1352301cc4b0c06312212ac0190a2504162748da48133026412a91e702090b8e1188a7a820b026412a9153175a107c06088ab22a607e490a935907f2070c02c8a4314e2147405480ab035608b4339869105c6189419081048d233f647c390108d170064629409984aa194412a80b901322eb233bc41f086e2c944cd44cba6de49e204cc67f017219dc9ac83f9242a070c4558f430c4e13fc04c81f10d02132a344c7dd20951a0609292f32021132e63d8c790492132c50a46778cee19fe21b861e8cef31ec63c86038c063f6a339c01902623b4c63c853913890cae195874b20c5095600c80d71ede4a34213919f0506184421a805f0056020412a82788ccf10844bf466596c6020232fc5f9183d00660ad807b1e9e0062257c063095d049e1b18126894300f425041c59ede07121d0c21d07411966010885a86830d044d0462384f628ea090c27b0241030631180c08c8726ec00246218c861ae2172c2d305c9187632190c68c274a2400244fb89f60012303d21f00090b2e32182ca86930d2400242b59bf20012150c11b0541024e15a8092811f1094047409d8c4e0272301c4951881175e29c8a2d16ce04740ef8d90800f17b4003457d802e300a00cc0e70031052634a86c28183186c310861d0af900ee060803a8033197c0218435029202dc273801d0bae14bc3098e830f3a1d2c068873f003201ac08e82828baf02dc273843501e2094c42584158446020210ac1c7050507ee46b858e838f164c0f98278829309ec15b865f0086071c29481fb0292147c2128214829302042c581490aa600ac0c8843500be4e748418283025208ac14d86070afe180c20a41c78086175c32f8043038e159c1ff86590b7a00740ee8661a106163a32cd18d0f6a05b429c85cf0bda1984141822d1c0d071e015843500be071c2e0856b0b16420c1e085950cb20a0a0e3d18d0f6a05b47d38011038e0a0c04086618b1617b41158eaa8cbf039c06b46598eea0a6a2ebcf991e0e0ffa021c0430bae194621b83f7083e115212bc25718a5175e02182570c6634ec6a5918d0f7a1cec14e8be68a7b005c6bb40f78d5203dc28591bd14cd138e1e89376892714ac23791e0890314e451e8a470906260a239c965237a259a12bc0e7008509562c5829a81cf107c7af40438a2604dc06b8043016e03c47de873d1be63cdc273404381ae04dc13d82b70ca2010c073802109ce0774841827883bb10d402f84950226235c516873d1be61e542eb8e8281cf280c2b580e6808709ec15b865105061964273802100be447439e802b055a1d0c3ee874105ee1ecc6f98225023a10d47419255229e010c774804104aa095c1f7847308ea120429e81dd227e12cc394849309c5196650185668ca338448c687b50e7e447414184e70b26039a325c6b304820102036cd6700da3552323c0b709cd191611580708c87108400246418872001231fc01f004a07647cb463d9cd637ac1fc9359242a069c4ef463581b645fa317c01701e1127624e85768c3f0fe48ae46198a12279a022c01f008914462888c78851f076c2fc821d051e00044e6428f83b6094c2fc821d051d15a679b80db258910662fa85688007000c20c4129800604a20c0c00303010596001816483a7000c0e9461380064d8a308c0032771183600189268c17000c8df460780062c62301c003162917fe0018dce8bf7000c5c545f780062c6a2f8c003172117ae0018aca8bd3000c64a45e78006324a2f2c0031ac5177e0018b968bbb000c5b645db80062ec22e9c00318b117460018c468b9b000c64b45cb80062e622e4c003172917160018b308b83000c6e445bd800630622dac0031b1516c60018dd08b5f000c6b045ad800636fa2d4c0031701169e0018c1a8b37000c6a94595800634a22c9c00316dd163e0018d2a8b1b000c6964587800634122c1c003162d16060018d2e8aff000c5ed45778006346a2b7c0031b7515b60018dcc8ad7000c5c645678006369a2b2c0031b55158e0018c0a8abf000c6c0455d800636322abc0031a7d15460018c688a8b000c5aa453f80062d5a29dc003190114de0018c908a5b000c5664523800633a228dd21507f2152449e451380063522273c00318010a3e4e6828f0012139c3c040458cea07842858045277e15ba288cbad216e318a287c133269113d668f8123195d13ce6c886ad1b35139e3b58468878309ec15b80e6844f089c83e414d888205445fb905281cf0f1c8c9812b01ce05341e08f72879f0f1c39a82f5079e1af44c8441b826a4b6a1e7c0fb078e1cd427689ca8783004420d4145867213b40b4814501c903ee1e986dd09da03ea0bac3a507820f3c0ba410d892a04d4086428781520f9a039c217050e01cc0848edc89c71ac44004139887e14d40b381392129138610d8bf089bb242c48885571219136e13d872d048a4f0c10789e483c709ec39682452786078a250c27b2786083c47544498892100a08ac11509422faa26ac1351f9e400a231ca4908c62612265c4cb20f9045608d811519e911e671b8e86880f48346c841cd893610f423c4007892a01742c584070eb24ab440787b50a721efc7d885db000e11c436681cc885f1cfc3ab9291212102d68f0933b085e02d20bcc6a102f10fce19086a107e5132e1138c628787)) (q (ReplayFast.packedGroup 6 0xb7421380530ac6040c8cc9379050615bc08d86b30bda12742139199024602544ec86970885040e01f82dd09b2162c0298563086a157c081856f093a142c091802b1bba2b3a081c4270b522d941fd885f227a119c26585790aed01b608181ab00d908e621b8e14835700fc0078b65033e2d9c506419f807e014c5fe41978e7e13fa0b1c5ed12bd040e01f8c73007e040c0b184e51a3d058e2c58e751a19040e01f810301e2046426c803f00a6365c0b1921517f9058e28e850916ca19240cf8d908207014c01f806d02060fe41fb8c0f17e60d84606410380da00fc081841f07ce1cb4233825f092a3432081c06d0232136401f800f0b9e107c1f483e70e5a119c8d2825f0e8612443ee8437083a12cc27e93710b42175418e84f2813319246c84073807e3512029c053013201cc0818e4f1c723ee429e407382063cdc3a9805300e600649b98d4d06ea33d2081c019007e01cc6a24053813201cc029803f0032095c62a91e704a6460c62d407381b6026403981631f72040c2b4863f1c7235da081c07302c6036c21a88b909b200fc9198d910236176435040738132107c0b1807323ce040c79b874f1caa15a48ca879e8207036c21a88b909b2479c20f803d007e00648cc8d9102361a84099819709ea107c8cc85ed115244c46868123012a040c157926e832f427c68e407382c6036c04c81970ad23cdc31f874b0e9a1d3c6bb816d05ee39544f380470a1201cc7028d78832f036c01f8435117235c421a801f0bb242220b1c09900a6065c8f381630ad231e20cbc03d007e01ec00c80db0132173c0b182530ad218fc6bb83f71146241489893c504ed058e029803f18e502660298025007e006421a805f0132174c2cd8e4f0aae38e411c93730b5e162c170409980a602640b18f370e9e395406b8f3b047204248cb828282c7036c01f84350a7622e4213919f0aed026606d843500da18fc2a893731172161a036c03f01e1014e02985e100d2010c00e803f0032479c0368d4b0e92175a036c0690086479c00e803f003201b43a48d4480a700fc00c84350bc2166c1298a63109500fe029803f02c6065c04c841f04f60adc54582e3180902661308053007e058c04c81ab0b1617b454588591cea2ffc0f98bd484c300fc0298163032e479c6014197832e014e0d585e1013100fe04c81ab00a6036c00e8025086a4c3c12684d921260d9c3a083a505ee3d3401f4163807a058c029421580de07766f691ce832f014c2738163832e058c0fc85cf23ce48541fc833f0a6201644c881dd1b5d065e0b180990356173c08c84d903f2479c90a935907f21424298805914e219244c881dd1b3e02ac8b44163813206ac26c81631f7602041fd852907d6119c0cb8217045a469414186890e85058e2b38215013206ac08c81f90b9e02041188fe10a5e147c1d58305015a058a10ac0990356162c73a85670bda216410a405384c20264029829f18062fc42278fb91809113e32c85d518110a7e04c81ab083e0fe432884e51a2610dc24d80670c3e3c7420e426180a6139c2b382611f760202130c099035601a42c5860b023239d48d287450e7a1d0c4058df31caa4a7c13c84130b2613642d1820704f60adc1fd813d02ea37f480e824d0266129c14f41f79ee21652029c1f700a602640d5867f0a0a2fc20fbc1370132008413081aa80a702640d581f700a646343da873f089e2fe427fc0212121113e04c836117e1014e2a985cf242a4d641fc844f0a923d0c27f809f00b2014c2bd92930901027e1fc93590aa6027c8d781dd10ba012a0fbc1f7013206ac2da8505804209868c69317212107de04c8361026d07761fc855311be35fc28d41ab813201a4021827b056e006412a841f035608c45948a7a83570264034804304aa479c00c8d4b013201a402181ab0032353400e803d0bda21540ee8d47070e33d20d5c01917ce0264034804304aa107c06091e704f60adc00c85cf03f248549ac83f914e214742a48059015202ac8d781ab045a07dc33c8d4a83ef01a467b82610d21026604c8f6f03ed02660fb8425115602641188ac114f5026604c81f70a0a035c6318fb901b645fc63c45058d1602e412a41f783ee02e40fb8099003210d428285af01b64a3414184d90236135435093b50b1d14160fb8427013210d412a80db251a0a0c26c811b09aa1a8409983470a0a42cc09182788a0b427c2c343478d66046c26c801f1f8a1ccc72989db10ce12ca170c28319ea184414d41f783ee026401e801905c20d1c1c3c1f324820ba617482d701dd0b8606b80990d16136406d82e1068d00ee033803b017d0b8604a8067083e00f421a807b0b9e10dc24d841d02a6476c28283f3017e0b841c34153893604cc0a986a102123fb2288c49b1cae476a1a3c09903ee035c8f384350d16036c26c84d50c0507de04c84350086036c26c84d501ae14440fb8ad915aa312c20f83f700ce02541f483e70a2a0d1c54490951b42046c3508133086e40bc08346a19f9e3c020fbc51101ae10d404c804301b6136426a841f11560fdc4f383e70a121a84351801f1f8a07dc399813302da4ddc79485d5189d1a8e55c8a89187d1a864f385150a120fdc21a804301b6136426a8699003e3f14399816d13b64ddc34ec5d51b491a6620f83e7157230fc633909500ce046c35984370d2a19ce4e482871311) (q (ReplayFast.packedGroup 6 0x4cc499f91da8067003c2d385e901b6136421984d50b1a390c141811b276a1a82005c033001606740d591cb001e374c1fc84d9127613a48d58dd8835700cc2f08c04833b194400541958bc22f7a04fc3f70c76279c9dd8ed48067002c04f91cb09ca00ca08ac10b01b6007472d841a806700cc2f08bd481b31674742847101b1027e019809f0c66002a04fc00b013e003c08a9093180d045626c80690e7a1d043a18def05ee1f7408a869f267a49e40b8c0d10122119c1044115801e47645f0409f801e04543a187dd0e820bdc39e8df3001e136408c809f1416003c5f08d09053a34ca04fc3f70baa3b542339279202634e204cc6011df901ce72e806e806700cc03991cb001500ce039800b001e00cc15b92150a12147404f8b8902ba136408c8098813f479c90a851d083e03041fc81f900b229c404f8287173e1a42019c073056e019c005800f083e48549ac850900662e2426c81190c9236445449371047100ce1fc9215083e025403380690ca2100431382f100664c240f8868123d101ce03985e117f901ce005807302e20adc1c38439083e03048f384d90232178499491a50e861f740b981950ab214243248bfe832b46943a187dd09b2119c236904b15263f520b9c119083e3b5422884672026412c0824171883e0e1c00784d90232178460a822b0c924694284874307da1f742c8413d883e019c0ba8f470c76167484a4073827a01cc00582b70bc247240b985e1083e046426c843900ce01ec3a187dd02e205d620f83ed012a3d1c2ce85330cba02cc9e28195007505c6233846f08da0f8c2568491083a3a1433682d705ce19a454c8211019104f600580730232136420f82b707ee279c76a91050a12119c324813d02e21f847308173a1862fc20b8c3f71daa119c4f39013096604143528a890cd219ac1e48aa2827b046426c80db21261d0c72a87dd02e212b4809813309224cc4082407380e6003c26c81190bc22fec61082290a1611ac32481331e523052039c00f022a1d0c3ee800b07ee136408c8067083e279c76a851508ce01cc18e85a104710456861909317f501ce809904b0d39014e1f887b90fae1232005c08100e6014c00580f1022a139413c411583f2136408c8567027a0a0c1158114827b07cc9738125248e19b433483e30cf104568d2873d0f66046426286490aaa43c207cc4e50b19002e03981190016182c037400b80321d1439e87430ede395430580f9050604540fb800b09ca161a005c11909b2142c4db86a90d5e002c13c4115824a02546f993b3203903e63a187dd02321364324904b01f21424233840d07d903e63a187dd0e7a046426c86492096142423383ed081246da005c1191bde008409a80f9001605cc177819c80e7014c15b807305ba13646b784e50b1e025408c802b08660fec10385f100d216d401090911f961d1439e874302661e8c6f98e55027a4cc46fe8283049a089415085b102ea4b7a039c0531ade014c15b80730b52157c1fd802121863f343a18433005604642bb87dd1f9601b40998d91027a4cc2039c053056e01cc39e87430fba0fec1038df30b0a01b4141813d09ca4074099933104f101ce30591a480db045c26c86492516412a029c5e109cd010e54e8ecd053900660078564802f116c11c400f802e010c00784230a95003e007805300322f9a021c00f04a9005e00780190086005c289800f00a6006419f8be6802f003c00b80530032144c6298be71a9a200c01fc5092429005e00c8073001f003c0368017007e108421b91d100a615f201fc06d1f72005a01ac119075a087c06e91a50e8a1d0c3c28e550511005e007806d002e48cc14183ad04a600fc7dd80350acd00fe919805300320d142bf811509b2020a00bc00f00da00fc03d801904a6014c2e784e71f76005c297851f08da09cc0d581df0cda19a426e856a8357136448484f105060eb408d8903116a0b5438e80a908ee244444d8483120d005e00b85371aee380408c8df5090d01b603681ab0846003c129805304ae466431e82611b4213641d6811b01062f7c21b838c84c318f421591e70846466402980171825095e0d5806d001e108c129805309b2095c1308deb1cd60fe410b812f050e1fec6d0805900460eb40e883351c31098602984d9180a095e2f982571bd639ac90a935907f2085c084850908ce1fec8f780230e96386212bc42b0b1610d412b8c03051e2fc212bc3f713ce44f423384cb17fe2a2c5438a8917a906ae007806d09b206ac12b921526b2142428e846704c20a7c8f380171b5d0a7e21a858b1006132c5608abd02ba3102130c253007e173c03d8273048e048447842578356479c1298053007e173c03d8273121e17cc32f406d80da003c26c842704a64dcc9068283075a10ac7f5858e80db003c01f805300da01ec12985cf035635bc1fa81b58b9e12aa0d5c03f00f6094c2e78102833f043c08c85d0820709cc39689d080db16f42ed8223088a4692007c06d001e040c21485cf1f72067c735921526b20fe42a4846d1c7a028c3fd8059211e4a4c240803f1b29040e007803f00a6158c7dd856f006b00fc317400f820601b4211800f033e37ac90a935907f22dc2007c423007e003c0cf8e6b242a4d641fc8123025e38f405680a31b22016401a81ab036a39141068fb705a20c8c18641ab886e4b72081c06d007e) (ReplayFast.packedGroup 6 0x1a3c79040cf908a1b5a053c0a926b101d601d81251cd601d492081250052002c13d807b048a1cb408188b30232050a03ac125012a00a4005827b00f601d489893c504ee38840a78e3b099e0a0203ac31d00ce00ec014841f242a471c11c403b801e1594014c00b04f601ec01d802900ea067413d83d909d21b740799397072239cc1ea82d305fe0c2c38f80a71106107c31d40a784f63a740eb862304960d3a03ac00b007600a40ae80cf0242108c0e680630c761b1c2118ae501b600f403a88a1014e44c4191830d1b4209546d240cf819e20b20aec0290076002c13d807b032a108c0e6815d033b10e41ec82d51cc61b742748e0e82bb06540ae80290076002c11f8ae50d8e24dc26c892f12660674304824e833b0674613423f8846018c274829282bb00a401d8423001609ec4168ae507b2057401d8029001609ec211882d07b22b9436381cd1bd6108c41683fd00c618ec49983250486080449a8333020a36cc1868561035224c20cac0290076002c13d841f047d048600580290076065409080cf88161b742748f550f9e3aa40678f2a847f20b45728256832b00a401d800b04f6065441683d8832b00a401d800b105a0486572827b0241057626c892e822b04c476988ba8097076c46a40298052274c01d40298076002c03d84d90096107c0ae8119105a08fc1308195026a04542178029184d09861558b7b00f108fe08c84d904f6088c58680730bc213945f1415d8076002c13d804b0556107c416815d176a326465080db03ca183c09e415d8016012c01d841f105a0aac0ae823f04c20edc4448edd0ec21d9c72987e31d5e20c4951426181b613643b28c4e847f2ea45dc81350121057603d82ab158201e209ec8a9278a38fc4754073812a049471088b302660914988807280531d840144091821e3abc3ed802880f3107c7a3859d024a49440ae813c8097472c01dc00b009600ec141807926e62244308821709b202443b08171810204be72986b3111a05ea048c4d9232a111c2bf407980160a3c01dd0ff0096136401d8261001600ec16f803b033e1364025800b055e01e409a849501ae05c403940798afe112c2e8403b8016012c26c807b001e01e401d808080f3002c13d829d024a091439688b280770494928832903220b1c92093c5053e0464296815d031a00ea025c00b009601e426c8090821b04d4061c495088e10cc14640b18c0a0e82048c2830c2210cc086827880f3012c15d84d9025e109c03c8279026a043c24a8a0b0186054c3a5809101a2394c11f80b08577012c15d85e709ca163a15dc00b00960aea16fc4d904f609141d3827911f204d446484bd11ee035c24a84d90d3e11f412f42bb855e035c7b8827882e3263c0b8825e855f088c06b429f916e22f427886e90dba231c14f88bb07660ea415d83770da90a7e374871d1182230c302878a80974dcc005804b051f1364040828300060eb413d86b3051e09ec123428f91e623e441388fe8097002c04a812524a20a3c2f385f10232012c2da821b094a3882147c00b024a4944147827b048a0e9c459829d8232035a147c59300970254033815d058e490428e818d009606ba144c1b10fb6111a139c0eb061e0142133c955062e248a130c5e70b1e04542de425787b20486123812111e50956304893284a7088c225422b8d521804113c67508e500ce05c84e6801700cc00580f083570f44809400b801600cc0d540458c0201120d5c00f1b32108c416920d02be0f642798ed882eb036c3b240998d2a110a005c0330016321420f800f190e0aac641882d083e366c9688098806700cc005800f02ea06ac04041f38d5a16c20d5c0b92396327a0bac0330c6605d400792191e764a349b993690aca0a0c084842700c610f4257843d09b2159c01584330d66017c0d5813704f2142c09a829b13b616243da841d17d215c425c89e0835713c452f8601082505d6019863302e905de206859f0b3a42541f641758016035a0a9cfcf203903de21c86dd09d220b43e7840b081a072c7aa85e3019e42d2019c033001603dc2f385bd01b6109c00785ff09b21d942c78e43039903de05c803300162ed406d800f193e13643b28c4b00ce107c5da8ad915aa01ec31d823903ee167484a8175086607cc0a94033806602e400581ab02ee10e407b82118dba13a49a98571082e1ef418f84cc81ef10e420f8bb90d5203dc8f380c125a22ecc3008675040f29b444a814881ef2ee43548a750872107c4558bab03e207dc5d992d10c0219d407b930714d907de20f83f713ce4eec1f341f18b3e255a0cec6b30d5204120bbc0db09b2002c0d588ab02ee06741c387651881067606d84d903e210cc26a8c4100f604f40ce801f157107c606d84d90872107c1fb89e707ce196c236843309aa1a8c00f8f0f033a1cc45548e85236d05de06d84d9001606ac45581f10866135462081538872107c0338239012a054c31d859d2586476c84a8e3106420fb416f826702ed07c606d84d91156479c1fb85d513ce1b1c28a82490866135434c801f044e06749b58a18835702e406ac00f18f900ce005803309ce036c15b800b09b206ac1ff80d500c6109c31d913d251a0a0c0e6861111061acc33940d58a5a24ec2789353081a167c06a41ab8016035c84d928d05060d1c09b419d893610cc06d843d1db6422439881330f66))))) (q (q (q (ReplayFast.packedGroup 6 0x1b24322859f09321cf441288231be6260207ac3cf001503ce005864701ae139c2b3800b01aa038c07982830826180426b84c481e7002c079856b078103ce00583c10256186c31286690bee172c36181130d5219d44ee40e3a106002a06ac27b056e03ec1e781450491033e323800a8187002c19c84e6811f165402181c70b0d01ee35484d7205500ae09590da801b04ac254400b819e003403d802b1f72002c6a5407b801a00ac07c80250b2e10e403d91ed1c4901ee006807b0016123c69d407b80f603e40068597005610e4885841f00160d241eb91b70e7a1cc47e3808f1d4221c415b8d3d042e29ea047cc510a5e077c24981830b8501ee07c800d0b2e00ac21c800b00f647b47e3407b84f60adc7bf85972216314400e91b70e7a0284438808f042e181a006c00b1a9a002c01580e300f62f9c01280c3001a34ec6a5914d043a279c399850902da3d2c2ea8d50801b002c015800d01723512061c00b005603cc03dc00b1a9a03e4012800b001a00ac21c80d50172351469d850b1c4a0874399873102da484403cc589236d01265318f80801f007477f81e50545003603d800b00f22e4c071800f00be2f9c0128049003a21c439e87411be61ecc17b84331bfa40741f78edf055a453c86b8715071606e417d84750f321e4c3f9875b0a8204fc27c84f7001a03d43ca407b801601e45c980e300f631746a087e917dd01ee005807901f2314c0218d3a80f300ac00591e71a9601e4071800b018635340058c5323ca351203cc00b04f60adc01591e701c6107c21c807b018203e406a8b3d18ba00740f880d90e7a01ac05080791ab90356005802b0872107c06091e703e204349688d510d8619d435480d4821b10e410840f98016038c5f340d98f6646dc890841701b103ce8f38d4a81c7472c01540d58c0229b2067c00b001e353a061c00b17cd024633a860f12c901260058c528057144c005c00f001600ac02480c3019e48cc0488fb91ede035426c8175001e301a06acbe11a66349c1288d208123030c024802b001e163404885a6819f00ac02480c3019e139400785e117c1033e0078c4d01222eda061c00b084a152c00580cf1ede48cc024802b001e163430882830b5a04d426c80c2819f002c01580490cfe003c07c85e88123036c26c87648093002c1a4800b0b2e001421c910b084201ec27484930092018c91980b90c7612fc3628613039618744088371235901260058005012210e42cb802b009212dc1eb4049800a13a47dc83af087210842cb8a2b01aa181c2e18053019e3b4c02440d58a3228ac00a80051f72124c2cb843922160ad41f191630dc612ec1588464819f08d41b280751125014e02981308123190c0054075800a10e421085970972130420e838f0c25014e00284210b2e181c1b785c280930e0c4f684c1097612fc449878f059900fe002803b884220b2015c02b024639ac01d8018805700ec033800b001e01ec212803f093602542498049086e08e47dc81670b3201d416d805301b62a7c2329095086600ac238851f07e22fec0cb87b480a7002c01d803f0092019c2128239086e166424d80951f7201d408c84d900f6019c16d8599093610940b38493012a003c2f08a9f1842119484a84330056054c23891e10266014c2db933123b619c433a8e3103821c846144075884a059c249800f15c22b745db8c9b08ca4254238851f0866435c6378f770f79012600785e90bc2169a01fc00b007619fc00c403b8176002a014c0e32329002e0058029007601d401f80cf0092003c735810909b202440868d348123136414480d48093003c6938da1026a024426c842300c6003c219802b00920cac18b81050b12255421b88cf09861072071c12f0ec1033e01f803b0107048c735403f8106002c0148075007e080c007844b180d00fe03a803b0052002c00780e301e6080c067803f1a6a136409a842f0ec2111a01fc00b001e00a401d807501c603cc10180cf1da6136401f8648819f349c24a80cf04bd03ce0078c9f189a323c26c828881c701d401d80290016003c21b849b012a038c10183bb01e6368426c91a50e8a1d0c3d18e55054239fc6ec813309d21442079c00f01c6080c03787430fba03ca081c6b306a103ce21b84d907f205ca071cc9f191e136435982210236038c06784b281c7046c1d687df0fc21e8c3b483510a1e45c203ac03b13a601d206ac00f1a2d033e23393588107003c0148c7c80eb020c01480750076002c06780d509ca13640078d3517c22c3406d8d3909d2229206ac4d9001e327c6268bb7026a036c04880d51149033e26c800f001600a403a803b019e038c2728d35161a34e421b84e908a5038e0078c9f189a04d4467809101ab13a465140cf805201d400780a7001604cc06a84e51a6a088c23540a7821e0464626408380ea00ec014800b00f6029c89891c109b2003c06780831a6a31341298be0819f048408140a78076038c05380f2810704d408480d104f6233c0a184e9074a0d5c1b1819902fa020c46588c911a20dec1cb868d0676033c4694143919e233427483b719461a7c69c40f380ea00ec014800b001e03cc09084d90205048609a810f115d040e69a8c4d02322c3445e84e91a7103ce03a8329007600a4005800f00f605641bd83a3072a0e6c26c80f3076e099c2748ca309ca34e2079c9211272) (ReplayFast.packedGroup 6 0x23e2d1827b02b61b1c1ec815f1d8a023a072c62d0932038c8fa84c681c712649e040e18c62168459240dd892a402475740d980de37b487d40d5843e03c2069c285054a3642067c021012b08a428581dd00e1021e5b183d1106d01b682583d116c5011e0018236803305040438cfd023e0f1c224817e8007000c00c8f4f0a4e159200cc003003202540369149008d025629385e880db37fc29385a6808f149c2f2402989b23a4200cc019005233f46ff8129087e48fc0a5907702aa0b94132802301ae0a0c023801d09cd011e2b2827b056e011c2c785f710aa0bac76885ef079a061c2768580808f0174040858b08620a6a00cc019005304ac13d82b7087e48fc0a5815505ca4b04132859305d5006667e80d71bfe139c1419077002248fc132843f05ca05540a5827b056e01942b2859304f2072476883cd030e13b420982630fb21f843d98e6101c6035c13c8111026d000e07880950aca0064001851322da43fc0cf8081055e035c037873d00ba4c9413c401981e2000c91980d70052000c289856503ea3eec01884d903a600648d2873d0f66159c2c991e100ca215c21f899b20463e4c2388fb08053000c91980d70006144c26c84c903ea00660e991a50e861f7408c849300ca119c236913f24f21244306843f22da3e742fb8fac800703c4023806d0506144c26c83ad000600a4179842701823cec30a8891024e033c00c8a30819f18542139267006201942789299087e405c0aa916501320a6426089910e4100a6141806d008e144c26c80030236033c014842709b202045b182210b162a1440483ff0fba164483a40cf850613640678761232a139a067c181023605c2014c5a70bfe08840144019836a372c2ff40038236179c2f4800316c620243d087dd003206c418a93810ba1011e078806d008e071406b40478a2601b406784e701b60a0c8ca876305ee3b3c3b08e5309b2011c7e0823d08c1011e249811b0ace14848f0804708da07642a2853f1f5a0362067c283023613642f585db0a5a465406d84930ec21d8c72982f71d9e14dc29080d9214a4782036c283023a033c141806d0b5a166c16e922109b201bc26286490e7a1d043a185ed0a121ecc17b87dd0ade412c23383eb07f6158c00e8ee880db080c141806f0e8a1d0c4058e550fba034c26c919522e204cc06a80dd0bfe4a7403683fb1b95037601883ad09b22a44126803501ba0fec0da40d58b7a2d8c2d340d38bca2d8c2d740cf81e2033c141811d043e01bc2898fbb0e86395426c827d02660eb4548824d01ba15942fc8566819f0a0c08e84e7003a01ac3a082f7019e3b6c2cd40cf803a01ac3a18e55232a144a04ac0d5012a267406b4095819e035405b84e70aca039407080f3103605049208f85012a100c18d80e90822164c03280d281e7007402e8279092a235c39e92af0101039605b84e701e201a439680e4819f0354067838101ad033e06a81f5019d0396438874105ee058409b40d581aa03cc2b280f1050602dc07285bd0b1617cc42c40e58506080c07240f580c20a6a079cf4f01ad039608e801d00e21d14405866481ab03540728e3901ad03962b280b709ce03c4141821f10e21cf43d980e38a3e109403285930bba04e48c240d5819e035206cc52123c2283c2dd40d59f86035a067c0b7026e03c47c684e6818717cc5b183ad24e902d61fd921a816323041b78966811f3acc6d2407d98462c34606407b875a1acc05840258fc21da49344019875a040a005c0250016006200ac62b0d2627b2006c0150169002e006800b069213ac0024079875e1aec00284390b2e1c3c3418613039609ba02fd1f11bd248c2021d2a50aea1072006c00d1e9e002a006c00d004b039c005400f91ca23b4242847f09162384471922f11310036005800f0bce003405b85bd004a0074841858f092a044c46b873d0e821d0c3d982f70fba10cc1f891fb1eea0102006c00f001a2e3c2f885e7087a002c19c85bd003a07c403c90830e7a07ea006c00f0bce002c2e0800d016e0b742de81e5004a007443087330e7e235c330400d801e17045c785f10bce10f4005805f001a16f406a85b10866420c2c7849507820a0c13187d90fc21ecc3ca8e6121e2162488e85350b6a2c84072400d8016009400e90830b1e044c46b90650ca61d043a185b503a20bdc3ee804101a2090400686a505061cd40f9400f801e010c06b80cf003a038c04782231dfe1d1439e87410e86202c3d982f70fba030c03e8581086647ec03d40c39dfe1cf43d9800b09da15c2047c43d056e16a42bb88d70e7a07c403c407d8b4a104a021c00f0186035c071807d0e7a09ec15b843d03e2010c03c84950bed01f600e8a9d00d6235c094939d0b0d01e606c91b70a4a05da021c43300be01e43ca400f81e6010c06b807d0ace003c1158d9a80fb0074012800b09da3c64047856f0b2a3bfc089873d0e821d0c6f982f70fba192c14183cb025606240c288bb01a204cc03e408f803a0094005800f0aee235c3a0874305ee1f74020864b01a245d4141404381e6035c00e80f501c603ec079803d07fe035c07180f50086023c14186c70d66250a047c025003a002c07c808e81f715b42ca81130d52135c8b340f991ae044c3a087430ca60bdc3ee81d100821694068800d0ab903d6079800b01ea1cd41e982f50c9a3c6400e82830252)) (q (ReplayFast.packedGroup 6 0x4de2848de2802f005c09f412d8172053a055c0ab139e05fa055c0ab025a02e40c2412da2a6053a055c017027e01540bf80c3030e079405540559cde050a00bc0170172044200bc12d02220fe46f18509227a119c7358109014a085c211858b00c601546c886b30b6620243ee84b1096612542698017031901560a3812d02220fe46f18509227a119c7358109014a085c2118e0510121f7402a813702a504b60888e6b025a050c0a3c11107f2378c89e858b028e17cc14b87fb08da0164949857b08c5051e08880b907f2029410b842309b22a1420341378d6612cc05fc4d3225d0006000806907ee04dc9e180be826f0fe41fb812e817f05c400085f30b4609ec05f814502fe044410e83f701aa090c50b40d593a60442061c14523ce044205fc17100aa050c08884232332061c055c2210185015673781108003000478887b502da0154213919916c6061a02ac5f30a72000478887bb0e560e140bf40018a7217cc011802700aa05fc000800903b6142c3b8846880ab044409f8deb242a0fe40d38054814b37ac0884077912a29b402dc6570291015e21082e2809704ac79f8188806b088c0a7402f83564a7a00dc02f00360a0c87f80d6805f139c0888dff005e011c0028031882a03c2017c4d909ce044400d828322da00bc2339141092a09e200dc4e7003604dc0888065006200bc237846d006a3cec44880a30152068201ac0d7022237fc07c804b00ae011c0178467234a1d0c3ee8b8525d60444220803100ca215c01784670be216c426c825f1d0a2094248824d083a0f7c01a405781aa035a00dc4e70222011c0028dff03220bcc023815b00b613c436e8111000a019422080311bfe00bc0c883290236092c03b80570cae220c365859f2702178c0988fff065e029400d4057800a06440888dff0652092c0a3811b0dba00c46f2815b00ca00bc23780bf02620d044d280ab23723eac7d980a5075a26ac75180570ee615bc1f1882a817f00c405f9381045e0c84315901e80ef00c46f284411bfe0ca416a83d51ce61c6c17f830700ae0f7c22f83f305f20ed4098405b808e04440188de502b637fc194807707aa39cc02d407782b60444023800524ce37fc017819106520694363865711061b6436586250ae601dc3088147049604c417689a502de0cba0d2c111000a37fc0178191065206c4179832902b618440c88147049604c40d241b1a4124e020d2c341134a269c0b7c0ab02de25c20a3c329151a086429d400b8016051a0d1c00b15f1067e0058bcc832f002c65f419580162f0a0c9c00b194d063e0058cb2831b002c6544189801633720c3c00b19a506160058cc68307002c5e24181801629e20bfc00b198905f60058af282eb002c57a4173801632e20b8c00b185d05a60058cda82bb002c66041598016148a0a9c00b1975053e0058cd0828b002c66b4143801632da09fc00b178104e60058cec825f002c5e4412b801633ba093c00b197904860058ccc821b002c65a40b78016333a05ac00b19b102760058bce8137002c53b409380162bc2028c00b15ed013e0058aee809b076c2fc829480970434088402f822200c4032804b005e3cec91888910346069c04d8050805f012c05a8567005e1424023804b0a3e049c0889267009e14b404e8093009902760888dff048e024c04e404f805e1424023804b0a3e049c08892671bfe02dc0278283048e36e4049809d0c3618942f885c50b524e5c36486b3075a284a04ec1ed03fa498c175404f8222011c0498593009d024e2208c88809f00bc284804b024e0444933804d83fa0b1c04981ae805f04440238441009602d40939267006201346f286dd005e442c5f489ed039607f404e402f808e04440188de5005e10342cf83ed167e044401880471bca012c9338dff016e013c10480970b26048a027c111009e022c2c98ffc81d714ec15785e6809b04446ff80b709e2011c0259267006201946f28169009a10342cf83ed1fc6025c090404d822237fc05b802f09e2011c0b4804b24ce049c0188de503fa147c032804d01d606342868547035e4b340d640eb82220194933804b008e00bc0268dff016e13c40b48127006237940fe8441016a27b437180eb0256117410080c882570b2489240eb816a147c33e86c30192128c22e850320be091c7c8404d8a6214741f0804c805f0f9c20683eb0222011c02580b5024e00c4075851d0882499c032910b13da00bc0fe89f50ee6025c3718f1a808f002c0234129806237fc1cf8e8700a9012e005811124ce011c220804b07ce103488582fc81d7433c327899100ad012e00581111bfe0fec0938047000a04ac39682450882499c0188065011628a4094812f00960bac0758135826a25e45108489143504d609a89770906287a09ac47d08f625f2025c1111bfe0b5c2d4856b0a7e0834025412f8cd209cc175412b9bfe0bca094c0cb031e11da093c1550221048e1f092d31e35048600d81a50127062c049411f8326001408f85c10c1215ba08fc60f0c020b7208ec92b126a11ec496411387521e243cd8e690d0e3924494407389b201ca088c00b046d04366ff80f08053424c3a18e55005102be00880ae8207022c21f8269217a429c74088250a020a947f982050a9903ee045843f029613b486883c281f3002c002804681b3088c06c40f388763ac2074c4e32025) (ReplayFast.packedGroup 6 0x108421b805700ca03f41dc82e500f213a4932866702aa0d0c2a782b7081e147c2978f5d247a0bac54b8aa326ca2a7a02bc07117ce026c0c08057003500ee2738fb90076013691484e6807700cc5d6813f0076173c2738421032210ec0268bfd1c2e0b940aa811d0a9e0adc048934f1516302460185390cea0bac2fa8a690b5648d2048c4e7009a2ff421d82e5007603ac048823517fd02462e7854f1812300c2fa8a24809b004c01d80d317ce086c026848680e3489c273403b89ce00ec9138be6807700ec5fe802101d601c40c1809d033e08d430e86a50c2e137c92f80bb17a901c608084e680770084273819104f6086c01d819f184230a41de809100e21d143c2922724da2f9a048c11901f62f9a026c7450f0a024402640eb89ce04fc21080eb065210ec08b83b9023a13a41f99381223a2f543a187dd04c6302208bc0eb0042489c5f38225022e2ff403887450f0a0eb4080804d809a300a080cc0701fb13ec01d40fb887600ec08493350282438c740882f00224a04080406780ce08e2048c3b71811021e0098be71f722ff4019809117662ee43078675076e021c07d80fc810f00cc0b88013010e2f9a07eca35234e275a048c03b00262f9c7dc8bfd023230241db809101e903ee342893281eb09fc49940918bfa183c610403b9f722ff401d83af01223ee4210859701ea03f42e140f59f7200cc00980bb00762ff435280f501f6014c07ec0650b2e108407e834881f704bc04e860f044d03d60098be701d6046401d8bfd1f7203d4097809d0c1e230207ac0f50d4a3ee40098be701d6046401d86410b2e442c16583bf092203ec2df811f07b60b3c811411f80262f9c08c86410b2e442c5fe92f70696083c0a3833681f70ebc303823b041e20546bb84d9085903d67dc801317ce03ac08c803b075e1904210815f07b221d44e089c302ce20a44df8561180502460978091013903c6032843b083903ae0198bac810f00cc084810f0f622ea2019c08700662ff2043c0871c7203ac5f8408789ce39bc6028be70036274c211919f09b22f540788bff092a021c60340f197ce006c4e98423180a2f9c13d80f115ca0f6436392971812182451b40f197ce20b400d40eb89ce018c0c880f881cf108473340df83c2079469e40078862001a009c0e70222281c0098046805737046e18d1d1b22162c21880f480273d3c075841f0816496c83b80370026434401585291cf617740ff402b81d6434420f85dd01d6107c81f888b09ce102c410907702ae1094122803124b600dc01c801105d63b4401582830d8e1ab447f401381d6109481f841f0062222c273840b24b620842069077006e00e40098011077e03ec06f8165041e047a06fc42505d63b44162802b0166091c1f280de81d73d7c06b888b20ee4b4c7af800501d6496c81f843f0062019420e859d0296208427380230bba05dc284852902ae03c44388f890e8a49f42da414b89ce0ffc1f3909501f70adc2f58f810bf503ae24b92d320ee004c81f888b000a139c0a582b705ba16a429d80eb1dee3c6c2af8165041e08a407d811f848a047c0ab414b8296035a075c497082e03aa0a5c88b09ce4b4c83b80130296001424b84172106160c2c785f723ca03ac2ca414b9116139c00e90770046235c3a082f7228a001424b841725a641dc009888b029617c45c780eb0b81052e44584e7003a235c3a187dd0e8a202c24b841725a641dc009814b044605640b1816d02de03ac2d285de82df16942e540eb9df20fb41f4909501d6141a0b6c4ed209d058e44585fb1dee15ac2848f4b01f615b20acd077006e11da075c54307fd00c601880ea81bf037c0d6411f8dd2047c4f241578b9a15747c68d9a81c710ec03284170712038c268415387da1954536414789c22ff209bc4170876050474084251c2e0f8c12c85c70b860e641ad83f2825314e40b1411d82ae4962086c34d05a903e6211920d017240c2079c6e90d52180433a867d040d034e08487b126190216708810c80ff3dbc078406381f203cc91880550876034c194842900c601fc2cb88110d2a198c7ae407f81e648c402a8e6b014602a405684931f863ee444881291c7210ec7b780d3065210a4031845702aa117c21d8167041e13a41ec867d20b20c4c2e1859900fe03246bb80850c523a0401c815709822a5c15f8d9b03b20a12042c38902ae021413882e721a903ce02a88911f723dbc0948e39041e10ec06983290852018c29585b90b7e3e74079845507c63f0c8cf8043026e051c33184b507b219f408e4147856e054c0a38a8f0ced054e15b8b830ced051e6b88d450c6a366209bc06300aa10ec44885b91f3a03cc7dc84b722c5047609b811d05160cf209bc3dd11b60cc447740d3a4660a0c09480d303d104a602a843b10fa397c32183f90251034e02a82831c723ee47b781ef041e1ba421d842900c6059c7af805f07b203cc06984930d8a0afc25d84bf09820e2203cc43f02cd01560a38055026e39bc05d806308523dbc7dc9233092606740288597164a19040b3910b1d1218dc2e1838300f213a4855414780aa05a209bc00502b102ae031806502e101560888deb022201541fc8111086e43a202ac23d02fe04fc0888e111f72051200bc49526f50026088800180aa02ac0c8812d043a000400b801f03b204dc702880705ee1db40cd80091d3d))) (q (q (ReplayFast.packedGroup 6 0x36c20f80cd1946009c0798045018231ba026c0b9004b014406b8f4f008e02040008003087e0b94026827b056e04740aa82eb04d22cac02a828302063afc099841304f2144c0128eae80ab00046ff8275046648da028c27b00fe035a026c0010a4e218c2e4404b800210ec20f8456807f037c154403598aa079462d40338002126c0788151087e414c26880e309d20e7492e4011800200cc13680110936054421f841f01e2038c065810726620fca019c00102a210fc740401596fe314a008c00123e6000400a80bb000605440098eb90a7600442e985e7049a0abc29b801b0c0a07941be8e92802b0004009849b029a02ec001815100d23ae41368031002200540aa93810f6211dc1ff862d11ea0d641904015807a006c28940118002004c0a88eb9093610fc4378a5b002200542789110802b000433d81551fed004600080130006054475c849b029a032c9c18107002a09ac136843f10de296c008857309e21c840638b3707aa0bfc086845f016500561ae8f8280230004009849b029a054421f84bb2221000e0008011000610fc0a88ee68023000421f8151002a126c008811d2706041c20f812507e5008664e8c7122fe328a00ad24d00010036004862d01c100260328001800204447dc8145001200cc08884390002165c885802104f60adc05d8035001a188411a861d0096181a006c00100aa004c01f80bb022210e42cb910b0262005433b83e3001900560008597022210e421091e10b8600547ae404b8002146484a8007004e01540b8801d0222004c33b836d01a21c040504021800201540b88033000e044421c8597221600d41a4804b0042085c0ea861d0c0e00548b183e32016408c25d8f92809700041a4805502e200cc0038493022210e42cb910b0842077c297816b0b86085c00a86c51f0213bc8a481728043000402a81711f021fa40c240098002168c0108008806b00046fc81108067472c088400b84462752000c00b02e20444000863d01f10006088800b02e239bc0a18001001605c409681108003001c06d8001016a154c088800b02e239bc05c860503ca04f2000c0b500020644088800b02e202e406a82430149000600581710156051408880010846479c0ba812102fa027a005c0130016065c01d80218c660442005c111006a0fe490a91cb0ca2070c005815d148a049a005c111006a485401983f923961944284935908ce107c05f803d0232012c78e804d019a019c00580e9019e02da005c00b031e008411480bc809b044409c80e9019a04aa025c111242a0fe432881c326b211bc20f81f900b20a1c4c88679018500d601d8142806701340a7803500f202d428491a50e861f7426c811902221924025803308ce49e402881a303262a240c3404ba34a1d1440580730222107c01d83f926b2119c12f84052422012c585813880f3044490a803a806b00d405a407384463812037c069007a078a027d2531eb63b6a026c0130285002605a80091f72011a01dd149000d0026004817102d2001c023801300764524093403b802610844f492530f6a1cfc8498173010a013c04982e2801305a402a8009016900ce20f83f707cd00b616b82e70416161200cc21705821cb2003c033175a006403c81b700262f9c00d800707ee004c5f3801b08b201e40098be7003200b40ca8b0d013900b60098be70036107c003807900262f9c00d8019005a46943a2880b0076366c61486191c0900ee03c801317ce006494f8b0d182100b6969802d000e01e40098be7003600645868a8f16ca07da016d2d3000e004c5f3801b15462a840fb400780262f9c00d841f086e115c01d801317ce006c003807300fa01e4302811900de1d143c2802d0e861f7458684d906d6023c20f807b0b9e006447d88c101ea02c41ac83690d5e4e0448d92d117aa0af44b2908708f6252c25d81128077004c5f3801b000e01cc03e841f00f210dc00c803b1b361aa4300867525a20134079407d80f2004c5f3801900f901ee003807900262f9c00d8019032a2c3404e8073883e20b2003c00700322ff2003cc0700262f9c03c801b1806001c08c8bd5042a142420f83ed08ce0a42003c00700262f9c08c8019007600cc0394007800e004c5f38079003613a4047400780262f9c03c803b023246943a2873d10161ecc03d80d916c629040c180071f622f54238905280f7004c5f391a50e8a1e8c405811900f2006401d803318423054302807b037a0eb4359835325722fec0e882b90a123b5a03cc03b180901de21d82e504d2115c74091e309822a02038c179064d018603080dc809b01dc0a9401989ce04fc6f084e7027e00640268057887609a474082e5083e115c25c80f123c616742a64019827e2a2c5438033175a046499a801917cd01360198bad009a2fc4010803b180a301c273813f012a3784601404d80662eb40098be70232139c8f3803b180a301c60185ed027e139c21d82e500ca01341168bff0d66107c04c854f0a7229aa026c03b180a301c60185ed09b204fc273843b05ca2a2c543926500ae05543fc804c80af139c09f843b24ca300c5458a870076301460483430d5219d452e8a6d13ae06640aa804d83d60a9a01dc03b17e200cc5d6807117ce01e45ff804d18120ec4043805707b203b4479408780e22f9c00d8231010d01e654581de80af01c45f3801b04f6) (ReplayFast.packedGroup 6 0x4f0c024801e805b0064290800b9a9a00bc00c85090016353c0018001007e0fdc01c803d083e00b40208b23006901060178eff0e820bdc0b0403f807200bc77f874105ee4f0c76f40398002479c01c80190a3a14c40178eff0e820bdc00e8069083e012459c8b35004e0104068801125a6425431b8097041100e600c8509005e002c5318f811ad100d696981f6805f004c0018d44805319d420c4023800600d200fc0031aaa316c76f8a631ef90066000843b083e00641fb8454803300040018023003e433400c80430876107c1f68029242a03240128e3f005d00de62f936518c100be06483ed006e229c24f855524c100a618288850051008e000802f003e006420f83ed006e119c02584d3242a10ec009803309d2008c45f803919ea316c24a8a63227d00e60018001000e036c01c82c70052074423c8e9b201d00e600183d915ca0452011c0030002007c20f804b09d24b4490a8013005e0fb423384d3003210ec03188911e76466401191a7015a00a423c8e8109820afc6b58dd71baa01b4082402f8006007c00c841f07da00dc90a8007004e004c0198d551a3a45240878c8300c64664015401f809613a40018039242a083c00c8043083e366c00f92d10191007e00180390032012c6e1801f1b8200fc44892311e76085c233804d021200bc6aa403f800648540038d7719063c340098d54803f00040019215000e35dc00f8b8316ca134c20f806319060fb4236846f08ce40947d69149042e03c46aa80bd026e347201cc001000600fc90a80072786083c00c8043083e10ec0648039145218a413882d316c20fb201cc0010006006402180c90096107c01c83ed16c218e416882710509010e00092cb0a9e00e4314403fa42a001c6bb8019083e009c01f80431f12000421d8c9b0be617f464c80e71939010e00180072786083c0319231009a010c06d8e3d1131013600180630275010e6b485f31acd00fe90a84a1000d00de000815508bd00a60008003035e3f5c0c581ce804b000401c81bf0c51008e004805a8033279c00080030022012c74b84e9083e4b4c009921523e2006403188911e7638f40458155222e03e423691a7015a00842ce8023059e084c94a40238006079c07f837f006d0086000800900063cec21d841f13a6010c00984e91122469c25f82bf061a041200cc0010012000c02584e900223a5c8f8841f25a6004c90a8007087611b4237808b0052042409880a9015a028c0299117004207441078e3706fe084c167830700e200647428637097e4b3c15f80230049008600180130022014c09884e900420acc16782d9252a0f6c4d940218012000400180130022014c0988155011613a421d80371fce0d8c1ed802103660b5c6cd8e85097e1cb41af403780020c4c01b8e85077e0baa01bc66d0cd6032415f8ba280430024000800300260044029813109d210ec7f3836307b606cc16b8e85097e1cb4037835f004100a6000800309d247c4008801308764e240148037009a00fc7f39224809b000c00381bb1aaa4524641403780020024014815509d247c496980110026001c01b830901de0b5c74284bf065a000c6cd803f916206ec45f40378002000c27491f1002610ec0578379011201d426091170e5a09141af802100de366a014c00300020554045843b1c6e0dfc71f83011d0a02bc07884b90111009618c80219942318464e80031b36181406d88a8802f00fc001c0010006004c00b8025245210ec17284fb1a9e35442498de10cfa153c9b28d4a800700046ff80070042056c012843b003a000c986909300521d0409982f723ee0222012c001002e13ec02340178026000401080031bfe001c00b914919e9005e00b8513000237fc0038021003a014200bc013000200dc001804d19ea3784010802500ba37fc00380171a9500de02680371a9d01360268001004237fc0038de1003a013c028c10b1fdd00de01b8000809f000c02a8d16809b00046f080011bfe001c010801d00063b6c02787330e7e4c6403540258102000401280379bc20152012c013000237fc0038021003a009439e87410f660bdc76d804c804b00040128dff000e008400e8037234201360008dff000e35b49298de11acd00de3de873b1a9a00046ff80070042007476d40258002000c2c78de11a62107c6ff800700420074009807719ea013c69a4021809a000401b8025087600841348e8109f6097402882e515aa3fca01bc001004a0084782803704d2004c12e82cf05a2040c02a8f0304ea02e402b4021804a02e40288c7b00120004012843b000610840099229023a059c373802115c2317c65180a71bc2124c968805902621b1440b4021804200046f0802480430024000802508760474914842102ce1b9c00982e50006153c24992d100424d945688c49113e01640988c8b0d8a1ab438b40598002002421d82e504f60adc0aa811d05d6000c210807102ce08d416183c526a20dcc07885b70b32096a010c00104f637fc01282b72452004c210800715d2318417180db004101460098001004a37840284057a2660004314843b05ca000c16b820504ea0a9409892c9015d01460128051083e0332028c02500aa01442c5804d000610c402b8c5b1892018464e40578002009421d82e500aa153c094805080ab015c0004051800201342d18025087637fc0038c5f1936)) (q (ReplayFast.packedGroup 5 0x36c014917f0082007c274852f00a5000e010800f056e1944005815b0c66006420f801100c6224479d803912de0f8c00189d3001a009423b804f004613a40048fe30cd20ba440c402382b6017c0208037009200b2001c633000e003c32880271e76042404180630042274c0014021801e1944011800f083e008441680410ca2017c005815b11223cec01b80630022274c07c8049009e00b602683548043006400782b7005600bc021865101ee0064015800f001618cc00380db0066194400a80270082011400f8531083e0044079400f8ca2002c3198007006a00849e1803b005a1ba40ad801101b6226401f80ef27360c4446e800f075a041201dc3290ca218cc003803527860084005815b0032004401d93c5007e4e6c0778e2f11ba0c4418188e9076e23b446c878b0ab6128201dc00b0c66001c328803500424f0c86c402d82b6012401688dc806b18cc003803b03ca002c328815b01b6014445493c5006a23aa028c00b0c66001c06d803b1d9e1cdc72a9195003214bc01586510bf218143078da1139e327c07b8ca08077194400c852f1b5e014420f91990ca200640058633000e142401d8d9e80a700240068f1a80a319440158c7880771364110811b0d6646540bd87608057002c319803a8007000c015400980120392018c0030061013e0048098809b000c279404b80060bca024c00302bd000696980008087002474440418006366a01fc0c5000100e60aa8000806f000c8d34035800638fa019c003190900be0018ac6805b000c1ec40258006090a011c0031b290086001820e803f000c63240178006321a00ac0031905004621d80008017004c0008de10002107c21d8457001200045298019002e14bc29883e30c66107c21d84e902aa0524968800b0cde032c25d84bd08ee2954740800d000205547fb82c501664e6c017400b8006294c00c80170a5e14c41f18633000e002c00a801f0022315462d802318ba18140124011800600240008a53003200b400b8011083e13a4968843b0a6214bc0a483e311223cec0d491a70042105c7c98033057e1304046403380022d245a38122805b0004004800314a6005c20f84e925a210ec00c85310a5e052428e8633000e002c1c98033005a224479d81a9234e00842d0869b005f0afc6a8402d806e316a012c9fb13fa11f423d89751322282200ac003042e224400a8c5c802f0094001802d0c66001c529800b18b631541078017003200bc1c98c5f0bf21132017c009155a2ac4744402d800618cc003800b18b6315462e860509b5009603180f88017004c005401f80060094764857b1c7e04d2005c02d005e01a400c800b0a5e) (q (ReplayFast.packedGroup 2 0x109c003801b007a0ffc1f3846d1dee002428e800080130014031804a800f0014031804b000a011c21390750a2e11b4000c005084e030400085dd0b2618da002c0d7008e004c289801b003a01a47e880050061000e31980070056003c0018651002a008400b92530f761cac01782b700160064284841f0022) (ReplayFast.packedGroup 0 0x6011c0098513000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31471 : (runProg 6 (evenMask 217) (s31471,get4 s31471 0) p31471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h46 h72 h74 h85 h98 h99 h108 h110 h111 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31471 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3809,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1031,(R Z5404 u120 120),Z1031,Z1031⟩,⟨(R u37 Z1879 37),(R (R Z6810 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2870⟩,⟨⟨(R Z323 u8 8),Z4278,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1206,Z5974,Z1206,Z1206⟩,⟨(R u44 Z2230 44),Z6974,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3101 u108 108)⟩,⟨⟨Z665,(R (R Z4812 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1422 91),Z6156,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2525 121),Z7308,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3280⟩,⟨⟨(R Z825 u72 72),(R Z5014 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1559 27),Z6464,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2696 u120 120),Z7504,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3839,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,Z5485,Z1110,Z1110⟩,⟨(R u101 Z1934 101),Z6879,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u74 Z491 74),(R (R Z4740 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6026,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u46 Z2339 46),Z7035,(R u46 Z2339 46),(R u46 Z2339 46)⟩,(R u121 Z3149 121)⟩,⟨⟨Z700,(R (R Z4838 u8 8) u72 72),Z700,Z700⟩,⟨(R Z1495 u85 85),Z6286,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u98 Z2579 98),Z7341,(R u98 Z2579 98),(R u98 Z2579 98)⟩,(R Z3312 u120 120)⟩,⟨⟨Z910,Z5089,Z910,Z910⟩,⟨(R u91 Z1597 91),Z6698,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2748 u85 85),(R (R Z7585 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3883,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1142 u85 85),(R Z5765 u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z6919 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1344,(R (R Z6052 u21 21) u85 85),Z1344,Z1344⟩,⟨(R u111 Z2418 111),Z7080,(R u111 Z2418 111),(R u111 Z2418 111)⟩,Z3202⟩,⟨⟨Z752,(R (R (R Z4865 u8 8) u36 36) u72 72),Z752,Z752⟩,⟨Z1512,Z6342,Z1512,Z1512⟩,⟨Z2616,Z7408,Z2616,Z2616⟩,Z3375⟩,⟨⟨(R u91 Z970 91),(R Z5144 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1641,(R (R Z6735 u21 21) u85 85),Z1641,Z1641⟩,⟨Z2799,Z7682,Z2799,Z2799⟩,Z3663⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4018 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1180,(R Z5853 u120 120),Z1180,Z1180⟩,⟨(R u121 Z2096 121),Z6945,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z592 74),(R (R Z4790 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1388 91),Z6096,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2452 44),Z7124,(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R u111 Z3247 111)⟩,⟨⟨Z781,(R (R Z4895 u8 8) u72 72),Z781,Z781⟩,⟨Z1538,Z6394,Z1538,Z1538⟩,⟨Z2658,Z7465,Z2658,Z2658⟩,Z3470⟩,⟨⟨Z1005,Z5301,Z1005,Z1005⟩,⟨(R u98 Z1750 98),Z6777,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2847,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3814,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1035,(R Z5412 u120 120),Z1035,Z1035⟩,⟨(R u101 Z1889 101),(R (R Z6817 u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2874⟩,⟨⟨(R Z348 u72 72),Z4526,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1214,(R (R Z5979 u21 21) u85 85),Z1214,Z1214⟩,⟨(R u44 Z2239 44),Z6981,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z3110 57)⟩,⟨⟨Z671,(R (R Z4819 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1426 91),Z6237,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2541,Z7318,Z2541,Z2541⟩,Z3288⟩,⟨⟨(R Z829 u72 72),(R Z5019 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1566 27),Z6488,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2700,Z7520,Z2700,Z2700⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3859,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,Z5587,Z1114,Z1114⟩,⟨(R u101 Z1941 101),Z6883,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u74 Z498 74),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6040,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 Z2348 46),Z7056,(R u46 Z2348 46),(R u46 Z2348 46)⟩,(R u46 Z3172 46)⟩,⟨⟨(R u74 Z708 74),(R (R Z4848 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1500,(R (R Z6300 u21 21) u85 85),Z1500,Z1500⟩,⟨(R u98 Z2583 98),Z7373,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3317⟩,⟨⟨Z927,(R Z5098 u120 120),Z927,Z927⟩,⟨Z1614,Z6715,Z1614,Z1614⟩,⟨Z2762,(R (R Z7609 u21 21) u85 85),Z2762,Z2762⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3890,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1146 u85 85),(R (R Z5783 u36 36) u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6928,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z550 91),(R (R Z4769 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u74 Z1353 74),Z6060,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u111 Z2430 111),Z7087,(R u111 Z2430 111),(R u111 Z2430 111)⟩,(R Z3209 u110 110)⟩,⟨⟨Z758,(R (R Z4878 u8 8) u72 72),Z758,Z758⟩,⟨Z1517,Z6348,Z1517,Z1517⟩,⟨(R Z2641 u99 99),(R (R Z7415 u21 21) u85 85),(R Z2641 u99 99),(R Z2641 u99 99)⟩,Z3382⟩,⟨⟨(R u91 Z979 91),(R Z5155 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1647,Z6744,Z1647,Z1647⟩,⟨(R Z2803 u120 120),Z7812,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3689⟩⟩,⟨⟨⟨Z247,(R (R (R Z4033 u8 8) u72 72) u120 120),Z247,Z247⟩,⟨Z1184,(R Z5863 u120 120),Z1184,Z1184⟩,⟨(R u46 (R u44 Z2118 44) 46),Z6951,(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 Z603 74),(R (R Z4794 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1392 91),Z6100,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u111 Z2469 111),Z7150,(R u111 Z2469 111),(R u111 Z2469 111)⟩,Z3264⟩,⟨⟨Z789,(R (R (R Z4900 u8 8) u72 72) u120 120),Z789,Z789⟩,⟨Z1543,(R (R Z6406 u21 21) u85 85),Z1543,Z1543⟩,⟨(R Z2668 u36 36),Z7484,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3475⟩,⟨⟨Z1014,Z5352,Z1014,Z1014⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6781,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,(R Z2857 u120 120),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,Z5443,Z1039,Z1039⟩,⟨(R u101 Z1895 101),Z6827,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2878⟩,⟨⟨Z406,Z4662,Z406,Z406⟩,⟨(R Z1225 u8 8),Z5986,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2276,Z7012,Z2276,Z2276⟩,(R u57 Z3123 57)⟩,⟨⟨Z679,(R (R Z4823 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1430 91),Z6248,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2566 u34 34),(R (R Z7324 u21 21) u85 85),(R Z2566 u34 34),(R Z2566 u34 34)⟩,Z3293⟩,⟨⟨Z883,Z5029,Z883,Z883⟩,⟨(R u91 Z1580 91),Z6620,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2712 37),(R (R Z7567 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,(R Z5734 u120 120),Z1134,Z1134⟩,⟨(R u37 (R u35 Z1970 35) 37),Z6889,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z4752 u8 8) u72 72),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6044,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z7065,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,(R u46 Z3177 46)⟩,⟨⟨(R Z721 u110 110),(R (R Z4853 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1504,Z6320,Z1504,Z1504⟩,⟨(R u98 Z2587 98),Z7392,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3351⟩,⟨⟨(R Z934 u66 66),Z5115,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1622,Z6723,Z1622,Z1622⟩,⟨(R Z2777 u38 38),(R (R Z7628 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R (R Z3982 u8 8) u72 72),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1156,Z5793,Z1156,Z1156⟩,⟨(R Z2058 u120 120),Z6932,(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u121 Z2975 121)⟩,⟨⟨Z565,(R (R Z4782 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1379 91),Z6088,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2434 111),(R (R Z7095 u21 21) u85 85),(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3233⟩,⟨⟨(R u111 Z765 111),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1524,Z6355,Z1524,Z1524⟩,⟨(R Z2646 u99 99),(R (R Z7422 u21 21) u85 85),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3388⟩,⟨⟨Z989,Z5180,Z989,Z989⟩,⟨Z1651,Z6764,Z1651,Z1651⟩,⟨Z2811,Z7816,Z2811,Z2811⟩,Z3694⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z4046 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1196 u85 85),(R Z5871 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2170,Z6958,Z2170,Z2170⟩,Z3052⟩,⟨⟨Z618,(R (R Z4799 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1396 27),Z6112,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2487 u108 108) u110 110),Z7170,(R (R Z2487 u108 108) u110 110),(R (R Z2487 u108 108) u110 110)⟩,Z3269⟩,⟨⟨(R Z799 u8 8),Z4906,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1547,(R (R Z6434 u21 21) u85 85),Z1547,Z1547⟩,⟨Z2675,(R (R Z7489 u21 21) u85 85),Z2675,Z2675⟩,Z3496⟩,⟨⟨Z1021,Z5371,Z1021,Z1021⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R Z6793 u21 21) u85 85),(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,Z2862,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,(R Z5471 u36 36),Z1106,Z1106⟩,⟨(R u101 Z1902 101),Z6860,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4735 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1229,Z6016,Z1229,Z1229⟩,⟨(R u111 (R u101 Z2316 101) 111),Z7031,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u46 Z686 46),(R (R Z4831 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1470,Z6263,Z1470,Z1470⟩,⟨(R u98 Z2573 98),(R (R Z7331 u21 21) u85 85),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3303⟩,⟨⟨Z905,(R Z5078 u36 36),Z905,Z905⟩,⟨(R u91 Z1590 91),Z6628,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2732 101),(R (R Z7576 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,Z5750,Z1138,Z1138⟩,⟨(R u101 Z1987 101),Z6899,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z512,(R (R Z4756 u8 8) u72 72),Z512,Z512⟩,⟨Z1307,Z6048,Z1307,Z1307⟩,⟨(R u111 Z2412 111),Z7070,(R u111 Z2412 111),(R u111 Z2412 111)⟩,Z3193⟩,⟨⟨Z729,(R (R Z4858 u8 8) u72 72),Z729,Z729⟩,⟨Z1508,Z6336,Z1508,Z1508⟩,⟨(R u35 Z2600 35),Z7397,(R u35 Z2600 35),(R u35 Z2600 35)⟩,Z3357⟩,⟨⟨(R u27 Z945 27),Z5131,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1628,Z6730,Z1628,Z1628⟩,⟨Z2786,Z7640,Z2786,Z2786⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z4002 u8 8) u72 72),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R Z1169 u21 21),Z5820,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2062 u72 72) u120 120),Z6938,(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,(R u121 Z2979 121)⟩,⟨⟨Z582,(R (R Z4786 u8 8) u72 72),Z582,Z582⟩,⟨(R u91 Z1383 91),Z6092,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R u44 Z2448 44) 46),(R (R Z7104 u21 21) u85 85),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3239⟩,⟨⟨Z771,(R (R Z4891 u8 8) u72 72),Z771,Z771⟩,⟨Z1534,Z6386,Z1534,Z1534⟩,⟨Z2651,Z7432,Z2651,Z2651⟩,Z3446⟩,⟨⟨Z1001,(R Z5188 u120 120),Z1001,Z1001⟩,⟨Z1656,Z6768,Z1656,Z1656⟩,⟨Z2824,Z7852,Z2824,Z2824⟩,Z3742⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4174 u120 120),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1200 u85 85),Z5960,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u44 Z2224 44),(R (R Z6967 u21 21) u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3074⟩,⟨⟨Z642,(R (R Z4806 u8 8) u72 72),Z642,Z642⟩,⟨(R u27 Z1401 27),(R (R Z6120 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u57 Z2503 57),Z7299,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3274⟩,⟨⟨Z815,Z4958,Z815,Z815⟩,⟨Z1552,(R (R Z6439 u21 21) u85 85),Z1552,Z1552⟩,⟨Z2687,(R (R Z7498 u21 21) u85 85),Z2687,Z2687⟩,Z3539⟩,⟨⟨Z1027,(R Z5379 u36 36),Z1027,Z1027⟩,⟨(R u98 Z1857 98),Z6803,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2866,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,Z5405,Z1032,Z1032⟩,⟨(R u37 Z1880 37),(R (R Z6814 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2871⟩,⟨⟨(R Z324 u8 8),Z4286,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1208,Z5976,Z1208,Z1208⟩,⟨(R u44 Z2233 44),Z6978,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3102 u108 108)⟩,⟨⟨Z666,(R (R Z4815 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1423 91),Z6158,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2529 121),Z7309,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3282⟩,⟨⟨Z826,(R Z5016 u36 36),Z826,Z826⟩,⟨(R u27 Z1560 27),Z6480,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2697,Z7509,Z2697,Z2697⟩,Z3548⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨Z1111,Z5491,Z1111,Z1111⟩,⟨(R u101 Z1935 101),Z6880,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 Z492 74),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6028,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u46 Z2341 46),Z7036,(R u46 Z2341 46),(R u46 Z2341 46)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z702 74),(R (R Z4842 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1496,Z6294,Z1496,Z1496⟩,⟨Z2580,Z7349,Z2580,Z2580⟩,(R Z3314 u120 120)⟩,⟨⟨Z916,Z5090,Z916,Z916⟩,⟨(R u91 Z1598 91),Z6700,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2753,(R (R Z7586 u21 21) u85 85),Z2753,Z2753⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3884,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1143 u85 85),(R Z5771 u36 36),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2011,Z6920,Z2011,Z2011⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z544 91),(R (R Z4765 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u74 Z1345 74),Z6053,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u111 Z2424 111),Z7081,(R u111 Z2424 111),(R u111 Z2424 111)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u111 Z754 111),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1513,Z6343,Z1513,Z1513⟩,⟨Z2621,Z7409,Z2621,Z2621⟩,Z3376⟩,⟨⟨(R u91 Z971 91),Z5145,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1642,Z6736,Z1642,Z1642⟩,⟨(R Z2800 u120 120),Z7683,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3665⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4022 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1181,Z5854,Z1181,Z1181⟩,⟨(R u121 Z2106 121),(R (R Z6946 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z593 74),(R (R Z4791 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1389 91),Z6097,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2453 44),Z7126,(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u111 Z3251 111)⟩,⟨⟨Z783,(R (R Z4896 u8 8) u72 72),Z783,Z783⟩,⟨Z1540,Z6398,Z1540,Z1540⟩,⟨Z2660,Z7466,Z2660,Z2660⟩,Z3471⟩,⟨⟨Z1007,Z5316,Z1007,Z1007⟩,⟨(R u98 Z1752 98),Z6778,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2853 u120 120),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3816,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1036,Z5431,Z1036,Z1036⟩,⟨(R u101 Z1891 101),Z6821,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2875⟩,⟨⟨(R Z349 u72 72),Z4542,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1219,(R (R Z5980 u21 21) u85 85),Z1219,Z1219⟩,⟨(R u44 Z2242 44),Z6988,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3111 57)⟩,⟨⟨Z673,(R (R Z4820 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1427 91),Z6238,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2554,Z7319,Z2554,Z2554⟩,Z3289⟩,⟨⟨(R u65 Z859 65),Z5021,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1570 27),Z6614,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2703 37),Z7543,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3564⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3860,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1115,Z5596,Z1115,Z1115⟩,⟨(R u37 (R u35 Z1959 35) 37),Z6886,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z501 74),(R (R Z4748 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6041,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z7057,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3173⟩,⟨⟨(R u74 Z709 74),(R (R Z4850 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1501,Z6304,Z1501,Z1501⟩,⟨(R u98 Z2584 98),Z7374,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3326⟩,⟨⟨(R Z930 u66 66),Z5099,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1618,Z6717,Z1618,Z1618⟩,⟨Z2768,(R (R Z7610 u21 21) u85 85),Z2768,Z2768⟩,Z3616⟩⟩,⟨⟨⟨Z175,Z3891,Z175,Z175⟩,⟨Z1147,(R (R Z5784 u36 36) u120 120),Z1147,Z1147⟩,⟨(R (R Z2035 u8 8) u38 38),Z6929,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u91 Z554 91),(R (R Z4772 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1355,Z6070,Z1355,Z1355⟩,⟨(R u111 Z2431 111),Z7092,(R u111 Z2431 111),(R u111 Z2431 111)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u111 Z759 111),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1518,(R (R Z6350 u21 21) u85 85),Z1518,Z1518⟩,⟨Z2642,(R (R Z7419 u21 21) u85 85),Z2642,Z2642⟩,Z3384⟩,⟨⟨(R u91 Z980 91),Z5159,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1648,Z6745,Z1648,Z1648⟩,⟨Z2804,Z7813,Z2804,Z2804⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z4034 u8 8) u72 72) u120 120),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1193,(R Z5864 u120 120),Z1193,Z1193⟩,⟨(R u46 (R u44 Z2129 44) 46),Z6955,(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 Z605 74),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1393 91),Z6105,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 Z2470 111),Z7167,(R u111 Z2470 111),(R u111 Z2470 111)⟩,Z3265⟩,⟨⟨Z790,(R (R Z4901 u8 8) u72 72),Z790,Z790⟩,⟨Z1544,(R (R Z6408 u21 21) u85 85),Z1544,Z1544⟩,⟨(R Z2670 u36 36),Z7485,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3489⟩,⟨⟨Z1016,Z5364,Z1016,Z1016⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6782,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,Z2858,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1040,Z5462,Z1040,Z1040⟩,⟨(R u101 Z1896 101),Z6835,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2879⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4670,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1226 u8 8),Z5988,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7013,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u46 Z680 46),(R (R Z4824 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1446,Z6250,Z1446,Z1446⟩,⟨Z2568,(R (R Z7328 u21 21) u85 85),Z2568,Z2568⟩,Z3294⟩,⟨⟨Z896,Z5033,Z896,Z896⟩,⟨(R u91 Z1584 91),Z6622,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2714 37),(R (R Z7570 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,Z5735,Z1135,Z1135⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6890,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z4753 u8 8) u72 72),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6045,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7066,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,(R u46 Z3178 46)⟩,⟨⟨Z724,(R (R (R Z4855 u8 8) u72 72) u120 120),Z724,Z724⟩,⟨Z1505,Z6333,Z1505,Z1505⟩,⟨Z2589,Z7393,Z2589,Z2589⟩,Z3352⟩,⟨⟨(R Z935 u66 66),Z5116,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1623,Z6727,Z1623,Z1623⟩,⟨(R Z2778 u38 38),(R (R Z7629 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R (R Z3986 u8 8) u72 72),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1158,Z5796,Z1158,Z1158⟩,⟨(R Z2059 u72 72),(R (R Z6933 u21 21) u85 85),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 Z2976 121)⟩,⟨⟨Z570,(R (R Z4783 u8 8) u72 72),Z570,Z570⟩,⟨(R u91 Z1380 91),Z6089,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2435,(R (R Z7096 u21 21) u85 85),Z2435,Z2435⟩,(R Z3234 u47 47)⟩,⟨⟨(R u111 Z766 111),(R (R Z4886 u8 8) u72 72),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1526,Z6360,Z1526,Z1526⟩,⟨Z2647,Z7426,Z2647,Z2647⟩,Z3390⟩,⟨⟨Z992,Z5181,Z992,Z992⟩,⟨Z1652,Z6765,Z1652,Z1652⟩,⟨Z2813,Z7849,Z2813,Z2813⟩,Z3696⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4050,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R Z1197 u85 85),Z5954,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u44 (R u35 Z2172 35) 44),(R (R Z6959 u21 21) u85 85),(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,(R u44 Z3066 44)⟩,⟨⟨Z621,(R (R Z4802 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1398 27),Z6114,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2490 57),Z7293,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3270⟩,⟨⟨(R Z801 u8 8),Z4945,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1548,(R (R Z6436 u21 21) u85 85),Z1548,Z1548⟩,⟨Z2676,(R (R Z7490 u21 21) u85 85),Z2676,Z2676⟩,Z3508⟩,⟨⟨Z1022,(R Z5375 u36 36),Z1022,Z1022⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z6794,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,Z2863,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3833,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1107,Z5473,Z1107,Z1107⟩,⟨(R u101 Z1903 101),Z6861,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u74 Z486 74),(R (R Z4737 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1238,Z6018,Z1238,Z1238⟩,⟨(R u111 (R u101 Z2317 101) 111),Z7032,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u46 Z687 46),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1476,Z6264,Z1476,Z1476⟩,⟨Z2574,Z7335,Z2574,Z2574⟩,Z3306⟩,⟨⟨Z906,Z5082,Z906,Z906⟩,⟨(R u91 Z1591 91),Z6692,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2734 101),(R (R Z7577 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3589⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3880,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1139,(R Z5761 u36 36),Z1139,Z1139⟩,⟨(R u101 Z1988 101),Z6900,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4757 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1328 u10 10),(R (R Z6049 u21 21) u85 85),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u111 Z2414 111),Z7071,(R u111 Z2414 111),(R u111 Z2414 111)⟩,Z3195⟩,⟨⟨Z732,(R (R (R Z4861 u8 8) u36 36) u72 72),Z732,Z732⟩,⟨Z1509,Z6338,Z1509,Z1509⟩,⟨(R u35 Z2604 35),(R (R Z7398 u21 21) u85 85),(R u35 Z2604 35),(R u35 Z2604 35)⟩,Z3359⟩,⟨⟨(R u27 Z954 27),Z5136,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1629,Z6732,Z1629,Z1629⟩,⟨Z2788,Z7663,Z2788,Z2788⟩,Z3649⟩⟩,⟨⟨⟨Z194,(R (R Z4006 u8 8) u72 72),Z194,Z194⟩,⟨(R Z1170 u21 21),Z5841,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2063 u72 72) u120 120),Z6942,(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u44 Z583 44),(R (R Z4787 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1384 91),Z6093,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2449 46),(R (R Z7105 u21 21) u85 85),(R u46 Z2449 46),(R u46 Z2449 46)⟩,(R u111 Z3240 111)⟩,⟨⟨Z777,(R (R Z4892 u8 8) u72 72),Z777,Z777⟩,⟨Z1535,Z6389,Z1535,Z1535⟩,⟨Z2652,Z7440,Z2652,Z2652⟩,Z3463⟩,⟨⟨Z1002,(R Z5189 u120 120),Z1002,Z1002⟩,⟨Z1657,Z6771,Z1657,Z1657⟩,Z2827,Z3743⟩⟩,⟨⟨⟨Z300,Z4178,Z300,Z300⟩,⟨Z1201,Z5966,Z1201,Z1201⟩,⟨(R u44 Z2226 44),(R (R Z6968 u21 21) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3096⟩,⟨⟨Z643,(R (R (R Z4809 u8 8) u72 72) u120 120),Z643,Z643⟩,⟨(R u27 Z1402 27),Z6124,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u121 Z2516 121),Z7303,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3275⟩,⟨⟨Z819,Z4959,Z819,Z819⟩,⟨Z1553,(R (R Z6440 u21 21) u85 85),Z1553,Z1553⟩,⟨Z2688,(R (R Z7499 u21 21) u85 85),Z2688,Z2688⟩,Z3540⟩,⟨⟨Z1028,(R Z5386 u120 120),Z1028,Z1028⟩,⟨(R u98 Z1860 98),Z6804,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2867,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1033,(R Z5408 u120 120),Z1033,Z1033⟩,⟨(R u37 Z1885 37),(R (R Z6815 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2872⟩,⟨⟨Z343,Z4302,Z343,Z343⟩,⟨Z1210,(R (R Z5977 u21 21) u85 85),Z1210,Z1210⟩,⟨(R u44 Z2235 44),Z6979,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3103 u108 108)⟩,⟨⟨Z669,(R (R (R Z4816 u8 8) u36 36) u72 72),Z669,Z669⟩,⟨(R u91 Z1424 91),Z6159,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2532 121),Z7312,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3283⟩,⟨⟨(R Z827 u72 72),(R (R Z5017 u36 36) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1564 27),Z6482,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2698 u120 120),Z7510,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,(R Z5499 u120 120),Z1112,Z1112⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6881,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u74 Z495 74),(R (R Z4744 u8 8) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6032,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u46 Z2342 46),Z7054,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3158⟩,⟨⟨(R u74 Z703 74),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1498 u85 85),(R (R Z6298 u21 21) u85 85),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u98 Z2581 98),Z7350,(R u98 Z2581 98),(R u98 Z2581 98)⟩,(R Z3315 u120 120)⟩,⟨⟨Z918,Z5091,Z918,Z918⟩,⟨Z1606,Z6704,Z1606,Z1606⟩,⟨Z2755,(R (R Z7587 u21 21) u85 85),Z2755,Z2755⟩,Z3613⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3886,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1144 u85 85),(R (R Z5779 u36 36) u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6921,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z546 91),(R (R Z4766 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u74 Z1347 74),Z6055,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u111 Z2427 111),(R (R Z7082 u21 21) u85 85),(R u111 Z2427 111),(R u111 Z2427 111)⟩,(R Z3207 u110 110)⟩,⟨⟨Z755,(R (R (R Z4872 u8 8) u72 72) u120 120),Z755,Z755⟩,⟨Z1514,Z6344,Z1514,Z1514⟩,⟨Z2627,(R (R Z7411 u21 21) u85 85),Z2627,Z2627⟩,Z3378⟩,⟨⟨(R u91 Z973 91),(R Z5152 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,Z6737,Z1643,Z1643⟩,⟨(R Z2801 u120 120),Z7685,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3666⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4026 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1182,(R Z5857 u120 120),Z1182,Z1182⟩,⟨(R Z2112 u97 97),Z6947,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z596,(R (R Z4792 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1390 91),Z6098,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2454 44),Z7148,(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R u111 Z3257 111)⟩,⟨⟨Z784,(R (R (R Z4898 u8 8) u72 72) u120 120),Z784,Z784⟩,⟨Z1541,(R (R Z6402 u21 21) u85 85),Z1541,Z1541⟩,⟨Z2662,Z7467,Z2662,Z2662⟩,Z3472⟩,⟨⟨Z1008,(R Z5323 u120 120),Z1008,Z1008⟩,⟨(R u98 Z1755 98),Z6779,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R Z2855 u120 120),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3817,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1037,Z5432,Z1037,Z1037⟩,⟨(R u101 Z1892 101),Z6825,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2876⟩,⟨⟨(R Z350 u72 72),Z4550,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1222 u8 8),Z5982,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6989,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z674,(R (R Z4821 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1428 91),(R (R Z6242 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2563,(R (R Z7320 u21 21) u85 85),Z2563,Z2563⟩,Z3290⟩,⟨⟨(R u65 Z866 65),Z5022,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z6616,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2706 37),Z7545,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3566⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3861,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1132,Z5606,Z1132,Z1132⟩,⟨(R u37 Z1961 37),Z6887,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z504 74),(R (R Z4749 u8 8) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6042,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z7060,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,(R u46 Z3174 46)⟩,⟨⟨Z711,(R (R Z4851 u8 8) u72 72),Z711,Z711⟩,⟨Z1502,Z6308,Z1502,Z1502⟩,⟨Z2585,Z7375,Z2585,Z2585⟩,Z3339⟩,⟨⟨(R Z932 u66 66),Z5100,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1620,(R (R Z6718 u21 21) u85 85),Z1620,Z1620⟩,⟨(R Z2774 u38 38),(R (R Z7611 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3617⟩⟩,⟨⟨⟨Z177,(R (R Z3974 u8 8) u72 72),Z177,Z177⟩,⟨Z1148,(R (R Z5785 u36 36) u120 120),Z1148,Z1148⟩,⟨(R (R Z2036 u8 8) u36 36),Z6930,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4773 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1377 27),Z6072,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u111 Z2432 111),Z7093,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3211⟩,⟨⟨(R u111 Z760 111),(R (R Z4881 u8 8) u72 72),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1519,(R (R Z6352 u21 21) u85 85),Z1519,Z1519⟩,⟨(R Z2644 u99 99),(R (R Z7420 u21 21) u85 85),(R Z2644 u99 99),(R Z2644 u99 99)⟩,Z3385⟩,⟨⟨(R u91 Z982 91),Z5172,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1649,Z6746,Z1649,Z1649⟩,⟨(R Z2805 u120 120),Z7814,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4038 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1194,(R Z5869 u120 120),Z1194,Z1194⟩,⟨(R u98 (R u74 Z2152 74) 98),Z6956,(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z608,(R (R Z4796 u8 8) u72 72),Z608,Z608⟩,⟨Z1394,Z6106,Z1394,Z1394⟩,⟨(R u111 Z2471 111),Z7168,(R u111 Z2471 111),(R u111 Z2471 111)⟩,Z3266⟩,⟨⟨Z793,(R (R Z4902 u8 8) u72 72),Z793,Z793⟩,⟨Z1545,(R (R Z6418 u21 21) u85 85),Z1545,Z1545⟩,⟨(R Z2672 u36 36),Z7486,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3491⟩,⟨⟨Z1018,Z5365,Z1018,Z1018⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6789,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,Z2860,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1041,(R Z5468 u36 36),Z1041,Z1041⟩,⟨(R u101 Z1897 101),Z6837,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2884⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4710 u120 120),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1227 u8 8),Z5998,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7014,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u46 Z681 46),(R (R Z4826 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1447,Z6261,Z1447,Z1447⟩,⟨(R u98 Z2570 98),(R (R Z7329 u21 21) u85 85),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3300⟩,⟨⟨Z898,Z5039,Z898,Z898⟩,⟨(R u91 Z1585 91),Z6624,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2722 u21 21),(R (R Z7574 u21 21) u85 85),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,(R Z5747 u120 120),Z1136,Z1136⟩,⟨(R u37 Z1974 37),Z6897,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z4754 u8 8) u72 72),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6046,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u111 Z2409 111),Z7068,(R u111 Z2409 111),(R u111 Z2409 111)⟩,Z3180⟩,⟨⟨Z726,(R (R Z4856 u8 8) u72 72),Z726,Z726⟩,⟨Z1506,Z6334,Z1506,Z1506⟩,⟨Z2594,Z7395,Z2594,Z2594⟩,Z3353⟩,⟨⟨Z936,Z5125,Z936,Z936⟩,⟨Z1624,Z6728,Z1624,Z1624⟩,⟨(R Z2779 u38 38),(R (R Z7630 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R (R Z3990 u8 8) u72 72),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1167,Z5799,Z1167,Z1167⟩,⟨(R (R Z2060 u72 72) u120 120),Z6934,(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u44 Z572 44),(R (R Z4784 u8 8) u72 72),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1381 91),Z6090,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 (R u44 Z2446 44) 46),(R (R Z7099 u21 21) u85 85),(R u46 (R u44 Z2446 44) 46),(R u46 (R u44 Z2446 44) 46)⟩,(R Z3236 u47 47)⟩,⟨⟨(R u111 Z768 111),(R (R Z4888 u8 8) u72 72),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1528,Z6370,Z1528,Z1528⟩,⟨Z2648,Z7430,Z2648,Z2648⟩,Z3441⟩,⟨⟨Z995,Z5184,Z995,Z995⟩,⟨Z1653,(R (R Z6766 u21 21) u85 85),Z1653,Z1653⟩,⟨Z2815,Z7850,Z2815,Z2815⟩,Z3727⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4146,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R Z1198 u85 85),Z5956,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u44 (R u35 Z2179 35) 44),(R (R Z6960 u21 21) u85 85),(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,(R u44 Z3069 44)⟩,⟨⟨Z631,(R (R (R Z4803 u8 8) u36 36) u72 72),Z631,Z631⟩,⟨(R u27 Z1399 27),Z6116,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u57 Z2493 57),(R (R Z7294 u21 21) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3271⟩,⟨⟨(R Z803 u8 8),(R Z4948 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1549,(R (R Z6437 u21 21) u85 85),Z1549,Z1549⟩,⟨Z2677,(R (R Z7493 u21 21) u85 85),Z2677,Z2677⟩,Z3512⟩,⟨⟨Z1025,(R Z5377 u36 36),Z1025,Z1025⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6795,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,Z2864,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z5474,Z1108,Z1108⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6862,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u74 Z488 74),(R (R Z4738 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R Z1248 u72 72),Z6022,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2320 101),Z7033,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u46 Z691 46),(R (R Z4836 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1483,Z6282,Z1483,Z1483⟩,⟨(R u98 Z2577 98),Z7339,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3309⟩,⟨⟨Z908,Z5083,Z908,Z908⟩,⟨(R u91 Z1592 91),Z6694,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2738 101),(R (R Z7580 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1140,(R Z5763 u36 36),Z1140,Z1140⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6917,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u27 Z522 27),(R (R Z4761 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1330 u10 10),(R (R Z6050 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u111 Z2415 111),Z7078,(R u111 Z2415 111),(R u111 Z2415 111)⟩,Z3197⟩,⟨⟨Z735,(R (R (R Z4863 u8 8) u36 36) u72 72),Z735,Z735⟩,⟨Z1510,Z6340,Z1510,Z1510⟩,⟨(R u35 Z2606 35),Z7399,(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3372⟩,⟨⟨(R u91 Z964 91),Z5141,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1631,Z6733,Z1631,Z1631⟩,⟨Z2796,Z7664,Z2796,Z2796⟩,Z3651⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1173,(R Z5847 u120 120),Z1173,Z1173⟩,⟨(R u57 Z2067 57),Z6943,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u44 Z584 44),(R (R Z4788 u8 8) u72 72),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1385 91),Z6094,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 Z2450 46),Z7114,(R u46 Z2450 46),(R u46 Z2450 46)⟩,(R u111 Z3245 111)⟩,⟨⟨Z778,(R (R Z4893 u8 8) u72 72),Z778,Z778⟩,⟨Z1536,Z6390,Z1536,Z1536⟩,⟨Z2654,Z7441,Z2654,Z2654⟩,Z3465⟩,⟨⟨Z1003,Z5190,Z1003,Z1003⟩,⟨Z1658,Z6775,Z1658,Z1658⟩,Z2829,Z3746⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4186,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1202,Z5972,Z1202,Z1202⟩,⟨(R u44 Z2227 44),(R (R Z6969 u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3099 u108 108)⟩,⟨⟨Z647,(R (R Z4810 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1403 27),Z6127,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2519 121),Z7304,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3277⟩,⟨⟨Z822,Z4963,Z822,Z822⟩,⟨(R u27 Z1554 27),(R (R Z6444 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2693,(R (R Z7500 u21 21) u85 85),Z2693,Z2693⟩,Z3542⟩,⟨⟨Z1029,(R Z5393 u120 120),Z1029,Z1029⟩,⟨Z1863,(R (R Z6806 u21 21) u85 85),Z1863,Z1863⟩,Z2868,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1034,Z5409,Z1034,Z1034⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6816 u21 21) u85 85),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,Z2873⟩,⟨⟨(R Z347 u72 72),Z4438,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1212,(R (R Z5978 u21 21) u85 85),Z1212,Z1212⟩,⟨(R u44 Z2236 44),Z6980,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z670,(R (R Z4818 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1425 91),Z6160,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2537 u97 97),Z7317,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3285⟩,⟨⟨(R Z828 u72 72),(R Z5018 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1565 27),Z6484,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2699 u120 120),Z7519,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3551⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3858,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1113,(R Z5504 u120 120),Z1113,Z1113⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6882,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u74 Z497 74),(R (R Z4746 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6038,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u46 Z2345 46),(R (R Z7055 u21 21) u85 85),(R u46 Z2345 46),(R u46 Z2345 46)⟩,(R u46 Z3166 46)⟩,⟨⟨Z705,(R (R Z4847 u8 8) u72 72),Z705,Z705⟩,⟨(R Z1499 u85 85),(R (R Z6299 u21 21) u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2582,Z7351,Z2582,Z2582⟩,(R Z3316 u120 120)⟩,⟨⟨Z922,Z5095,Z922,Z922⟩,⟨Z1609,Z6713,Z1609,Z1609⟩,⟨Z2760,(R (R Z7608 u21 21) u85 85),Z2760,Z2760⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3887,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1145 u85 85),(R Z5780 u36 36),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6924,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z548 91),(R (R Z4767 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u74 Z1350 74),Z6056,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u111 Z2429 111),Z7083,(R u111 Z2429 111),(R u111 Z2429 111)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u111 Z757 111),(R (R Z4874 u8 8) u72 72),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1516,Z6346,Z1516,Z1516⟩,⟨Z2633,(R (R Z7412 u21 21) u85 85),Z2633,Z2633⟩,Z3380⟩,⟨⟨(R u91 Z977 91),(R Z5154 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1646,Z6740,Z1646,Z1646⟩,⟨(R Z2802 u120 120),Z7728,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3670⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4030 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1183,(R Z5858 u120 120),Z1183,Z1183⟩,⟨Z2117,Z6948,Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 Z602 74),(R (R Z4793 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1391 91),Z6099,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2455,Z7149,Z2455,Z2455⟩,Z3259⟩,⟨⟨Z787,(R (R (R Z4899 u8 8) u72 72) u120 120),Z787,Z787⟩,⟨Z1542,(R (R Z6404 u21 21) u85 85),Z1542,Z1542⟩,⟨Z2665,Z7483,Z2665,Z2665⟩,Z3473⟩,⟨⟨Z1011,Z5341,Z1011,Z1011⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z6780 u21 21) u85 85),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,(R Z2856 u120 120),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3820,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,Z5441,Z1038,Z1038⟩,⟨(R u101 Z1893 101),Z6826,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2877⟩,⟨⟨Z352,(R Z4657 u120 120),Z352,Z352⟩,⟨(R Z1224 u8 8),Z5984,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6990,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u46 Z675 46),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1429 91),(R (R Z6244 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2565 u34 34),(R (R Z7321 u21 21) u85 85),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3291⟩,⟨⟨(R Z878 u85 85),Z5026,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1572 27),Z6618,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2708 37),Z7564,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3568⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3862,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1133,(R (R Z5713 u36 36) u120 120),Z1133,Z1133⟩,⟨(R u37 Z1962 37),(R (R Z6888 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z4751 u8 8) u72 72),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6043,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7064,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u74 Z714 74),(R (R Z4852 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1503,Z6318,Z1503,Z1503⟩,⟨(R u98 Z2586 98),Z7376,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3341⟩,⟨⟨(R Z933 u66 66),(R Z5111 u120 120),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1621,Z6719,Z1621,Z1621⟩,⟨(R Z2776 u38 38),(R (R Z7627 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨Z187,(R (R Z3978 u8 8) u72 72),Z187,Z187⟩,⟨Z1154,Z5789,Z1154,Z1154⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6931,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z557 91),(R (R Z4777 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),Z6086,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2433 111),Z7094,(R u111 Z2433 111),(R u111 Z2433 111)⟩,(R Z3232 u47 47)⟩,⟨⟨(R u111 Z763 111),(R (R Z4884 u8 8) u72 72),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1520,Z6353,Z1520,Z1520⟩,⟨(R Z2645 u99 99),(R (R Z7421 u21 21) u85 85),(R Z2645 u99 99),(R Z2645 u99 99)⟩,Z3386⟩,⟨⟨Z985,Z5178,Z985,Z985⟩,⟨Z1650,Z6747,Z1650,Z1650⟩,⟨Z2806,Z7815,Z2806,Z2806⟩,Z3692⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4042 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1195 u85 85),(R Z5870 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u98 (R u74 Z2163 74) 98),Z6957,(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z616 u108 108),(R (R Z4797 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1395 27),Z6110,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2481,Z7169,Z2481,Z2481⟩,Z3268⟩,⟨⟨Z796,(R (R Z4903 u8 8) u72 72),Z796,Z796⟩,⟨Z1546,(R (R Z6420 u21 21) u85 85),Z1546,Z1546⟩,⟨(R Z2673 u36 36),Z7487,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3495⟩,⟨⟨Z1019,Z5370,Z1019,Z1019⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z6790,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,Z2861,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R (R Z5469 u36 36) u120 120),Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z6859,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4726,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1228,Z6014,Z1228,Z1228⟩,⟨(R u111 (R u101 Z2313 101) 111),Z7015,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,(R u121 Z3137 121)⟩,⟨⟨Z685,(R (R Z4827 u8 8) u72 72),Z685,Z685⟩,⟨(R Z1469 u21 21),Z6262,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2571,(R (R Z7330 u21 21) u85 85),Z2571,Z2571⟩,Z3302⟩,⟨⟨Z904,Z5073,Z904,Z904⟩,⟨(R u91 Z1586 91),Z6626,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2729 101),(R (R Z7575 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,(R Z5748 u120 120),Z1137,Z1137⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6898,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z4755 u8 8) u72 72),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6047,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u111 Z2411 111),(R (R Z7069 u21 21) u85 85),(R u111 Z2411 111),(R u111 Z2411 111)⟩,Z3186⟩,⟨⟨Z727,(R (R Z4857 u8 8) u72 72),Z727,Z727⟩,⟨Z1507,Z6335,Z1507,Z1507⟩,⟨(R u35 Z2597 35),Z7396,(R u35 Z2597 35),(R u35 Z2597 35)⟩,Z3355⟩,⟨⟨(R u27 Z941 27),Z5127,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1626,Z6729,Z1626,Z1626⟩,⟨Z2784,(R (R Z7631 u21 21) u85 85),Z2784,Z2784⟩,Z3645⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3998 u8 8) u72 72),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1168,Z5805,Z1168,Z1168⟩,⟨(R (R Z2061 u72 72) u120 120),Z6935,(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u44 Z574 44),(R (R Z4785 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1382 91),Z6091,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u46 (R u44 Z2447 44) 46),(R (R Z7103 u21 21) u85 85),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u111 Z770 111),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1529,Z6372,Z1529,Z1529⟩,⟨Z2649,Z7431,Z2649,Z2649⟩,Z3443⟩,⟨⟨Z999,(R Z5187 u120 120),Z999,Z999⟩,⟨Z1655,Z6767,Z1655,Z1655⟩,⟨Z2819,Z7851,Z2819,Z2819⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4158,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1199,Z5958,Z1199,Z1199⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6963 u21 21) u85 85),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R u44 Z3072 44)⟩,⟨⟨Z640,(R (R Z4805 u8 8) u72 72),Z640,Z640⟩,⟨(R u27 Z1400 27),(R (R Z6118 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u57 Z2499 57),Z7296,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3273⟩,⟨⟨Z809,Z4957,Z809,Z809⟩,⟨Z1551,(R (R Z6438 u21 21) u85 85),Z1551,Z1551⟩,⟨Z2681,(R (R Z7497 u21 21) u85 85),Z2681,Z2681⟩,Z3538⟩,⟨⟨Z1026,(R (R Z5378 u36 36) u120 120),Z1026,Z1026⟩,⟨(R u98 Z1856 98),Z6802,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2865,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3837,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1109,Z5478,Z1109,Z1109⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6878,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u74 Z489 74),(R (R Z4739 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R Z1249 u120 120),Z6024,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2322 101),Z7034,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z698 74),(R (R Z4837 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R Z1494 u85 85),Z6284,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2578,Z7340,Z2578,Z2578⟩,(R Z3311 u120 120)⟩,⟨⟨Z909,Z5085,Z909,Z909⟩,⟨(R u91 Z1596 91),Z6696,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2740 101),(R (R Z7584 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3596⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3882,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1141,(R (R Z5764 u36 36) u120 120),Z1141,Z1141⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6918,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u27 Z531 27),(R (R Z4762 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1331 u10 10),(R (R Z6051 u21 21) u85 85),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u111 Z2416 111),Z7079,(R u111 Z2416 111),(R u111 Z2416 111)⟩,Z3199⟩,⟨⟨(R Z747 u47 47),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1511,Z6341,Z1511,Z1511⟩,⟨(R u35 Z2613 35),Z7403,(R u35 Z2613 35),(R u35 Z2613 35)⟩,Z3373⟩,⟨⟨(R u91 Z967 91),Z5142,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1640,Z6734,Z1640,Z1640⟩,⟨Z2797,Z7665,Z2797,Z2797⟩,Z3661⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4014 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1174 u21 21),(R Z5848 u120 120),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2093 121),Z6944,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1387 91),Z6095,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2451 46),Z7115,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3246⟩,⟨⟨Z780,(R (R (R Z4894 u8 8) u72 72) u120 120),Z780,Z780⟩,⟨Z1537,Z6391,Z1537,Z1537⟩,⟨Z2656,Z7442,Z2656,Z2656⟩,Z3469⟩,⟨⟨Z1004,Z5192,Z1004,Z1004⟩,⟨(R u98 Z1749 98),Z6776,(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2830,Z3747⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z4274 u36 36),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1205,Z5973,Z1205,Z1205⟩,⟨(R u44 Z2229 44),(R (R Z6970 u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3100⟩,⟨⟨Z648,(R (R Z4811 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1421 91),Z6128,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2523 121),(R (R Z7307 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3279⟩,⟨⟨(R Z824 u72 72),(R Z5013 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),(R (R Z6446 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2695 u120 120),Z7501,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3545⟩,⟨⟨Z1030,Z5403,Z1030,Z1030⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z6807 u21 21) u85 85),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,Z2869,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31471 ok31471)
