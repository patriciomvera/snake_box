import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s34413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424567) (lf 127552879132686) (lf 90117)) (node (lf 7046832169) (lf 113255335444485) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 9150620984139798331438) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 9150621006130030886998) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1253509) (lf 3539301) (lf 127553416003606) (lf 1253509)) (node (lf 8781505959783715651750) (lf 1117015861816655968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967695) (lf 102260219002934) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 1022420479438716948) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 5637373959) (lf 14765293604) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 102260621656092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401623) (lf 8265060181606887161914) (lf 5973401623) (lf 5973401623)) (node (lf 8389566549) (lf 1022431475763118118) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537319477261) (lf 1080962875541815348) (lf 33537319477261) (lf 33537319477261)) (node (lf 16980091067) (lf 810743596478529582) (lf 16980091067) (lf 16980091067)) (node (lf 712783) (lf 8412724216084984234060) (lf 712783) (lf 712783)) (node (lf 3416479) (lf 7010429357724455305228) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138823) (lf 3547567) (lf 7231862348601457147924) (lf 1138823)) (node (lf 3959775243) (lf 6040485893) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 837768492777685044) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579047833768) (lf 1135039055815114842) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476770955) (lf 3391859) (lf 114359544709146) (lf 11476770955)) (node (lf 11879702673) (lf 1135033558861054054) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461298487368) (lf 113255335444534) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856913489) (lf 1130512368188047382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83572884127876) (lf 136347495137287) (lf 114361021104176) (lf 83572884127876)) (node (lf 66524279136297) (lf 113255335444508) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108004270019068054) (lf 102260621869114) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147447) (lf 1022431476971077688) (lf 8121147447) (lf 8121147447))) (node (node (lf 1297089471455658008) (lf 123154228576310) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12819308721) (lf 7527109347266800336942) (lf 12819308721) (lf 12819308721)) (node (lf 811075) (lf 8412679181188222074958) (lf 811075) (lf 811075)) (node (lf 3293455) (lf 6936714439023520940044) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1351813) (lf 3490125) (lf 103364025614356) (lf 1351813)) (node (lf 11879620749) (lf 138547525812308) (lf 11879620749) (lf 11879620749)) (node (lf 44535388872717) (lf 963869282075836468) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 9298276032309361573990) (lf 1941707) (lf 1941707))) (node (node (lf 9961593089371192508422) (lf 3441021) (lf 936849882931986464) (lf 9961593089371192508422)) (node (lf 12148170899) (lf 1026916379263352860) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 117653784674358) (lf 132505178579089) (lf 132505178579089)) (node (lf 958563) (lf 1022435873004388378) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 95663551791109) (lf 118759872987196) (lf 2214797335)) (node (lf 34638710399019) (lf 138546787287068) (lf 34638710399019) (lf 34638710399019)) (node (lf 103972048137830297449857048) (lf 1035930175722438714) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905775456473) (lf 972881979761164350) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10773348921001831055364) (lf 102263507550266) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 9298077843139431333934) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229124) (lf 1008923970718318676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375389) (lf 990900779068473356) (lf 3375389) (lf 3375389)))) (node (node (node (lf 204805) (lf 3342681) (lf 828744798566613014) (lf 204805)) (node (lf 34637904994319) (lf 1135024762163740677) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 1080962874132348980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501029) (lf 138003474382860) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288604689) (lf 95666437472284) (lf 13288128544) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 102258474139676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 1117015860944044086) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 2056224) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 98964972421172) (lf 127557845188696) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1080987063388209180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 50033349713947) (lf 9150666026733141884986) (lf 50033349713947) (lf 50033349713947)) (node (lf 1711436585663037500) (lf 1044959922616074328) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 127005338443943) (lf 1116994971095728186) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 8412679163596036030510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 1117018059967332436) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227943) (lf 90169483231246) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3227961) (lf 693635708623208468) (lf 155655)) (node (lf 12416524455) (lf 963883579015348302) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 9298276001523035996206) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 1026943867054456922) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1384593) (lf 3457383) (lf 90170288537626) (lf 1384593)) (node (lf 8781505959233624260750) (lf 1035953265466703877) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 936862535504150670) (lf 1026922976333217846) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927727) (lf 120956211978260) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 6040027143) (lf 990896382766727206) (lf 14161207443)) (node (lf 31339772796967) (lf 1080966172666970140) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839052823) (lf 9150503897146556252218) (lf 5839052823) (lf 5839052823)) (node (lf 7852433461) (lf 15235072038) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819062935) (lf 1116991672695062580) (lf 12819062935) (lf 12819062935)) (node (lf 16980091061) (lf 9150395804158429397038) (lf 16980091061) (lf 16980091061)) (node (lf 6510223393) (lf 8855464088253328293964) (lf 6510223393) (lf 6510223393)) (node (lf 3211529) (lf 990874390789013516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3293509) (lf 990883187419037716) (lf 1597579)) (node (lf 1400971) (lf 125351037140997) (lf 1400971) (lf 1400971)) (node (lf 15638143177) (lf 9150422829054728552500) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 9150612004428334268512) (lf 893003) (lf 893003))) (node (node (lf 13624270987) (lf 3539315) (lf 120957285204000) (lf 13624270987)) (node (lf 1450129) (lf 1135039056419192944) (lf 1450129) (lf 1450129)) (node (lf 101553901350691461298454544) (lf 1026933971449659446) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 138003474464790) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 810743599364210734) (lf 103366441533496) (lf 1237015)) (node (lf 11511308765289750265880) (lf 1026933971449659420) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1777753) (lf 1080966172667183162) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 15235219512) (lf 7986798679) (lf 7986798679))) (node (node (lf 1335331) (lf 126452763508790) (lf 1335331) (lf 1335331)) (node (lf 12752224432) (lf 837765194242801710) (lf 12752224432) (lf 12752224432)) (node (lf 1859779) (lf 1008919572671840334) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 91268860657676) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3260753) (lf 990899680093700116) (lf 319495)) (node (lf 15906250893) (lf 1008923973201428566) (lf 15906250893) (lf 15906250893)) (node (lf 12249124496039062568972) (lf 1080962874132299828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958091) (lf 1022399588180606988) (lf 1958091) (lf 1958091))) (node (node (lf 11745222795) (lf 3359103) (lf 12348489760) (lf 11745222795)) (node (lf 1482805) (lf 1135002771930857500) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 1080981565829988406) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974931) (lf 15234973722) (lf 974931) (lf 974931))) (node (node (lf 3825410069) (lf 1008901983103090734) (lf 7674737355146901635140) (lf 3825410069)) (node (lf 34638576115755) (lf 1035945568885194780) (lf 34638576115755) (lf 34638576115755)) (node (lf 136903762043081) (lf 8412724206189379584058) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641107641) (lf 15235268670) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12148088997) (lf 102263641817146) (lf 12148088997) (lf 12148088997)) (node (lf 97926681079912863791333380) (lf 8412643134799017001006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 125351037190228) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 1044956069225103372) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335889) (lf 3473755) (lf 90170020102166) (lf 335889)) (node (lf 91277957943849737030778894) (lf 126450683035653) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 8855446060660679245876) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980517101) (lf 1130485979371716622) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456911) (lf 8925921308) (lf 1802272) (lf 11879456911)) (node (lf 99517816152213) (lf 117653515976732) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369429) (lf 1117018059967332406) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056403) (lf 1022421580024102948) (lf 2056403) (lf 2056403))) (node (node (lf 10404368996933625331722) (lf 927840488210939956) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1548349) (lf 1080989262411497500) (lf 1548349) (lf 1548349)) (node (lf 15034196172) (lf 7896134317226884448332) (lf 15034196172) (lf 15034196172)) (node (lf 139104664527069) (lf 1802339) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1035920284480454790) (lf 1135009369739460666) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118210990497987) (lf 1008901980485795886) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500755045) (lf 1135033558256894036) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440943) (lf 990888684574605326) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 792714901499150356) (lf 548875)) (node (lf 15637749925) (lf 1026933971449659397) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 1008905279020384308) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899593) (lf 1035953265466703962) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1646761) (lf 3457387) (lf 990888685379911706) (lf 1646761)) (node (lf 1369121227842846736) (lf 1117018059967332359) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1071970524325265550) (lf 1135009369000722486) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194343) (lf 15234924564) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 125351036682245) (lf 101166881374256) (lf 1220629)) (node (lf 34638307680295) (lf 112155823800348) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748119) (lf 927843783860142138) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 124809335144496) (lf 16980549861) (lf 16980549861))) (node (node (lf 12751945878) (lf 102263507337270) (lf 12751945878) (lf 12751945878)) (node (lf 4228341807) (lf 963865983540707374) (lf 4228341807) (lf 4228341807)) (node (lf 123709823844560) (lf 9150666036628746534988) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326217) (lf 990876589812301836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 96766955749396) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 126452763508820) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 8412634130898297126964) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 9298194964217533874272) (lf 909355) (lf 909355))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 120957419438112) (lf 9887580933094851559428)) (node (lf 16174686353) (lf 95661135872028) (lf 16174686353) (lf 16174686353)) (node (lf 114912858316945) (lf 1135020364117164086) (lf 114912858316945) (lf 114912858316945)) (node (lf 132506789224625) (lf 124804904779802) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84023517546404981246148614) (lf 918829990421299246) (lf 118759604551736) (lf 84023517546404981246148614)) (node (lf 16711622837) (lf 1135020364117164060) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769429) (lf 8265105217603160948794) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 1022431477239513148) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476967587) (lf 138546787041285) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 8855274920576303972398) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1135020364117262414) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 990893082486964236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3424597) (lf 990906277163565076) (lf 1368199)) (node (lf 1062952877965000868) (lf 1026938371845161046) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 121509793849485) (lf 8265105214304626065460) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056395) (lf 1022408384273760268) (lf 2056395) (lf 2056395))) (node (node (lf 1187857) (lf 3473791) (lf 120959030247456) (lf 1187857)) (node (lf 33538930286629) (lf 98961684070428) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609772716176) (lf 125351037190198) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 124807186710560) (lf 679987) (lf 679987))) (node (node (lf 5973155865) (lf 1035923580733145134) (lf 118760409858116) (lf 5973155865)) (node (lf 11584834534455803985946) (lf 123151745499164) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1117015867454570696) (lf 9298167921729048674362) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531563521802424) (lf 1022435875957178438) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1368103) (lf 1026922978548154426) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 95663552102446) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 138546787336276) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326241) (lf 675618011578810382) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598057) (lf 3408225) (lf 7010609507207108591638) (lf 598057)) (node (lf 105015240155279) (lf 136347495645189) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 8855464075059188760628) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676941) (lf 1022431474152505358) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 102263507337244) (lf 96768029491236) (lf 14027202705)) (node (lf 101716973625493) (lf 126450682740764) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486623812) (lf 1135033558256894006) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1728691) (lf 1044959919126413348) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 98962086723589) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570810909) (lf 1117019159478976540) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553499295948) (lf 1035940071327039564) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054572732) (lf 639588115048153100) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2751782949) (lf 112156226453509) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 1135002771931217966) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 1008923970718351446) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260721) (lf 103363622961166) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 936830091722489876) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 1117005966212005966) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027399367) (lf 7527109350565335220276) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063176) (lf 1080990361923141722) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1812062219) (lf 3441009) (lf 101165404979226) (lf 1812062219)) (node (lf 11879702673) (lf 1080990363332509798) (lf 11879702673) (lf 11879702673)) (node (lf 62127843434569) (lf 1026932871938015286) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 1022408384944848918) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 126452897726492) (lf 107763951239216) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 1026932871938015260) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 8855364999165921312826) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 15235153968) (lf 2023543) (lf 2023543))) (node (node (lf 53328528777241) (lf 9060384822) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564847) (lf 1035923578652377134) (lf 1564847) (lf 1564847)) (node (lf 15101264080) (lf 1008919572671791182) (lf 15101264080) (lf 15101264080)) (node (lf 3162383) (lf 855760899175350284) (lf 3162383) (lf 3162383)))) (node (node (node (lf 303109) (lf 3375437) (lf 101165002326036) (lf 303109)) (node (lf 11879669901) (lf 136347495596039) (lf 11879669901) (lf 11879669901)) (node (lf 13758980235) (lf 8412643138097551884340) (lf 13758980235) (lf 13758980235)) (node (lf 13355938164704931299370) (lf 9298194966416557129828) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13758505101) (lf 3219847) (lf 891809487940616224) (lf 13758505101)) (node (lf 3959873587) (lf 95663149137948) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595473) (lf 125351037141046) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919390896) (lf 1022420479841370138) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14429642899) (lf 95666572001326) (lf 107764756545596) (lf 14429642899)) (node (lf 16711622809) (lf 125351037141020) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769369) (lf 9150548933142830039098) (lf 66526963769369) (lf 66526963769369)) (node (lf 66527500640313) (lf 15235252284) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8338730055520019054755) (lf 918836587491065914) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 7896125293534955274286) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644037) (lf 9298167932724164952142) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293463) (lf 103363488743436) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204807) (lf 3178841) (lf 127553281785876) (lf 204807)) (node (lf 1062952877964951692) (lf 1117010363385823237) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 121510062301325) (lf 9298122882434240004148) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 1022425976460066828) (lf 1941613) (lf 1941613))) (node (node (lf 5435957263) (lf 9060433925) (lf 1044942872669356064) (lf 5435957263)) (node (lf 93089501971846011145191444) (lf 1026919677798285340) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6107619411) (lf 138546787336246) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 16846127136) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 1116988374160179246) (lf 14765572166) (lf 12416393365)) (node (lf 103916399648923) (lf 136347495645212) (lf 103916399648923) (lf 103916399648923)) (node (lf 9150593986187843141784) (lf 9298185936127558189114) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072827) (lf 16845946950) (lf 2072827) (lf 2072827))) (node (node (lf 88858040197222780681601030) (lf 1080966172666970117) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878649892996) (lf 1116988373153251374) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407143297191) (lf 1117015860944044116) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309861) (lf 792711602964267022) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253511) (lf 3391845) (lf 990900779739562006) (lf 1253511)) (node (lf 105015105872015) (lf 138547525812314) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 9150666023434607001652) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941709) (lf 1022401787740766228) (lf 1941709) (lf 1941709))) (node (node (lf 1812111379) (lf 112159246352412) (lf 8560172045895129923620) (lf 1812111379)) (node (lf 134702322458773) (lf 918836583665713180) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308436063486509076) (lf 7600977394952135344186) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121131109) (lf 1022418281623388198) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025429) (lf 1026919677798285317) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548475) (lf 1135043453861691420) (lf 1548475) (lf 1548475)) (node (lf 794703) (lf 963882476483821644) (lf 794703) (lf 794703)) (node (lf 210014640652350) (lf 5682263784414951669772) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3288670245) (lf 1117004865827602437) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 9298167915131978907694) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 1135024762163773526) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391797) (lf 108861181181966) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 675621310113693716) (lf 155653)) (node (lf 7046897705) (lf 113258758045774) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 9298194936729743179822) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404873) (lf 9298194958719975735382) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1384581) (lf 3359079) (lf 846761396367786010) (lf 1384581)) (node (lf 8781442908838841073806) (lf 1117015860944044039) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813078204559) (lf 963872580610506806) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 1022425976996937748) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 9060384796) (lf 96768163708966) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1008908577555300380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 8412634134196832010298) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 1022435873809694758) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537050976269) (lf 1116991671687872517) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548469) (lf 8264952088618760306734) (lf 1548469) (lf 1548469)) (node (lf 1843297) (lf 9150593979034708475980) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 7231790286609372577804) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 3178821) (lf 990882087907393556) (lf 1204359)) (node (lf 1433771) (lf 6040485895) (lf 1433771) (lf 1433771)) (node (lf 15638012101) (lf 8264979113515059462196) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052578913616040) (lf 1135043453861691482) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624254603) (lf 3424627) (lf 14765211674) (lf 13624254603)) (node (lf 16174686383) (lf 1117024657909678192) (lf 16174686383) (lf 16174686383)) (node (lf 101553310987325458780586000) (lf 963883575726948406) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 1022431474689376278) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 810731505810817156) (lf 138546786828293) (lf 118759067680816) (lf 810731505810817156)) (node (lf 66524279136281) (lf 963883575726948380) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076770979996205891734) (lf 1008908577555513402) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974951) (lf 1022435875017654328) (lf 974951) (lf 974951))) (node (node (lf 1297089471455658000) (lf 123154362794038) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12685090993) (lf 7600896323561772761134) (lf 12685090993) (lf 12685090993)) (node (lf 811043) (lf 8855401038958056620110) (lf 811043) (lf 811043)) (node (lf 3326223) (lf 990882087370522636) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1613957) (lf 3457359) (lf 7231979442191768993812) (lf 1613957)) (node (lf 15906250917) (lf 117653784674309) (lf 15906250917) (lf 15906250917)) (node (lf 12249124497688531386436) (lf 98962086985780) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941675) (lf 9298276037806919712880) (lf 1941675) (lf 1941675))) (node (node (lf 9961593105863934074886) (lf 3473789) (lf 972878680487821344) (lf 9961593105863934074886)) (node (lf 12550824099) (lf 1035923578652311580) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353737) (lf 1008923970718318646) (lf 132506252353737) (lf 132506252353737)) (node (lf 958547) (lf 124809334964250) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 95666437832750) (lf 14765490236) (lf 3825410071)) (node (lf 34638710399003) (lf 117653784674332) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509769) (lf 1080966172667232314) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775325369) (lf 120959030550590) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88255274414891845003001860) (lf 102263641767994) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042054213) (lf 927837186387722286) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 1080981565829988436) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440925) (lf 108861046964236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 335877) (lf 3359067) (lf 891795194289324054) (lf 335877)) (node (lf 34637770711055) (lf 123154228576346) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 1116991671688183860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693645) (lf 1044959917515800588) (lf 7315693645) (lf 7315693645))) (node (node (lf 5436088337) (lf 95666571690012) (lf 1044949469739221024) (lf 5436088337)) (node (lf 103916265447603) (lf 112155286749212) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 1135030259721961526) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 1022408385884373028) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 837768490630152197) (lf 15571058792) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 1117015860944044060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1558295504352788506) (lf 9298239979323086733370) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 208915598835772) (lf 14496325720) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 127005338427555) (lf 1116994971229945914) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 8855401021365870575662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 1135032458745249876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260711) (lf 7305658328797149446158) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548871) (lf 3277113) (lf 6936669407425293664276) (lf 548871)) (node (lf 15637749927) (lf 113255738097669) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 837768490630168628) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803301) (lf 1080987063388209242) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1646737) (lf 3228009) (lf 990883187821690906) (lf 1646737)) (node (lf 1450033) (lf 1035953267547095140) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 1035930175722176566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 909391) (lf 124809334915092) (lf 909391) (lf 909391))) (node (node (lf 12013756563) (lf 123151744991237) (lf 104464745218086) (lf 12013756563)) (node (lf 34638441930791) (lf 1116994970222805020) (lf 34638441930791) (lf 34638441930791)) (node (lf 7986667543) (lf 9298077849736501100602) (lf 7986667543) (lf 7986667543)) (node (lf 16980582645) (lf 16845684774) (lf 16980582645) (lf 16980582645))) (node (node (lf 12819062927) (lf 1135006070465789957) (lf 12819062927) (lf 12819062927)) (node (lf 1564735) (lf 837765192095285294) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 9150611993433217990732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 82472767504396) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3342661) (lf 91269397528596) (lf 1335443)) (node (lf 11745452195) (lf 125353251864660) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 918833285667848244) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 9298185957018279116896) (lf 892971) (lf 892971))) (node (node (lf 11476885643) (lf 3252619) (lf 11006148640) (lf 11476885643)) (node (lf 1974449) (lf 1135043453861691397) (lf 1974449) (lf 1974449)) (node (lf 101553901350691461164236816) (lf 1035941170838618166) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192074449) (lf 1044959918186889238) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47832447000599) (lf 95666437537838) (lf 107764488110136) (lf 47832447000599)) (node (lf 11511308765289616048152) (lf 1035941170838618140) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348821) (lf 1116994970223018042) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 16845832248) (lf 7986798647) (lf 7986798647))) (node (node (lf 2617548835) (lf 131950321729590) (lf 2617548835) (lf 2617548835)) (node (lf 12752191664) (lf 8264979110216524578862) (lf 12752191664) (lf 12752191664)) (node (lf 1859747) (lf 1026933971449757774) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 7674638245168773726220) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3293521) (lf 107762072190996) (lf 581639)) (node (lf 12684927117) (lf 1008923973335646294) (lf 12684927117) (lf 12684927117)) (node (lf 12249124497688531337228) (lf 1116991671688134708) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958059) (lf 1022401787203895308) (lf 1958059) (lf 1958059))) (node (node (lf 13892706443) (lf 3383707) (lf 855787287454646304) (lf 13892706443)) (node (lf 31339638579237) (lf 98959670804508) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855378520966094717072) (lf 1117010363385823286) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974899) (lf 16845586458) (lf 974899) (lf 974899))) (node (node (lf 5972893717) (lf 1026916381478387758) (lf 990900782826569796) (lf 5972893717)) (node (lf 34638576115739) (lf 1080981565829988380) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762043033) (lf 8486511182484352008250) (lf 136903762043033) (lf 136903762043033)) (node (lf 136904835801273) (lf 1022425980218163268) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15369314469) (lf 1008908577555300357) (lf 15369314469) (lf 15369314469)) (node (lf 97926681115941660810297348) (lf 9150512897748741242926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 126450683035732) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 14765096972) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598033) (lf 3490139) (lf 7674638250666331865110) (lf 598033)) (node (lf 97318524510351) (lf 126452763508826) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 9150593965840568942644) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 1130494775464869902) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940559) (lf 3624108039) (lf 15570108448) (lf 14026940559)) (node (lf 103916265447589) (lf 6040240156) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 1135032458745249846) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 1022425978070679588) (lf 2056371) (lf 2056371))) (node (node (lf 12550627475) (lf 98964972666932) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 1117018059967332380) (lf 33539064504349) (lf 33539064504349)) (node (lf 16913268957) (lf 963882476215369804) (lf 16913268957) (lf 16913268957)) (node (lf 139104664395965) (lf 1859804) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1035923583082487942) (lf 927853678659469317) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393167559) (lf 1026916379263713326) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 1117024657037197396) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 96766553096206) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 828743699054985236) (lf 286739)) (node (lf 12416589993) (lf 1035941170838618117) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 1080962874132054068) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 1080989262411497562) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454317793767374980) (lf 3285391) (lf 96767358402586) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 1135032458745249797) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712209) (lf 112155823800374) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 16845537300) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801187861) (lf 125353251864604) (lf 103365904662576) (lf 46732801187861)) (node (lf 34638307581975) (lf 963882476215304220) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 8265069188806141919290) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 138003474677808) (lf 16980549813) (lf 16980549813))) (node (node (lf 12751945870) (lf 112159112134710) (lf 12751945870) (lf 12751945870)) (node (lf 4228309039) (lf 95663551856686) (lf 4228309039) (lf 4228309039)) (node (lf 123709823844560) (lf 9298276018015710412876) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195149) (lf 84671790792716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3260743) (lf 7674674278363839266836) (lf 1089541)) (node (lf 12550758539) (lf 131950321729620) (lf 12550758539) (lf 12550758539)) (node (lf 5302214667) (lf 8855355988668131672116) (lf 5302214667) (lf 5302214667)) (node (lf 811083) (lf 9150666047623862812768) (lf 811083) (lf 811083))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 1044926379994693664) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 837765192095219740) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 117653516222518) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587536) (lf 1022407285701640218) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10256777044238889312262) (lf 927837189676056622) (lf 14765457464) (lf 10256777044238889312262)) (node (lf 136901614280873) (lf 117653516222492) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426865737) (lf 8412679170193105797178) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781975) (lf 124809335242812) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013838499) (lf 138547391594550) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 9150422825756193669166) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 8412724217184495861838) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 101164465455116) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3473749) (lf 114359142055956) (lf 1630343)) (node (lf 1062946280492531852) (lf 1035945571099918422) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 121510062301381) (lf 8412679166894570913844) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056363) (lf 1022418279878557708) (lf 2056363) (lf 2056363))) (node (node (lf 1140973581) (lf 3506559) (lf 12751192096) (lf 1140973581)) (node (lf 33538930286613) (lf 963869282075574300) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 126450683035702) (lf 1728595) (lf 1728595)) (node (lf 13651122103079349665842) (lf 124807857881120) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10268893333) (lf 1080959577006932014) (lf 14765555780) (lf 10268893333)) (node (lf 11584825526706189451290) (lf 125351037190172) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008925627905540248) (lf 8486529196882861523002) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9187586568371679461560) (lf 124809335324742) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 56628003282983) (lf 1026922978682372154) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 1008901980485746734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 1026943867054456916) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178789) (lf 6124994650483552600078) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79791760605869320014184452) (lf 3490145) (lf 990895282181341206) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 136348368306266) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 9150611980239078457396) (lf 5436465167) (lf 5436465167)) (node (lf 1941733) (lf 1022435872199081998) (lf 1941733) (lf 1941733))) (node (node (lf 936845489248256140) (lf 102258473926663) (lf 101166076067876) (lf 936845489248256140)) (node (lf 134702591025317) (lf 131948911968284) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544182333624451366932) (lf 1117024657037197366) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9224480056518695862450) (lf 15235055652) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236557) (lf 98964972716084) (lf 18143888236557) (lf 18143888236557)) (node (lf 1423171021246464028) (lf 1135033558256893980) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 6510305367) (lf 1080976068271833164) (lf 6510305367) (lf 6510305367)) (node (lf 1139548160517701820) (lf 6493893502061884063756) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3288670247) (lf 1008918475777507404) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 8412724199592309817390) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227497) (lf 1026938369496268886) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309873) (lf 7305793436785970806798) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3195197) (lf 972858889278324756) (lf 1138821)) (node (lf 1400875) (lf 1135020364117164037) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 7600896326860307644468) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063144) (lf 1117019159478976602) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5033385995) (lf 3457393) (lf 990895282449776666) (lf 5033385995)) (node (lf 16174686383) (lf 1117019159478976517) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192783) (lf 1080976068271767606) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 1130494776001740822) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980840616371656237060) (lf 131950321729564) (lf 108863462883376) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 1080976068271767580) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 9150512904345811009594) (lf 135804116066455) (lf 135804116066455)) (node (lf 991351) (lf 16845766704) (lf 991351) (lf 991351))) (node (node (lf 53328528777233) (lf 117653515976709) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819325103) (lf 1080959575597170734) (lf 12819325103) (lf 12819325103)) (node (lf 123709823844560) (lf 1135020364117213262) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211535) (lf 936825693675978764) (lf 3211535) (lf 3211535)))) (node (node (node (lf 565253) (lf 3391821) (lf 7010609506107596963860) (lf 565253)) (node (lf 11476967565) (lf 138546787287045) (lf 11476967565) (lf 11476967565)) (node (lf 13893198019) (lf 8855364995867386429492) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 9150666049822886068324) (lf 1958125) (lf 1958125))) (node (node (lf 918813498284261508) (lf 3375485) (lf 936845484885409824) (lf 918813498284261508)) (node (lf 3959840787) (lf 963865983540641820) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556937) (lf 131948912214070) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367650955440) (lf 1022421579353014298) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 963853893275631750) (lf 963865983540641797) (lf 990900782289698876) (lf 963853893275631750)) (node (lf 1116994424494424216) (lf 126450682986524) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103971162662587912732344344) (lf 9298122885732774887482) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 13872496543863466164312) (lf 16845865020) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 918836587625283642) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 8265060175009817395246) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 9150666037728258162766) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326231) (lf 990896381021896716) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335879) (lf 3211609) (lf 990876590483390486) (lf 335879)) (node (lf 1433647) (lf 1117010364258517078) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 1008905279020679220) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 1022431474018287628) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731789) (lf 136348502523909) (lf 13153894432) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 1080962874132037660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839151171) (lf 1026943867054456886) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 127558583386144) (lf 2007251) (lf 2007251))) (node (node (lf 14563877013) (lf 1135002771930857477) (lf 118761215164496) (lf 14563877013)) (node (lf 103916399583387) (lf 138546787336220) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454455960) (lf 8855473085556978401338) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2056379) (lf 1022435876628267088) (lf 2056379) (lf 2056379))) (node (node (lf 88859811084653856798556166) (lf 1080966174076698682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1135002771931168814) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1135030259721961556) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326245) (lf 936826793187606542) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1384583) (lf 3424613) (lf 108861718052886) (lf 1384583)) (node (lf 131404458746023) (lf 1026943869269082208) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300559) (lf 9298239976024551850036) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 124804502126612) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 113258757996572) (lf 108862657576996) (lf 1812127763)) (node (lf 6936804533563976614036) (lf 927843783054671900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 918836584202731578) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 1022420480646676518) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025421) (lf 1026919680013271092) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 810743594062610478) (lf 16980091067) (lf 16980091067)) (node (lf 6107619407) (lf 8265105227498765598796) (lf 6107619407) (lf 6107619407)) (node (lf 3162371) (lf 666609712812425228) (lf 3162371) (lf 3162371))) (node (node (lf 3825541157) (lf 1117004866700378188) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 8486529190285791756334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404901) (lf 8855446079352376918102) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424565) (lf 114358739402766) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 548869) (lf 3178809) (lf 6789077440436839301140) (lf 548869)) (node (lf 11342766245) (lf 963883575726948357) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 9150666020136072118318) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404841) (lf 9298239994716249522262) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1646725) (lf 3408231) (lf 120956614082586) (lf 1646725)) (node (lf 8781505959783715651726) (lf 1117015861950873696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405532684431) (lf 102260621656118) (lf 131405532684431) (lf 131405532684431)) (node (lf 909415) (lf 1022431474555158548) (lf 909415) (lf 909415))) (node (node (lf 10403111059) (lf 117656804573212) (lf 101166210285606) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 1026922976333217820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151175) (lf 8486421110491804434490) (lf 5839151175) (lf 5839151175)) (node (lf 7852564565) (lf 124809335062566) (lf 7852564565) (lf 7852564565))) (node (node (lf 10478020865789331144716) (lf 1116991672560844852) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091061) (lf 8412526041208705155118) (lf 16980091061) (lf 16980091061)) (node (lf 6510288977) (lf 9298167931624653324364) (lf 6510288977) (lf 6510288977)) (node (lf 3383707) (lf 990873291277369356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3195205) (lf 8560027921910960783380) (lf 1204363)) (node (lf 1400995) (lf 123154228576340) (lf 1400995) (lf 1400995)) (node (lf 14564335817) (lf 8486340042399976734772) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 8486529217773582450784) (lf 909421) (lf 909421))) (node (node (lf 10403045515) (lf 3473779) (lf 127553684439066) (lf 10403045515)) (node (lf 1450153) (lf 1117024658043895920) (lf 1450153) (lf 1450153)) (node (lf 101553901283135817486237712) (lf 113255738097718) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 1022435872735952918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 98966046916740) (lf 138547391594524) (lf 14765391920) (lf 98966046916740)) (node (lf 66524279119897) (lf 113255738097692) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108004270018969750) (lf 1026922976333430842) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 974935) (lf 138003474743352) (lf 974935) (lf 974935))) (node (node (lf 1297089471455625232) (lf 125353251864630) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 104466222612656) (lf 837765193840148526) (lf 104466222612656) (lf 104466222612656)) (node (lf 1876195) (lf 9150548944137946316878) (lf 1876195) (lf 1876195)) (node (lf 3178773) (lf 90169349013516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3178833) (lf 990896381558767636) (lf 122887)) (node (lf 12685025421) (lf 117656670388310) (lf 12685025421) (lf 12685025421)) (node (lf 12248998395249496195084) (lf 1008905279020630068) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958115) (lf 1022395190134030348) (lf 1958115) (lf 1958115))) (node (node (lf 11745239183) (lf 3506557) (lf 120958627545120) (lf 11745239183)) (node (lf 12550824083) (lf 1080959575597105180) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353681) (lf 1026938369496236086) (lf 132506252353681) (lf 132506252353681)) (node (lf 958515) (lf 138003474497562) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 95666572050478) (lf 127555966140476) (lf 5972893719)) (node (lf 33539064487963) (lf 1008923970718318620) (lf 33539064487963) (lf 33539064487963)) (node (lf 136904298930391) (lf 1116994970223067194) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238745) (lf 124809335259198) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10773348927599102173188) (lf 963872583899070522) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 55531042086981) (lf 7896134300734210031662) (lf 55531042086981) (lf 55531042086981)) (node (lf 8707908163813707907236) (lf 1135024762163740756) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522845) (lf 114358605185036) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598021) (lf 3391835) (lf 120956345647126) (lf 598021)) (node (lf 91277957943850287122169894) (lf 123154362794074) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 1135006070466101300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 15234859020) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 98959536390149) (lf 13959299104) (lf 5436219409)) (node (lf 101716973740197) (lf 113254932594716) (lf 101716973740197) (lf 101716973740197)) (node (lf 117661905731730) (lf 1035953265466703926) (lf 117661905731730) (lf 117661905731730)) (node (lf 2023603) (lf 1022413883442593828) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 837768495663366196) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 1135030259721961500) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103322218701) (lf 9298276008120105762874) (lf 139103322218701) (lf 139103322218701)) (node (lf 208915598770236) (lf 15235481688) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 783718705347707014) (lf 1135009369000722437) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821732469624815622) (lf 9150548926545760272430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1080990361923141716) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 91268994875406) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3309881) (lf 990876590349172756) (lf 155659)) (node (lf 11879653541) (lf 113258623877198) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 98961684086836) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388489) (lf 1117015860944044122) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1384601) (lf 3359083) (lf 91269800181786) (lf 1384601)) (node (lf 62125695688745) (lf 1117018059967332357) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071971074416656526) (lf 1080966172666970166) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 909359) (lf 138003474448404) (lf 909359) (lf 909359))) (node (node (lf 14161240211) (lf 123151744991239) (lf 108862791794726) (lf 14161240211)) (node (lf 34638441930775) (lf 1135009369000722460) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511405016791359471638) (lf 927843783457488954) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114405) (lf 1022418282294476848) (lf 16712114405) (lf 16712114405))) (node (node (lf 12819030159) (lf 1135006071070359604) (lf 12819030159) (lf 12819030159)) (node (lf 34638576148527) (lf 927837185984872494) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401054597152) (lf 8855473095452583051340) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260681) (lf 693631310576697356) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3162439) (lf 6789194534027151147028) (lf 1597587)) (node (lf 12550791339) (lf 125351037140999) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 7896125296833490157620) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 8855473106447699329120) (lf 909411) (lf 909411))) (node (node (lf 13624369291) (lf 3375481) (lf 792724797103849504) (lf 13624369291)) (node (lf 16174686353) (lf 1135043454465704056) (lf 16174686353) (lf 16174686353)) (node (lf 123709085573325) (lf 1080977167783411766) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 15234940950) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10256632912558071889926) (lf 95666571755566) (lf 108863999754296) (lf 10256632912558071889926)) (node (lf 12416622761) (lf 1080977167783411740) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882133) (lf 1135009369000935482) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 1130507972691607612) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885984291) (lf 136347495350277) (lf 2885984291) (lf 2885984291)) (node (lf 12617973936) (lf 8412553062806469427246) (lf 12617973936) (lf 12617973936)) (node (lf 1876069) (lf 1080977167783510094) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 990888684440387596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3342673) (lf 7674737328758622568468) (lf 1171591)) (node (lf 15906349197) (lf 1026938369496236037) (lf 15906349197) (lf 15906349197)) (node (lf 121510062301387) (lf 1135006070466052148) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859787) (lf 124803965255692) (lf 1859787) (lf 1859787))) (node (node (lf 13892968591) (lf 3408255) (lf 120958896013344) (lf 13892968591)) (node (lf 31339638579221) (lf 837768490630152220) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906966672) (lf 1135024762163740726) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811091) (lf 124805710135328) (lf 811091) (lf 811091))) (node (node (lf 3825475609) (lf 1026916381612605486) (lf 8560181070686570725444) (lf 3825475609)) (node (lf 11584834534455804051498) (lf 1117010363385823260) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136904298930377) (lf 8855446063959214129210) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521933528) (lf 15235317828) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15369412773) (lf 1008908580172857402) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311491) (lf 9298086850338686091310) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 131948912263252) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 127552744914956) (lf 3277089) (lf 3277089)))) (node (node (node (lf 335897) (lf 3539291) (lf 96767089967126) (lf 335897)) (node (lf 105015240155303) (lf 131948912263173) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436465227) (lf 9298167918430513791028) (lf 5436465227) (lf 5436465227)) (node (lf 1974509) (lf 1022425976594284558) (lf 1974509) (lf 1974509))) (node (node (lf 11879456909) (lf 9060139036) (lf 91270471270436) (lf 11879456909)) (node (lf 103916265447573) (lf 123151745204252) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 1080990361923141686) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 1022431475628900388) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 98961684070407) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 1135032458745249820) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553499295948) (lf 1008918473160163404) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054703836) (lf 2056412) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1035923583015338118) (lf 112159112200268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007486189767) (lf 1080959575597465646) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243881) (lf 1135039055815114836) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211569) (lf 7674674275065304383502) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 846758097832902676) (lf 548883)) (node (lf 15637815465) (lf 1080977169192976462) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 1116991671687888948) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803273) (lf 1117018059967332442) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1006739467) (lf 3375473) (lf 7674674281662374150170) (lf 1006739467)) (node (lf 1369155862660448272) (lf 1135032459349426276) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53331750412365) (lf 963882476215304246) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194287) (lf 1022401787874983958) (lf 16175194287) (lf 16175194287))) (node (node (lf 83417800140907063963435012) (lf 125353386082332) (lf 104465416306736) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855654) (lf 112156226453532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 8412643141396086767674) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 1044959919931719728) (lf 16443547829) (lf 16443547829))) (node (node (lf 12751913102) (lf 113258623778870) (lf 12751913102) (lf 12751913102)) (node (lf 12819325103) (lf 1008901980485500974) (lf 12819325103) (lf 12819325103)) (node (lf 15101296856) (lf 963883575726997582) (lf 15101296856) (lf 15101296856)) (node (lf 3244301) (lf 792710503452639244) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106501) (lf 3293511) (lf 7969822183543728963604) (lf 106501)) (node (lf 11879669925) (lf 136347495596037) (lf 11879669925) (lf 11879669925)) (node (lf 13893214411) (lf 927840484922605620) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 9298240000213807661152) (lf 811051) (lf 811051))) (node (node (lf 9887797112474236461060) (lf 3473785) (lf 11140382752) (lf 9887797112474236461060)) (node (lf 3691421747) (lf 918829986595848220) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353743) (lf 6040485942) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587504) (lf 1022408385213284378) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118207768879251) (lf 927837189810274350) (lf 7305766440476973973564) (lf 118207768879251)) (node (lf 136901614280857) (lf 6040485916) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426865689) (lf 8486466146488078221370) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 1044959920737026108) (lf 2039929) (lf 2039929))) (node (node (lf 11476983971) (lf 138547525812278) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 9297996778346138517550) (lf 13624713411) (lf 13624713411)) (node (lf 107598382910851810972958756) (lf 8855446074954330406990) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227927) (lf 7010609501709550452748) (lf 3227927) (lf 3227927)))) (node (node (node (lf 57349) (lf 3490133) (lf 118757188632596) (lf 57349)) (node (lf 1062952877965000844) (lf 1080981565829988357) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 114912724033677) (lf 8855401024664405458996) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 1022420478901846028) (lf 1663147) (lf 1663147))) (node (node (lf 2214731791) (lf 3539327) (lf 891820483057057824) (lf 2214731791)) (node (lf 31339638464533) (lf 98962086723612) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 131948912263222) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 124809065988128) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 1116988373152940037) (lf 127556503011396) (lf 12416393367)) (node (lf 11584834533905444192282) (lf 126450683035676) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1117015867454570648) (lf 8855464078357723643962) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531562716496056) (lf 1044959921408114758) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 30239724199971) (lf 1035930177802911802) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026930679425286276) (lf 1026916379263664174) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777095) (lf 1035951066443415636) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 82472901722126) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1106053) (lf 3514795) (lf 103364159832086) (lf 1106053)) (node (lf 105015105904807) (lf 138546787336197) (lf 105015105904807) (lf 105015105904807)) (node (lf 5302181903) (lf 8855473082258443518004) (lf 5302181903) (lf 5302181903)) (node (lf 16980484301) (lf 15234875406) (lf 16980484301) (lf 16980484301))) (node (node (lf 1204243) (lf 102263641554972) (lf 103365099356196) (lf 1204243)) (node (lf 134702591025301) (lf 136347495350300) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063486623764) (lf 1135039055815114806) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 16845668388) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477275) (lf 1008905279020367877) (lf 33537319477275) (lf 33537319477275)) (node (lf 1423205656064065564) (lf 1117024657037197340) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 794715) (lf 1117004865827668044) (lf 794715) (lf 794715)) (node (lf 9335178535360133824700) (lf 78074720927756) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825541159) (lf 1026932871938015237) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 8855446057362144362542) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642313) (lf 1080981565830021206) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326257) (lf 7674728318260832927758) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204357) (lf 3277117) (lf 120956211429396) (lf 1204357)) (node (lf 3959808043) (lf 117653516222471) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 837768492375031860) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 1135033558256894042) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9597722763) (lf 3482023) (lf 103364428267546) (lf 9597722763)) (node (lf 11879702697) (lf 1117019160351539302) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418185) (lf 1117004865827602486) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317645164718) (lf 1130500273559961622) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516071190675) (lf 136347495137285) (lf 990906279042613296) (lf 99516071190675)) (node (lf 31339772813353) (lf 1117004865827602460) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108004270019068102) (lf 9298086856935755857978) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121147495) (lf 1022425979412856888) (lf 8121147495) (lf 8121147495))) (node (node (lf 1297054836503805968) (lf 6040240133) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12819341497) (lf 1116988373153005614) (lf 12819341497) (lf 12819341497)) (node (lf 827491) (lf 963883575995449422) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 120955674558476) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155205) (lf 3440973) (lf 990895282047123476) (lf 1155205)) (node (lf 12684976269) (lf 138547391594580) (lf 12684976269) (lf 12684976269)) (node (lf 13893197963) (lf 9150512901047276126260) (lf 13893197963) (lf 13893197963)) (node (lf 1941731) (lf 9298276031209849946212) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3391869) (lf 120958090608672) (lf 1171471)) (node (lf 12550840499) (lf 95663551791132) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353741) (lf 136347495596086) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085497268139327664) (lf 1022425977399590938) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1253401) (lf 963865986695086126) (lf 108864268189756) (lf 1253401)) (node (lf 1531963) (lf 131948912214044) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 1008908577555562554) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466164280) (lf 882809987213590590) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528894308389) (lf 927843786745823290) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 8412634127599762243630) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 9298276019115222040654) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162395) (lf 104463000387596) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598023) (lf 3227993) (lf 84672461881366) (lf 598023)) (node (lf 34637904994343) (lf 1117010363385823239) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793800333) (lf 1026919677798596660) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 1022435872064864268) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473613) (lf 138547525812229) (lf 936857579513495584) (lf 3288473613)) (node (lf 93091568025198314593337364) (lf 1116991671687872540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586627) (lf 1035951066443415606) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 811040) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 1135002772535476270) (lf 14765654096) (lf 14564139161)) (node (lf 102816351084699) (lf 1026943867054456860) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107586587) (lf 9150620990736868098106) (lf 6107586587) (lf 6107586587)) (node (lf 2072701) (lf 1044959922079203408) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120682653817520134) (lf 1080966174210916410) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 963865983809404974) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 1035953265466703956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 120955808776206) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3457381) (lf 114359276273686) (lf 1646727)) (node (lf 131404458745999) (lf 1026943867054456839) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 9298276004821570879540) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 1022408384810631188) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 5637373957) (lf 114360215797796) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 102260219002908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 7896125300132025040954) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131061) (lf 1022425978204897318) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888187405) (lf 1026919677798285319) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107381) (lf 6862999539014284247086) (lf 12685107381) (lf 12685107381)) (node (lf 745559) (lf 8412679180088710447180) (lf 745559) (lf 745559)) (node (lf 3195139) (lf 6051198665889813790732) (lf 3195139) (lf 3195139))) (node (node (lf 7046766629) (lf 1135019264605519877) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 8855464071760653877294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835916005) (lf 9150593984532266614870) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522869) (lf 118756785979406) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 90119) (lf 3211577) (lf 82473304375316) (lf 90119)) (node (lf 11879653543) (lf 963883578881130574) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 9298239972726016966702) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 9298276023513268551766) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1253521) (lf 3424615) (lf 10335027226) (lf 1253521)) (node (lf 8781505959783715618958) (lf 1135030259721961477) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074416656582) (lf 1008908577555300406) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449927759) (lf 1022435872601735188) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 6040027141) (lf 103365233573926) (lf 12013723795)) (node (lf 34638441930803) (lf 1035930175722176540) (lf 34638441930803) (lf 34638441930803)) (node (lf 5839151127) (lf 8855355991966666555450) (lf 5839151127) (lf 5839151127)) (node (lf 7852564533) (lf 1044959919260631078) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403111055) (lf 1116991671687872519) (lf 10403111055) (lf 10403111055)) (node (lf 2072765) (lf 8855247898978539700270) (lf 2072765) (lf 2072765)) (node (lf 6510288929) (lf 8486529206778466173004) (lf 6510288929) (lf 6510288929)) (node (lf 3178761) (lf 81373255860236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3260741) (lf 90169885884436) (lf 1335435)) (node (lf 1532075) (lf 123154362794068) (lf 1532075) (lf 1532075)) (node (lf 15638077641) (lf 8855274923874838855732) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 8855464099248444571744) (lf 893027) (lf 893027))) (node (node (lf 11476787339) (lf 3506547) (lf 792723697592205344) (lf 11476787339)) (node (lf 16174686377) (lf 1135039055815114757) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461298487312) (lf 1008919572671742006) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13577312605488510992432) (lf 124809334931478) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 98966248267908) (lf 138546786828295) (lf 127555160834096) (lf 98966248267908)) (node (lf 11511025036863824265240) (lf 1008919572671741980) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108003719927611542) (lf 1035930175722389562) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974903) (lf 1044959920468590648) (lf 974903) (lf 974903))) (node (node (lf 10625756950164750401552) (lf 126450682740741) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12752224440) (lf 7896044228741662457902) (lf 12752224440) (lf 12752224440)) (node (lf 1892579) (lf 9298122896727891165262) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 990883186882166796) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3244369) (lf 104463537258516) (lf 188423)) (node (lf 15906349233) (lf 117656804606038) (lf 15906349233) (lf 15906349233)) (node (lf 12249124497688531386380) (lf 1026919677798547508) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056431) (lf 1022398488668962828) (lf 2056431) (lf 2056431))) (node (node (lf 13892722831) (lf 3539325) (lf 1044936275599491104) (lf 13892722831)) (node (lf 837768498751226002) (lf 1116988373152940060) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855446076609906966728) (lf 1035945568885194806) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974947) (lf 1044959918455324698) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 1008901982968873006) (lf 14765506622) (lf 2214797333)) (node (lf 33539064422427) (lf 1026938369496236060) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709622509721) (lf 1135009369000984634) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641238713) (lf 12751495230) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12148056227) (lf 102263507599418) (lf 12148056227) (lf 12148056227)) (node (lf 97926090784102505085681668) (lf 8265069182209072152622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003056068993060733092) (lf 123151745499220) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178785) (lf 118756651761676) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204817) (lf 3440987) (lf 10066591766) (lf 204817)) (node (lf 91277957943850287122169870) (lf 125351037190149) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 8412724202890844700724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177957) (lf 16845471756) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956877) (lf 3624108037) (lf 14496235552) (lf 9731956877)) (node (lf 101716973740181) (lf 5637586972) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 1080989262411497526) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056419) (lf 1022418281489170468) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707979) (lf 918833285130780677) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 1035953265466703900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295948) (lf 927853679062138956) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436585663037500) (lf 16846094424) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8486285992611741450374) (lf 1135009369605242938) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848774) (lf 9298122879135705120814) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 1117019159478976596) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359023) (lf 7674638246268285353998) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 84672327663636) (lf 286731)) (node (lf 12416524453) (lf 1008919575154917454) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 98962086740020) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 1135030259721961562) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1646745) (lf 3441003) (lf 7674638252865355120666) (lf 1646745)) (node (lf 62125695688721) (lf 1117018060839911524) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071971074416623758) (lf 1116994970222805046) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449731119) (lf 1044959918052671508) (lf 7449731119) (lf 7449731119))) (node (node (lf 7748434236364146507923) (lf 123154362794012) (lf 14765309990) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 927853678659469340) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 7896134307331279798330) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114357) (lf 1130512369932877872) (lf 16712114357) (lf 16712114357))) (node (node (lf 10335993998) (lf 102258474139653) (lf 10335993998) (lf 10335993998)) (node (lf 4228341815) (lf 95663149203502) (lf 4228341815) (lf 4228341815)) (node (lf 123709890961617) (lf 9150621000632472748108) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293449) (lf 6936669403027247153164) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3211591) (lf 990888684977258516) (lf 1597603)) (node (lf 11745452171) (lf 126450682986501) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 8265060178308352278580) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 9150621011627589025888) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 3408249) (lf 828753594659684384) (lf 1155085)) (node (lf 16174686377) (lf 810743593928343580) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595533) (lf 1117005965339246646) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856721) (lf 16845553686) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777027746147745798) (lf 837765197128482862) (lf 114361557975096) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 1117005965339246620) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 963872580879171642) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 1022425979681292348) (lf 16712130791) (lf 16712130791))) (node (node (lf 11208532131) (lf 136348368306230) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 8486340039101441851438) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1117005965339344974) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 96766418878476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3375445) (lf 108861583835156) (lf 1237127)) (node (lf 846773498378748044) (lf 1026938369496236039) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 114912724082829) (lf 963869282344288308) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 1022407284762116108) (lf 1859755) (lf 1859755))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 12616957984) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 927840484519739420) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906933904) (lf 123151745499190) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811059) (lf 124806918242336) (lf 811059) (lf 811059))) (node (node (lf 5972959257) (lf 1035923578652311557) (lf 108864805060676) (lf 5972959257)) (node (lf 11584834534455804051482) (lf 1135024762163740700) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 136904298930329) (lf 9150593969139103825978) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521933496) (lf 1022431477910601798) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8412526037914533249156) (lf 1026922976333217797) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 963865983540953134) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 136347495645268) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293473) (lf 81373390077966) (lf 3293473) (lf 3293473)))) (node (node (node (lf 598041) (lf 3318163) (lf 101165136543766) (lf 598041)) (node (lf 97318524477583) (lf 131950321729626) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465223) (lf 8486529193584326639668) (lf 5436465223) (lf 5436465223)) (node (lf 16980484325) (lf 1130512367651176462) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940557) (lf 102258473926661) (lf 7674638258362913259556) (lf 14026940557)) (node (lf 134702859493557) (lf 125351036895260) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610133) (lf 1117019159478976566) (lf 64327403610133) (lf 64327403610133)) (node (lf 1859763) (lf 124809335046180) (lf 1859763) (lf 1859763))) (node (node (lf 102264984453258) (lf 98965106884660) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860061) (lf 1080990361923141660) (lf 68723570860061) (lf 68723570860061)) (node (lf 16913244364) (lf 1026932871938080844) (lf 16913244364) (lf 16913244364)) (node (lf 1139548161054703804) (lf 15571116136) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1384489) (lf 963882479503720524) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 1116988373153300526) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 1135043453861691476) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244337) (lf 101164599672846) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 855765297221861396) (lf 548899)) (node (lf 15637881001) (lf 1117005965339246597) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 1135006070465806388) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803241) (lf 1135032458745249882) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812045835) (lf 3408241) (lf 990893083426488346) (lf 1812045835)) (node (lf 1450159) (lf 1080990361923141637) (lf 1450159) (lf 1450159)) (node (lf 62127843434573) (lf 1008918473160097846) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911055) (lf 1022407285433204758) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980732527781374738436) (lf 126450682527749) (lf 7674728336952530599984) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 1008918473160097820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 8486430117691059191866) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135043461982748852) (lf 11811971120) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 104463940632718) (lf 8926167094) (lf 104463940632718) (lf 104463940632718)) (node (lf 1564859) (lf 1026916379263418414) (lf 1564859) (lf 1564859)) (node (lf 15101296848) (lf 113255738146894) (lf 15101296848) (lf 15101296848)) (node (lf 3326221) (lf 846753699786391564) (lf 3326221) (lf 3326221)))) (node (node (node (lf 172037) (lf 3342663) (lf 990893083023835156) (lf 172037)) (node (lf 12685025451) (lf 136348368306260) (lf 12685025451) (lf 12685025451)) (node (lf 13758980291) (lf 927840485325258804) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 9298276029010826690656) (lf 614443) (lf 614443))) (node (node (lf 13758472331) (lf 3187075) (lf 828759092217905184) (lf 13758472331)) (node (lf 3959857203) (lf 927837185984806940) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573265) (lf 123151745450038) (lf 123709085573265) (lf 123709085573265)) (node (lf 8892402629997261095088) (lf 1022418280818081818) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429659287) (lf 95666437783598) (lf 104466221613116) (lf 14429659287)) (node (lf 16711622825) (lf 123151745450012) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769417) (lf 8855401027962940342330) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440164409) (lf 12617277500) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12013854883) (lf 918836583665713157) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 918829987132964910) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 9150593980134220103758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 990895281510252556) (lf 3277079) (lf 3277079)))) (node (node (node (lf 139271) (lf 3424599) (lf 14765162516) (lf 139271)) (node (lf 1062952877562298508) (lf 1080981567239487574) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 130306960662733) (lf 9150548929844295155764) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023323630321834) (lf 1022421578413490188) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473615) (lf 113258757996549) (lf 936856480001851424) (lf 3288473615)) (node (lf 33538661720085) (lf 1008905279020367900) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 136347495645238) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 15235514400) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 1116988374025961518) (lf 114362497499206) (lf 14563877015)) (node (lf 105016045559963) (lf 131948912263196) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117012018962432152) (lf 9150611983537613340730) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121530463204868280) (lf 15235334214) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 56628540203047) (lf 1035930177937129530) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 1080959575597416494) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608413863) (lf 1080987063388209236) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260709) (lf 84671925010446) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3375461) (lf 107762206408726) (lf 1187975)) (node (lf 96218744414351) (lf 138546787336199) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364581849158054887438) (lf 9150620987438333214772) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2072813) (lf 16845488142) (lf 2072813) (lf 2072813))) (node (node (lf 1543675923) (lf 112155286536197) (lf 104464611000356) (lf 1543675923)) (node (lf 103915996881045) (lf 138546787041308) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 1135043453861691446) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389599349) (lf 1022413883576811558) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944730714125) (lf 1008905281637974068) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107381) (lf 1135039055815114780) (lf 12685107381) (lf 12685107381)) (node (lf 794711) (lf 1135019264605585484) (lf 794711) (lf 794711)) (node (lf 909375) (lf 5534689831825006821388) (lf 909375) (lf 909375))) (node (node (lf 7046766631) (lf 1035940071326973957) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 9150593962542034059310) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 1117010363385856086) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 107761669537806) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 9932374036) (lf 1335429)) (node (lf 3959775267) (lf 117656804573268) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 7896044232040197341236) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 1117024657037197402) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403029131) (lf 3359091) (lf 7674737332057157451802) (lf 10403029131)) (node (lf 132503030849705) (lf 1135033558256893957) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192781) (lf 1135019264605519926) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 1022425977131155478) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 136348368306204) (lf 8560226095687728234544) (lf 810731505810817156)) (node (lf 66524279136309) (lf 1135019264605519900) (lf 66524279136309) (lf 66524279136309)) (node (lf 972895731106496662) (lf 963872580610719802) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147479) (lf 1130512370469748792) (lf 8121147479) (lf 8121147479))) (node (node (lf 10625756950164750401552) (lf 8926216246) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819341489) (lf 1135002771930923054) (lf 12819341489) (lf 12819341489)) (node (lf 843875) (lf 8265105228598277226574) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 9395503116) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1220741) (lf 3457357) (lf 8560136008302017871892) (lf 1220741)) (node (lf 12685025445) (lf 138546787287047) (lf 12685025445) (lf 12685025445)) (node (lf 1679437) (lf 9298086853637220974644) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 9150666050922397696102) (lf 2056429) (lf 2056429))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 11811553312) (lf 9961448974183116652550)) (node (lf 12148170915) (lf 1008901980485435420) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 138546787287094) (lf 123709085556881) (lf 123709085556881)) (node (lf 974965) (lf 1022431474957811738) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 963865986829303854) (lf 114361826410556) (lf 1677910037)) (node (lf 34638710399027) (lf 136347495596060) (lf 34638710399027) (lf 34638710399027)) (node (lf 103972048137830297584074776) (lf 1026922976333479994) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466033208) (lf 1022431477373730878) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10773132748219717271556) (lf 927843786880041018) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 9150503890549486485550) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 117653784674388) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244315) (lf 990899679556829196) (lf 3244315) (lf 3244315)))) (node (node (node (lf 139269) (lf 3277145) (lf 792716001010778134) (lf 139269)) (node (lf 26941189316623) (lf 1117010364392734806) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 1035926877187555380) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194637) (lf 124809334849548) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 138547391594503) (lf 120959567183904) (lf 5435957261)) (node (lf 93091568007182266614972436) (lf 1135006070465789980) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107586579) (lf 1080987063388209206) (lf 6107586579) (lf 6107586579)) (node (lf 2056439) (lf 1859616) (lf 2056439) (lf 2056439))) (node (node (lf 972878684850667668) (lf 98959670804485) (lf 14765719640) (lf 972878684850667668)) (node (lf 9224227824150620029098) (lf 1035951066443415580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107521051) (lf 9298194943326812946490) (lf 6107521051) (lf 6107521051)) (node (lf 208915598835820) (lf 15235416144) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 127004935774371) (lf 1116994970222804997) (lf 127004935774371) (lf 127004935774371)) (node (lf 56630687948871) (lf 8265105211006091182126) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 1080989262411497556) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211559) (lf 9529720846) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187973) (lf 3506533) (lf 14765178902) (lf 1187973)) (node (lf 7010555477762724118670) (lf 1026943869403299936) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858267791) (lf 918836583665713206) (lf 114912858267791) (lf 114912858267791)) (node (lf 925807) (lf 1022418280415428628) (lf 925807) (lf 925807))) (node (node (lf 10403094675) (lf 8926167068) (lf 118758262374436) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 963872580610506780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401671) (lf 918836584605384762) (lf 5973401671) (lf 5973401671)) (node (lf 8389566565) (lf 1130512369261789222) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477269) (lf 1035926877187244037) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021045) (lf 810743596075876398) (lf 139100906021045) (lf 139100906021045)) (node (lf 745551) (lf 9150548943038434689100) (lf 745551) (lf 745551)) (node (lf 3260675) (lf 6936642381429482881036) (lf 3260675) (lf 3260675))) (node (node (lf 3825606697) (lf 1135019265209892940) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 9150611976940543574062) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608659657) (lf 9298167937122211463254) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408183) (lf 14765113358) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p34413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e8249ac74b0d62185c329864724e2153c25a854524d24704027804d00a20a0c7358e6f1d3a39a4750825f08ea24d2737c04d1d363bfc7374e9b9cd63a6c77fc50914113a6e02886470ca601341418f0f24ea3c7a504ca090afe291a735c051009a013c7358e9b1dfe142423a8a08a4e3490c25792710c8e013432980510506013c7958f1b1d5e39dc7859275861e097c496527381ee04ba938c0930a9649be93785750afa15fc6cf526fa4de36a42c08df0a4df15dc2bc8d9ca4db20243f7526ba4a2383a8ecc19d0f2747643c952698a9e499e2628092a4cb0adc15c8c16900322cc40052638e0e228e45988a30da51fe645f87f8a4c31e7442ec8ab10b9497e3e38799916e1e6292ec19f24b7217492cc8ab0f9548b692c922d1bf149662be85811b61495e91a8814a4ab03a48e0525391721e4a928c57d1bfd493e1c78391173d4936323924b85561ad2924c6df0c8e1b5c30a86b3248f10943a652458f2622e43d952438ace3db26d0c57d0afe368253fc84f09e929ee53d8a7f012549063ea8788a47f20443ff523d8a821e36039878d10bd211e423878aa4772174423c8ab108d48e60758092a46f0574049522d8afe369a464c2b1055e024a292c8c90a4a30a242bc8b310ad2326464867718f947e60788092a357058c8d551f390422062464d22d1176232c46491f30cda31e433f91f89007200c91ac89d111147be1c791eea467232440792318ef21b2c1a651f9a3f21de2917d193117548b632c875f0dfe19cc639518f8eb6463a438c8bf10e148ae1ef85cea31f463c1af476f8cd21dba245c4af0915461621180928ee31d6c3b887730dba46123dec8b70f7948a63e692278f1a01ca912c7cb101322ac404480d90de2032910c5d70c3d482633586b2a3fb1a5435c4891912218e2625c70118951e063c088bca3eb1d6c116839506c5478e16182c50872195a439c0cd0919218e46588628f071e0c439518980e6478c195455586360a2c1d245518aa2023c2aa4c3d86f615aa60ac75b2411149611385248fcf47a43f349898726487a292c39713121d6c8fe451f8a4a1b8c28f4b898d1a1c9c1c98778931326244c282c3058a2e249118c3c971330f48c486f12442315c60a82c505861b941cb8989130a05b40188c6307e215d48e8852718d6061c912849109122e248fa86970b1e0e4c63b910983ae44228c4c3970eb64622912c2c30d3647ec2488289040e0fdc0f45223887a10ec01852218afa318a90fc75f2402487639186850ef1174e2cf85d2a437169c34b83f70e66178a90cc43521a5485e10582050b8522362d385ab03cd1e163c2888d0c711d9e3b392158c7222ec465888ca427169436e9167236a082c2e1486b8f0621aa432c8bf10c910e621c8437006148461c0867704a1483e2f385d0a41b221c467520b8b5216ac0185209872e0d9a903c8c3107f227441f52058aca19d43b952038d4e47fe45e88bf112d473e30d8894a1a719e48e750478cfe1de27ded0d3208e05f47de51fb819a08b41cd8284a3eb47d48fd8b89072630528fdc69b187b47ec61e51f9871e30528fac63b0c8a47d4105820523f231f48ff91f30cf6192c86c83690ef21d8c900d1e9119147fe37a86ff0b8631ca8fec37906bd47e68fa864b0c7647e28fdc57f18c51fa63f488879166221a8fcc38721b147d663191f517121a6c2bf8c3ca3ef0e1c8d351f584b6318c4c4857f187a1a5c0f551f38e4e30528f8c63910d2227444851ef85720d328f6c21d05720d528f5c86323d3232c45d47eb913a1faa8f3c05103ca1a648da51e5865201cc8f1c80b0f1b224c3c651e187660fea182c041040a06bc0e742fb85f61b7418251df80a2081c13681e4a3bb051c07c81150342476e3d391d991721f228ebc0db0339040e08181010de5475615e835ea3a700fc3878126a3a31b94378851ca38700fc0ac8092a1c7175c20e91c2a1bb169c2ec8656a1b3081c1028250a1af474486c840b21c5435686a84050806435a86ad0dd081643528e8c413081e435a8e7c75b044e195a8e6c697239710d432b51c380a2470a8e4c0510412024a08fc0ff023d471e0ff8326a38b03fc0ac811ea38707a401783fca383014c20e8092a37f43ac35190e4a37b00f48ddc0ff05e2047a8dcc0bb0cf209423eac8b90fa946ce02891b2a36b08148da51b7801e00040df51b580a206bc0f451b383d2007c04951b180a2081c0f540078022001c000807307c21e1c416c8b7105946be25d8092a35b1e1445d8766a3570d4c368c6d10ac546a6113825704a20d9404f80ed0175469e3ac866f0e221dba8d2c3370672024a8d1c42701254686380872509aa467e8cf876711761e14407889f069a18d4369519f8c4e18ac369834d233b228c4598812a3370e5c8c5519981fa04928cbc0870aa538662ba8e18a32b1a6c24851939196203a8c8c2b90e4e0d54266d1750ef1131e263808b0999463e36e876ea31b0fc4018518b8eb6089c8c4c37906c5461e33b838704a94616321835ea30719d42b45181857a0c0a8bfc19104e2063a8bec5a50b8145ee19882fea2f310843a651778eb21dc28bac8cd102322fc4085173856e0d328b8c7590edd45be3158760a2db108c310516b84a20e8417e48458f3222dc422516985720d4a8b3c2c303d145961d984170e1a0f5230dc8cb1191186630c80910c35) (ReplayFast.packedGroup 6 0x46601b8118817f011405f40c3808a030a0edc04903b5077602481dc83b301240ec411b806e046a0e2c0390389045e01b811687c7012c1f143e580960f921f0c04b07c10f9e02583e68ba3167c2e8483b917e20ea43cc8bf10f11e3e465878e90eb232c441401991260062413c893104d1f8e44987e28faf224c3eb47f191261fc23cfc8930f3d212644988489067224c41948319156222a3f0c8ab0fc11ed645587b48f5322ac3d44821915620c23fec8210ff91f1641087c490ab21d442a484190ea2102448c89d112121ee44e889a90df22cc45847fb91661fea428c8b310a120ae459887a903f207c4154861903e2182426c81f109920de40f88368fe721bc3f947e590de1f923ecc86f0fb11df645c877c904b22e4412481b9172206a3bdc8b70ef51f7645b87dc8da722a4369488f914e1b4a3c8c8a50da51e3e44f86d28c73223c31c40738f2201ca3c4c78f00e51e1e3c480728eff1e1c03940198efe00623bec77d00314b0e1e286630e0a11240578257037616da907c67d0b3e483a2d9c59d0b6516d62ce85b48b6f16742db447980a611e2156c66d05594aae2d492aaa4b3169c92c529f895e4a7a940c66b2501194e3ac86528edf1d643b751e7840a479a90bc5a5242d478602991e0a423089c90851fb8d3647ea902c759240947563ad91d4a38b00fc8e250e38416438a08fc03f023d46f60ac91bc83cb01440f241e780a2079a0f4c05103d107b602881ec87fb014c1fe43fb80a60fea1fcc05307f10ffe02983fe83d701440f5516780a2459a1b3c75b06cd02ee01e80ba837316ac0dc43bd8b520ef2092c03f0249048601f8120819f013406745e38b4e178a8ccc03f233104ee027813a824700fc0914127807e049a2e1c5a50b85171e2d285c68bc3169c2f045df8b4e177a2eec5a70bb9073e02081ce87a7010c1e943d180860f421ebc04307ad0f5602183d487b3010c1ec435f8eb60d7a1b0c75b06c10d8e3ad836286cb1d6c1b245c58b4a17122e4c5a50b911dd63ac87748ee71d643b9476d8eb21db249ac667126949fe336927e911b0144446516580864592960c6610dfe487a3bdc77b00314afe327823304621bcc95ec4e109c600c22a0c14b0076150295dc6850ba14ae611180eb01de0a0c8da825288f311e41dc83faa56f1b64370874ca56b01340288282a5671c34305874ca563014c28f42ad855a496a6d3d2b10af215dc6d352b19b7216046ff45c18e1a45e42e04757a08a1d5a957d09302e63eba956c7310a421b6c3a850d18d1a1a1460150458af215d46d847579b7215fc70747558eaa1b543ab4fbb9f7641140be90d0a557106c21083bc927f153449f52a782e205f47c852a58a9e166294fc693086a123294dc54b0a3d4a0634984af0d71496e34984b90d71492e19882fa80eb49fc03a48199032208494048bd8c3621da03ac03f0082495c03a46898b3e1a2439592a680eb492c94d8043126a4a8c03a892912f6259433086ff043a222203ad24b254601d2444c391253d01d694d8043126a01d44a589d10556496c1c8868d246617948b98a8b102a167c391889d111217440eb89a480eb1c0c94d803d00ea007c02080830cc222f40f2928f254a24bc4a882ab04a60e3c342821b23594a961c980750106007c0f2928f254922f6955892a90e3163443888bca5574a6c955839113214aae3308703007a010434682ab04a6086c8d6929b13214aa610d880ea54b4a6c01e80410556094c10d868d0cc21c0c8d692a4a54f075c2e852a5a43e2752951c03d00820da4950c2ab04b14a7e34691aca53b1b6c2888750a537010401e9294a5331fa413252978dfe19843b0528f8b4e4a3a94ac2ab044e094a949d0f520820b5489452918d2612d42475173843a45ca947c6010e5e496211bc2370cad4a360e8828b04c94a2e80f8f9f02ee421a944c693096a1ae2919c60123d31a4435a51ad8ec2420e8f49232908722744214f979f1e3e5c0bb90829f1f05c40be8f8e901f0d348d6880e8a8313b42a052878a1e1bca942c2c70de54a0e10e838d06994a0646a921ca497492c93fc03d00820a6c1118252a4fb1fdc16d524b92ba00fc020924b131a495e198838305f5492e925860115421a242f28043126a2a542ce803d00820aac12982590436089c1b489e7056e26cc39581d7071a174492b834ca4f7192c35c519da33a1b4a93cc1f11e0d49de135827106cd39be0398e6f016949d634984b50d6549c60898924a4b700f402086b50c96094a925d24b007a010432582ab04a5496634885dea49b1cc4924c5450e993d6634a82a30d6924d62d2870d0c161702329c935007a010492686531eb21ac4129487d913a21f27acc6471eb1030602280c0a4871f340d252418d0a173a7b3c1a51092224c3e6478b91561e2c03947d1909a067c40f87d0908f211c03949358c8e24d47acc2ab0d713c7e0399241037d3c3e43d88b311813c2e0aa80929dff14540ca4eaf834a496c29f4e6990b21ec645b87b0927f153c04948a1917e22843694935a49a492473486df0dae24d43a886b1127e4692750c19f1d3b49643da493f9ece3c6c37486df0ca6191c027804d00a2014c7578e771e160a0c7ac852304be140c49f45418a82045c74dc85b0f4f22e43d34541881a1502737d2530f1139ae3e581a6926b24d4734c4c50982490a3d0c7f310de)) (q (ReplayFast.packedGroup 6 0x3540ce544585aa06faa21c1550e921d0ca20c13b287f042408386f2a87b10d434d94188f4720dc3d1422b8456078ca1dc6990501192607b811888d318ec324846288c311a4320846088bf117c22886568fa3038c3e884a2a8730454193880d0f5950de2e681daa86b0554104833aa3970f541e88671239550ce3d8812ca863190c32a8464a85f00ac013816ea85b1abc3558656a85705f408b542981f205c408b54178e9610a430f85c90e96505c333861ea84f163c35c481f8e2a1722247c8370f751226244848e8f2f0f1c40f8796a84b03c42685423810e1562a10c45909a1507e07784cea83b04b400981d8a83718ec3248464a83319e49bc54178e961882a0ad3af0242156c3878102a407197490154138b124482a08c4090f15503e320865504a1503633b87130ee9502e227845b0cad50260fd8039008e050c9134131829603dc2818130a80f11fc0675405a46a1e42a01c10b0de5500607b8116a7ff06cc0e753fd8b1e154a102c20503c94fee08a800d01614fe628a813aa7ef13ec2a953f581fe04829f9c74b06754fc62a2813aa7df027c05d53ed8fba1f4a9f5c7d90f594fa61d991b90bfa0f529f3d2530f354f9608a93a9025d4f8e3ec87b88f7f03ec0b4812f0f6a1efa918c61b232648c29f0d3df112220544689230a7bf1b1c36793dd8ef245d68ba834ca7b7028407780baa7b34af49dd851d231b04e48c653d7841a073a901d2030ebd4e9e91193a6a7ab05049e180fb0f3a4f4e3da812ea30b010c8c253d190de1cf29e7c57517b94f3637c871b0e7a22d4456887d0c3616c49e5c6250ef14f263c788aca78f03ec09653c581ae035485d53c381320302253c0e301b23f62250c4a100d6129a9e0c4111eb94efe7a88f030b9a3d829ded2e90ec54eee95e8520a6131c0c98453b98e464874906889ea76f1b943788520a76b087413351b9882e46e29d9c86f119d4ec60d581bea75f056c09353ada4021d929d5c11527531e9c3d953a78d2e195a9d2c3bd00614e8e15a93a182260b729cfc6f70ec54dde3319376a73b10bc224539b8d1a2fd29ccc70b0e994e5e33b838122e14e5633b9393870e45c29c8c1bb0b654e3e34b873307ee17729c6c4290c454e2e15a88a2a7130db48b9538786f24cb29c2c7010ec54e0e3899170a7031c74451537f8e260e148b8537d8c561d929bdc22305094de61118656a6ef0f142db5375839a0c0a9b9c2bd257e47529b8d2230cad4b4e38a92d2a6df095c22e85c8a6db15149b0536b895a4da621a93218d2e4c829b3c6710e2a45f2989c70d26254d96397935ea69f0e549a75363872a0a5c1d453618e624d7a97ec70325f945ae3b1875f269a0da432c866118c2384c15e82270e2a07348b5835ea6bf1c3c1988750a6bb07342e1535ba41a1a229acc7330bbd200e4018314a6af167c39588a2a6ab0b0c0f2535384660d8a9a8c5e50bbd4d3e116931ca69b0dc43818762a6971bdc3808deaa6931e3c45d5229a45206729a3c091011a156a8bdc70f22f54d1632a8254a687136426b8dc2a6830ae41a7533fa67e31ec1b58d62a67f0dc41b78c26a67b08240f5526d864e49b414a533b810e134299cc2bd05fd4cde0e693358ce61722999c0870ab54cc6314875ea65f1a6c32b532d844e0d7a995c2bd0de5211e2d286f2894b211c2525329919a4c9e3c0875ea64b198437f875ea647089c98e53138e5e4c4a990c3f7090d4c7e34b86db0daa0fdc2ee87450a394c761bb91d4a63717f43a65319876e0f4298bc39525b54c56198874ea62717f4983c5dd0bc218ec34c9217260e0792988c5e5261f14a439d530da4021d82985c6990bb94c26089837109ee1d8442a88c4a60f06bc2e1530587660fe2965c56525954c0e1058622a6031534303874ca5ff082c0f252fd86e21d8297dc70125414be61e3881f00e54bde33787110ed94bd620d841d0e994bce39d92f190ea22b2977d0e721c2140c83345c18c2217021e7c671079e45f2976c3690ec14bae18d82fca59b19bc96652e98f0222ba3b3c42d0ecd4b9e25b8598a5cb085c30e52e38df217a439e52e1850a0a1c11581e8a5bf1fcc3c452dd82b2048a96dc22d06bd4b6687590e70e724322149c7890fe60a4a96bc5e923bb198c8ee52d5895a15942cb52d3839a0bf2968d1eb0ec14b3e09887b10efd4b36388917ca59719d43b652c9895a10d424352c785420a7404952c58b624aee278885510fd4ae62b4876ca54319943af5295843a4a5294ec37b234d4a561b7876124ef48bc1a852738cea45c23b3c21d06de1d9a934c2150c39490615482a5012548ae37d85310e75484e3c491ed8fe60a528f2c665243d47761e285b0a377085431044898c9212228dcc3b307f946ae0a691e4a3531dec3bf51918a5a1cea737c0351cdd3e3e3ad91a885330a6495c48cb898649a245fc42f235522e60b891dc916f00f48dc45c18b4a1702394c729245522ce1c791909163167c95d48ab8dc64a72454c75b24ed229e0bf8f8e914b011c939489f8b3e490244ec66d2541226e336929491270144909488b871a47b2441c159237516c62ce85b0822b00dc08a45cf8b3e173a0e0c0390381070e01c81c2837f00e40df43c980760f221e3c03b078d0f2e01d83ca816300d405840b3806a02ca05ac035016904c60238130825f011c0974133808e04ca096c0470259) (ReplayFast.packedGroup 6 0x15602d80491fca012c7fc805521c640042ed8ffd12fa023c048841702763fdc015810501fa07a47eb8fcf0bb213b451c8a1d0e7214bc7f79435059222e47ef497d8bb63ff40258ff900923f94871900112fa04ec0a981551f9e3fbc3aa873914722974276852b1fee3ffc54183b307a2114c2cc497d80b6012c7fc802d005603f41fe8fcf0bb216fc38a83d51fee13b451c8a2d0e7216bc7f782f31fc116fe02d80491fca50d47f787391472261c27682d51fee3f842df83d48bb3012c7fc80491fca176436a870f22ca1c34a648ff71fc213b42d78a2c8bb7012c7fc80491fca438c800805b02ae106c09d855701fa1c3c8b287490e1a3f3c7fb8fef060a3f8416a85af12f9016e0248fe500963fe473b8e7500b6055c28a841b027600b4a1f85db07f9016e7ef80491fca012c7fc8e771cea016c28c851b0de606dc52781e903da081c10494d187320eaa527c04b1ff239d473b851b0a321bcc27d8ffd0b0e01247f2800900ae01642eb94cb2002293c39c8fef286a0b2417182e71fe23f3c0d2817f1d5f1f243d38114949f015c02c805d1d5d20c642e85f880b73ff40248fe500963fe452785cb0bae176ca65805b200117e63e581a480b739d473b943f0b0e01247f2804b1ff2015c02c805d00b653447f78739147204ec04781531f9e069427687cb1fee20c41d985f90b5a0f52a68c155286a04ec16081090de5293e7fe80491fca012c7fc91b91fee53448da90e31fc2171c80085af145a293c2968a90a9a3438ca6881550ea9534609d90e300561d54a67c20903d1533607e81530275532e2eb85db0e9953260e783050422177aa63c6e50dba45f41d9930684630b0c118835ea5ff178c97f85dca98b1724108917ca98719c41e685c8a98319e412b54bf82b6047aa36c6f928d952e607680f108c5211e4238abb28ff15f455e5465a34a024c30b8754958b0f14a4c4847a8ca2afc4238ac528fe2adca5c84b50d2623843358435253e4a0493a8487042a03a4a5191c0a973519455f8847158a51fc55b84b5297252f62b78596a9771c9c3bc5321886a12bc99054b98ee2519455f54b78e664dcaa5ac70b272d52ae34886010d654e0e1bf93828d7b232435dc6bd0c761aeaa43c66b097a1aca394c59f0e5151f6385876ea6ab1d7c974873aa63f0ad4396878ea61f173c39d83db0a52147295fd4ab0d49492643a88ba9587230c43d86a4908f2af4a328abf0ee22b2432e94870ebe4c3ca328abf1186230445d92350c3615f455d884709a61b8c95f8ac30e464874a5a85e50bd6492456352bf8eb619fca328abf0ee22b2445d861b0afa2aec42386e311c6238498786f1257e134c98f88c310c621ec32e938f0bca1a9424993210856158c0b08ab106ce1c9ca3e48478afa2aec98f930f0eb6211c56185a707ee4e3c34b87330bc61bcc1059354908f2ae426b88bb0c3615f455d88c3246a230498794870eb6167c391921d11460acca5a85eb0bce2b1c5608731108d529e1fb87330a39518e2f586a49cd71e2c735531fa8fe2ada987d46315721b6c36a9465157e1dc4564865d0cfe521c3af88c3118222ec91a886f0c361de455e857d09ae15fc55d8ab7294e52d4561931f07ee2b1c987851ca96b521c2cf88b111460c4455854a78bca4e3c56185eb0bce2b1c3868ac0a91f17bc39d51cd8b4e4732a35c8cf10de1cea7c7c77115912ad6a35873a955f4bc42e74771870e4e543858ac70e262abc55c87111582481455a83c5294e2acc3b894a715664e543888ac115720e1c9028ab5078a198c3858ac70e3616743898aaf0dba521c3b48abd09ae3e3c2db8877291e1e3a7c7c8e103763e3a3b8c7730ee219a41c58ac50bde2ac418f93cca94f52cc9ca8713155e0adc3888ac115720e1c9028ab5078a198c3858ac70e361674a438769157a135c217878f10ee16c42f794a7158952ce1c386770ee552c63bc8631069952be3fd886f11460b74274873ea95b1cf4a55c86f1131139608684e4a9531ccc2ee54a78bca521c2ce8663078a17a43c88ac3107e1a4422184930d65529634886b2a947151c2cc54a191221e42a4fd3b30ef1527698c83d107661472a4dc87d10d152662d88443292f210443f517987b2108c8bc42cd859a1e3aa4ac2b50f1d523e15a8ab0a90f521c56087051571521ea478ac90cde521c55c54938bfa1d4aa48c3bf0885523e3808ab8a91b0c6c2948750a91719fc32f849f0d49522633a937ea90f1c249bf8aaea90b179414586a6a907485c0d781e4a8ab19fc38d85ef28aa1de2a40c25104ae0aa405d547f8afe2af2a3ec38b0ef14bae46888cf10fa21bc2d9873d03764baaa39c65d28e61d943af836f0e022e92a3dc6e505f951e632e8764a8cf519c46854738cba51cc1b48764a8ef0af48c082fd02b20482a39c65d0ebe4d343808b7f044e51caa3ac1cd0ce60942a39c39723a951c643c8896a7a34f44467546f8bde16cca35873ca8db17bc2d8546b90f222ba9c8c87d272151a630d8778a8cf21ec35354658aea2af2a31c7271561518632e875ea8bf1c0c1b68760a8bb1974381875ea8b715d45d4535d8ce64d72a2ccba528af0e3c5c753738eb64dcaa2ad1cf0d49514e380875e9c33386471654518c2e01d4049544f898e13440758490a89b133c30083fea897041c08494498e8a1d0437941358056009409a93baa88f))) (q (q (ReplayFast.packedGroup 6 0x102c1d8846f2ae5500609f9400ab83489c42f853e876b0f44acb83b5090d500e0869402ab7f025406980b2802f005c0e055bd87625632addc46f2b1956e6a0580baab6f00ec2059226a9eb53d405955b58b160692ad9c41b0125554e04c9552aacf05cc01a80e30282559a74dc04b1cd514f621f84a2822f045c74d853cab63115405d550f8f9a067aa15c0ef2a1d09660b8819e849f093c3218258878302540be806b24a61e9c05983c1285556be24783e4ab5b16f430f55ab82fa4fee0d393fb0f914fce0ae93f2ab53175c0f44eaf9d5e067aad3d4ed2b4b3a740d255a382ee563aad0c42307a9567e20e83fcab3b01740e7559b88ba02eaaccc15d0e9610a42ab54f3a9e606728edc11523b60672acbc3b3082e0f42acac4550991564e2108552ab23037c22080b2ab1f025c059558d880a0f82750c1411d4204baac5c2170125562609695878652561640687b8ab0719042485581812a034c060557f8c1655f633386b4a44b06749128328aaf70354914557988360fe2abbc105027555d604e80e7017555ce28483e0aae303f402d556f8816128a45bc09f116d55b607f953ca823012ca08556b803a008c049401b8036008404942f382060482172c2f305ca1bcaab4c40508de128a9fdd25327f5559e0239228aacb003405951d38246474c081556388ba0f42ab0c7310e5e0ff297cc04b07624be2aafc2e5039d557610b861e85eb048c17382f50de5556e25b893eaab31a5c2ef555785da4b72a14c1472851028e17691c4814302840518656aaab11cc060555388e20302aa8cb0515b20db45b6554f876217341f1554d88f6120432b540d8dee1d821c4c3892819552e333927484e7120c242865684d709ac1398656aa93140c097554781f20b5408a5545811a023c2eb8620a4f307d493c45bb8b760c123c4c789101a0c9aaa1c08b01120f5401781ceaa83050407d8ea1025954fe01480ceaa7b056c09051978116465aa9dc1f10356070a002c833244e00141f04a7d81c229f2a9cc19f23b6045a8d1c0f1234554de01d840d244d54d620f845307a13de617a9000914f229c7bc81751efd54ce3898711039d4e4e33b86d927253ae675c818102ea392aa98c64f0b4a16aca9380bb011203b40e78250aa5f16cc43c8884aa5b161c7b0552b814a482a548ca9116b94f5606a93d4aa4f193ca93552981aa39c2a93c2572a2a0952a92ce7b02963b526eec5eb1bb9548e22080df016954861698149022953f609f80f7025949e618583269b1b169c6c694fd078a36446c7c5e71b1d36362f785e91b1a0f146f24c738b4a169c6378c730bd631c278fcf1f24f23bc2a8fc2d7276154760a781471d0d3ae675c81731ca9546e020803d04ad546606d9517812e02c2a8ac5a50b564f5aa89c15b0ab553de0a980fd024131dea7b8c76aa2303ac04e950f88b202ea78fc1fd03ee3b8a740c1ab1e3d39e6740817f02ea39e2740ce8102e23ae208dc11b0f0d543606d80e31cb54fee3d393fa82371e9c08d550b88ba0f5a78acf151caa05f47404f1582fe3c52a84c02100ee02ea178c2f11439541e7ae858b1ec1541604e80cea1b343640f44f158302391a77bcef71e2a07cc7834ef7840207dc77b55038b12161c7ad55018f6e04baa7fc17101f21502923d2471edd515632d9454a48f16942d39246a9fb16942d38deb1bcf37842f38de6a9f704bc734853aa9cb03fc0925247a48e5394a7cc5eb0bde2d9aa7bc5e718f153d63c9819ea9e750cc3e34a1d8b4a16ac50e54f1a9e238942f78e2ca9e317a42f58e26a9df464c3fb54ed828204baa75c04b008e3a7aa74c6e10dda1482a73cf6f1eca1ce479454e58b4a169ca71cb6f0bd22da2a70c0c70919537e1a994dd8c6e158a962c663078a4b12a6dcf4d09da3d92a6cc5a50b520f52a6bc25f0525535692980b0a9a723844718092a8433d947af858b1dbd4fe6229935d883e0f4a97ac2a7042e1ad24c3c03f130d4b7e7788e8f05aa3c9a923c5a50b4e48865b58b750bce2dc2800c159024d3ff620f80ef08aa13427ebc811069d39de2d285a700fa01ec30e4819872220648b94e5f9cbe05f47454a9196be179c5b04a8381de508253ec78b0bf1297696f8290949f03bc2644a398dc21b642139246945b1b8436c92f4943b083c0e7498781fe027c905497d8b4a169c047808d0c3925b6732817d1d21209e07884ce8f1b1c443ba47478cfe1c6c3bc45d98e2a4d722dfc57d0aea34c22dccd2f0aee34f2004c04700123f521e5c78d0a750f1e3c4880d238d0be631d8643050904660db82c680bb19cc8be405b82ae4fe202cc02d027501560ab85150017106c2ab400980b6012c7fc80550a2a3ff42ec82f91f9e00247fb91650766176c38a85b90b7e4002004c2f91f9e012c7fc80550a2a3ff427d805b00923f94276800912da002c1e585ad060a3f842d782d520023fbc3a394348017161c7ef400989da13ec005800900b20174164871302321eac3d7882710c20f1c29d843f0b0615c47ff42f98bb2012c7fc80550a2a3ff402d80491fca466417c82f50e1e1c547f08fef0bb63fdc4be9001041648824bec7390b5e2a422edc3b307a917660258ff900aa14547fe84fb00b601247f283ef083a106420b91b520023fec7fb8fe10b0a16bc1e584ed1f9e466438a859914f90f2e005805900ba14ec1e5882710bd) (ReplayFast.packedGroup 6 0xedcb46c42307a15a2e21a8464a6eb1c549ba5671878a59c29c5c72127155a262168448a3e347c4b3a5687a07a3edc0be90ccad0b060c866568382b24fd2b40c227057a0df41b2567f96ee2de42f58b72acfb17ac353567b8bde3902b3ac4d72ce959e6089903c9f63425c86281731f6159de43e883f258551be32d946eaceb10bc2b15673814202eaa40d481013e095ab38c65b0bde51b4a3886a6acdf1e3c43b549b886a21ca2d8c7050cb617bc26b83c5085e16c4a4d8562acdb1cbc2ef56478736591ab35c073109a128ab34c70d0bfa4c4c2e185c7082e0ecc33883d0accf1c7c296873ea05f42f48178171212159960ad8122acc7014c1fa8030955f2abc39e566190ea2252b2fc2552aea09fab2ec4d70ac5596e12a957526f55966027804d0329595eacb917d083a5956a62862122f94bc638e867d0bd61744978873caca722bcb28c4d7114145b62e1916d0b91593e066819290e71a6c439564d845a0e6c1b3564b8e264e52afec5652bf94e462f786f90cb6519c3a3828b11a24e441285649855619b435c528d8d221adc9469258a8f71b54a3d5647845a4752b22c0c70911590e34a829b0cda1ad412885e52c8306ecb1d563f8c621de2b1ec71b0e4e32f2b1dc6610dfe16cab1cc129031d46be25f91aeac6f519c3a3828d051e2344b1b87eb0092011413456378e8e234443e946d119e21bca3385ef0e3658cc39d81512a6e202c8e356358cda089c12856338bde4f469e88746a533075c94c961aa8cf19fc32d87470bde519ab18cd29167a058c6e6480383ae200cb17c5e90d1158b6111866d0cad58ae20e83f8ac531c1c2f79614a7af19e4a6093d704a9589e331865b1ae51b46346821d0722224440a88690da20d52b12c3a9074e0a2c18d94ada95a1a9a8c7c677044e463ab11c5ef2c4154be32d85e72a5e586ab10c3932c2a587e9d98746a61b4c343bc52678986499ab0ed45f245e4e22b0dc5e70d1158661cc83a8ac2f0a5c1558bd69bbb17bc6ee5615863e1c8439e54518c2a51429d3c5a7274d583e32e960eac1b1974b06536f8ce24dbaa9cc6dd270d5136212944c8783051c1e05483828e54e208bc14b022d4be620192f885eb056417a400580960012a1cc1492871510e2d39442899b1c9c2664ea18e2a520a2dfc0fb1d4109660a082588b7316fc2dc55318c7a54c209ac0810269511e0a69446a82f085ca0b53df8c5a4f7a45cc037117152ee33f94baaa8f0524aa3555381b2554aaaac0d92aa9553e207954eaa930514aa4551f83e2547a97ac66d25e950de0fb9436a88b07eca2253e988464fa2980c72f26014d8e1bc9362a5c71c7497156058842155aaeec1572c0956b610895acab53109caee555f841e557a9f9c21727e5558e10595a8aa4f1084ab153b183e24ec2a36c65b28d9546631e95268e5305cca8c46878d0e1ca29e2c0d92789129e07284a691631c8c45848a5827e229244fc723113d220e01f88829567211c5594009808a00222edc4170bb554160739504ac271084a6c53378e2a4cda982c417260911e620c84788ca718fc32951e7835e479a8f0c41723c1584634d80cd051113361c784cd23dd583e99494baabb70b04aed560da61a52eaa41c1cd266e1174a6051e3a3e6231c3b143cf8c1a0f3a449d4831bb619746eb82ab1126478c691960b2c1a583c5128727196d583e1c5839117a61a541118280ac1b0ae465b560b86de2cda8f1d4831bb619746eb86651ada478c6e985a50eb6089ca778d990afe371aa41d1e323ee374a8f1c6631ada196c6eb8dc705564a042bf8d989127224c6ed91e31ba6196cb078dd6a3c7224c8fb8dda9127224c65b4a258c4a18ac9ee48938cc2374c32e8dd70cb2224cb068dd90c161c34afa8f592905224e32c8a27144a0e4c1c78bd31a46582c3ad822d0dde224c6ed865d0cca375c6b6869523c5224e0db82c50de21b74116875b0cb2289c512837b0eea1dbc8fa8dd702da196c01885691ba60f3421b889321ba0ef2b06ccb70e4e1894b068778ac1f19649bf82ab070e1dcc8d38dd3060a198c44e95e51ada116435c560d83a232dc46888cf246a2004b068c45056a0c7c18a560d83a21894b068ddb0cba19846eb8dd30bb217942fd85d11ba9583632c937eac170e2c1c793871a455826214855aac0f33d46b1838d180d48de1099236ac0b145c09d560391421ffc18a4f7982b23de2b00c41101ca1dfaaffc4250aad57f633a8774ab5b108cad64f799ef20bcaafdc7330bc157e602381450f1557de0fb85af03560702afac70d0b8557ce23980c2abe31a4c35b8641091957be2a2851eabdb19b435b484581a6025423985892aaa211425155eb8c96195424855e98f26475aa26c0870a965132af3c0ef08b24fbaaf2c63b0c960942af1c2952bc31fc43e651a3842a468aaefc0ad0156195aaeec6b1237556c607795b0abb70afc0184205835e0812aecc3b32a69575e07584c8a9df1a4c21a866b0cad48fea7782dc86330ae418c923f06994cae3ad932aabab0afc1609222aba710b422155d18e164b2aae7d2fd056a4d22455c51f0e6222ac28e55cd8b52169c37686e10a3a572e20c83fa8bf303542fc54238f321ec4060800d02590a1e045942284ff0a1c325827e84cf1a0c133478d8cde1e32ae4c8c310fa16daae3c36b069d571610e88b2ab871b8c36d874caae7)) (q (ReplayFast.packedGroup 6 0xc7c39086fb292a580c43b81d12e8249620d1d71b242a1bec1c78ce3199e135c1c8857f172a15f43bb8ca72f62330c06688c3118222ecbd9887b10c633749c0834b2cba59d4314842b192e21cc257849328c6337a0d0c1a100ce068abd8d75115d95c6632e875f1186230491a886f2f6148262579208a42b16e4643971b07262eac6a887210df634f4b8c84d70eee0334bd98d4b0b3e48546a6865d0bd61d7c460886f26ae5ed6183873ca42b1a6c151929f050a340410d842f0cca485495057b38d364e3c1fb91952bd6122421a8285084e0a8ca1257b1ad860c2c2e857af826e5822baec36f2eba5d42bd6c36f2da55b8e6a8934d2dfe5b8c61157ab9eb25ea613f820b25c14c9e99388aeaedb199cbb657a78cfe583abd2c22328e95e8e34986b8af43058ca6ed4dd06a95e7e69e82b9199d5e763ab857d264237fa273c6fb0bde139a55ac5ef156a51b28ead4e5024a0b141b0437f86fe47543219382af371794b0a5799ad321a2296bc6fb25ad1fa63f48268af2f082c0f5579583ae17421a3c34711215e4e45088a3119a23049e557918bd6173ababc5e52ead5e3e1559280af1b169c30c8f6eaf174104a72909cadb31354b6c5789856e0b82bc3c31b07555e161c88746a3fb0a8c8fe471f8e3e5e02bc1c2b70e364f761c8868d043a4f72bc0c6fb09aa14b43c78a7eaeff17bc32d871b0df62344467977710fa21bc2d982cb0e795df6424880aaef717bc38d86fb0e8e58cca33945511a2233cbbb81ff01ca21f443782b728da5acc39d840d02a20c9c2bf880b2ef3212425157778bde167438d86fb11a2233c43e886f09ce228abbac0cd0d3621cc32a8284aee7167c34294a0aee319a43b9576f81c25692bb6c5fb0d695b5621896d4aed70aac1d4473789ae044c37d82b702c60dac39b85630c6e18cc8ce8352aed303340ca57679d3a04cabb2c64b04a95d8e3368252a7974f2c3af5761acc65d7e1e683bc864b1bec29a83250e7d5d7645d861b232652c2badc5e911614c469c79311294d5d663368254aeaf2c9c9c78b5e8ba71a142e95755a9ca40f2998c8650f024cc4b2e575387225ccab3cc3712cf149de93b87629c4b0adc10e8352911f17bc71243c783fe0f1a39bc2b70df6219c436886b10a21fec8f984f505ba0d4c39b8635111d5d461b78762ae9f17acb6185550d4d478e1b691e2ae9b196c448574b8446590aba4c041007e0c0aba3c3f70e661a5c97f5745a95e2302ba1c8632d2b0584b3a52c3907e21f42ce86632d2a4b0aba0c5e50bf647746a448bd8e8e22f4b59573f8bf64e3ab9ec0cd04fd5cee82b915f09da454ab9ccc2318b60ae4b9bc4d72e4d5cd60e695e4ae671a343bc573191765cbe30d8746ae5b19fc32e930ca8d351a445d572b96ca5ca69928b5cae4b204cb925727a7be1b4c45191f32e4b233ca585723a43a5a6c46653df8c6a4f7ab90d65111995c7e33f930cae3b06540c880a5019d5c6e2b59146a3c7478c8b957199a7a5c5e2bf8d12ae2b450489c84ed208158b634a962cae2710842ad5711883a147a507c57f141d5c3e0898b02ae1b044c899900120ad5c2e874905702fa3f2ab84cc6d2716338ab83cc232716321ab82c4af2e0710d423157018cca3602b7fcd51264a3522b7ec4d710ca1e04b3a8563266236129d5c0f7027e4eaaaefd5df2d593e360c18f8cadf7598c97f56a9ac1210a4b5456538df6308c6a48c872c520ad42ce87212ca552563909494a6f319dc9c99378adf310841ec56f789261222b5cd6b9025d5bd6388866f0b915bce29886fb2d6617bcb77887d0d9222d439d565f89ae597ab78c04300821722b77c6fb078a4aecb5956ed8bca4e3ab4bc4d52d2d3abe0b88eaeadd706bc12956e983a249629c0c59f27015b6629691912db213c2b57c1cd103e5abc9ba56e78ec65b963fe88c6adc717ec2ec56e184820beab4ec8bb10c659d426b88c110a2230c41f969d27395b4e15c87012da55b7e20a95c0ada71354b6956dd8b5e0f229f8c54f27e15b6e209878aadb317941df917cadaf1034ae0549b895a526a3b3c72f0bb91a3e332868f0ecd5b563478890ada71cb48cf44e78e76139ca3656b5a326218c26b81632d691f8e02880530bc507660ec87e30f6d59f633e967cada302440f354af8e420ad4a5745d18cfa17ac38e85d0ad9f21f4b5956cd8ce61712b65c0c12d93497c0cf54f5812e036c0b994f4ad8f19c48be53aba75604b2757c0f9028e3abab62c037007613dab61c5eb0e3a1cf2b60cba3174e4e3c5d756bf82060492942c02d005e4a12b5ec4972ba51a861e287050b3a10bc32f887d107e22448ee86a108855aee38e85cead7300643db56b7a92e4e7242ac4f110aa223a8c8c6fb23215ad62b1863706a1599e37d9666ad371becb4d56a78d025a9ab59c3c528d95ac604f816ea9bf218c8c994dea0a3110482856af877e044427b51918e3e4642b56d40302dd5aae04796a9811a188ab53c4970d4951c634085ef0cb60f1424b946d28e21a9284bc171212d5a96b4996a39026158cb50c63311455a7e26b81632cbf5a4cb3a565b8446597cb2d91e704a15a760bb84f6a6a31fac43d82650d4e07449a8569b8b3e1c74b2856998bca1762b4bc52d09e95a5610d8890ad27219c43688a323e618d41aa54af8df652bab48c42107a147c621791f0ad1f010401e824e876f) (q (ReplayFast.packedGroup 6 0x44c1b582dcab9f087415c87210df61354451881311160d340bc9780aa732fa45a8836f27b951a6a348e2d17562fe455f82b906de5c9aa34c5ad0b3a233c46688a30f020ae4b7f53d79aa236d45b253a5a61a18c440753a38d225db42fd873323be4962165c2cb26494e8609b833aa70319b435a536f8d225db29a4c73b0d4a1a9c19183212c014c1e15c872103460e2c37d8e0f09ae5c8c718839917f238b446788a30b3a38ac2fd938f0ead18b6bd3862709ae382a313d7930c4e18b4a34875ea4235e9c6a64ab58df60f1455a4cdd8e6a15440d1838b0df638d46ff874709aa14b44678f631145268e32e86fb0ebe3a8446188c110fa21bc27347758cfe5832165d2011c5906de1b693de834706dc0d182cb19c60dec11889a313421cd4667857d198619dc9c3918b2a721b9437882c502da1dd401885690afe10dc65393d907e24aac29381370ab50b2e3ae81b703461bec38d8ccf09ae15fc653857d19864c8c6088aed0ad6044c9a688c110a213d429482cb19ba4e04744c2b3270d0b2e437938f0e661a5c1fb8f3d0bc6179428f82050e7a53dc8118e890596228a7b4c6fb2d2d252618f93a2879b084c8e1435d857a0c0c07f9476836f3da40d1835d06f608c43ad87352e1e19dc1139387231654e415986f1058a1dd490881b70ad219dc3ba8161044e546c390936f03764c1c716894917d215fc2be843902da2f1c1e68bdea60f1c8437d88cf119a1fec3198c5b16a20c7c08982de836f19dc3ba951b272606dc14b936f230e072c05b845f08ba1144ace86992caa01f420e93a4a42319dc0d1837b2e1e54e43ba93870de20acc8c58231242215a433b877502c2089ca8d87210df64f5c05b845d08a24d249d08e2d260e2fa42bf857d077a2f1c1f88bdea7431bec46697770c6638229a4cbf51c1638b431988cca4234e1c1bd8231052e4844aaf83a48c67219426b85630c665942983c7211c5a25240b580309ed3068c1bf835c879b0f340184ea18b3a4d24992435dae82068cbd496af06ba3a840b0918a9e870c7c15a837127413a8637d85670e42068cb7e88cd1c5a2e0cb86884686bb5abcbd4974109ae1c840d186fb06ba3a842b591471ed20e4c5c1884717ea1974ae74ea18e422fe41c98e2d1e8e5c24467435d8e425d04bd496af1d425cac2d281a30df64e1c8c5875b02c20d74a77977a9d4315ac26b872103461becb908ea1072638b47a188cf119a4e2c3c09306ae575abcbd4974118da2fe415a83932e465e74718572198da2fe471582b51c5a1674b9056afae821c840d186fb0ad65abc7b497b10b4a19ccb9557b186f2068ab95c22d09ae1d6c8fa931702c20acc4518867118215fc2b1862908561d7c32b869b1b715abeba0856b03465ea426b87210df60de47b491f5262e5394159905711462304b9596af022631b2bd4d32303455dee2bf93312e8a2f1a1e6c3cd2ed70fc41de5745919a38b2ba0c1a30ad62d449918c5b2e1b0c7cb86573998da5e9c6345717808600f423356e98e665ba2b57d34d260f4c946334ea1908e2fe45f98b831d42167418f83712e893a865fc932517e538b61c99732992f0aacb1a478d852e5e922ffd17d2b2e4c1a0dbc6772cb5068eb8b81b703461c6c2ff8ccf19be2bb439b8c11070a325c66d866f0f1a15a47168391172a088c7504e2d8e361cdc60884d70df61d1c46788cd10a2219440897a105665aba64bc5ff036e333c576971719be058c33f865b2ef617bc2d883910afa325c5ca857f1986329c79e80cd086a3374439919509260f6c3529661113d17fe38d81b703461bec1c785ff06d20e149ef97388bff068c8d385fe9b6b0dac9ef45ff836e0ae42ff838f0e8e5ddc466867f0e365c5c37d8e092ca218d445981632e7917feb8b81b71c160e3c15c81a30eb25d042d287110cde5c8c716857f0afa36d46fd86971e7a1ccc9c783f70bfe4bfc2f1802f040a06d48e585c8ae835c5c37d81b70e36382c71384d705721674451886710260e3cbd08b60a95f124c22553df863e0e3c15c871b2e4a4f7ca57565b852e596ab9ecb6116ba5c6ebbb8746ae2f068cb87c3872ed5580e10795e525e9518e0eb881310020c529bcc5e51eb14b8626b84d51be11ffe628857d18b51dde1c383a8836f1ddc6a58685190e06dc1c98bab03461bec69e87ff1a9a17ac40188990afe344c34d80cd242a195421a82851a020a2c32f86a6a42b1a6c7a0c75926f11ffe33482a30d2a1ffc35c84af2e2d200e2f58721110e21bc2e8830b0e791ffe33482a30d2a1ad435c87ff2f52109c06684c88eef321c0db839317561ddc6898f3d0b711dde2bf8d3c836f321c39086fb0eee35343a388d1119e233491a886f036e352c2cf96c30ba20c24b288d3c836f1d1c4678803190e1c840d186fb0e6634f42bf8d130d2e4e3c1fb8f3d0bca178c5d592ff040a58849e881b718460c6c389838505f93cf606697b2900721bc37d87350aa234c426a852d23223d042f285ef2e0e17646a44777990e1c840d186fb0cd24dfc611831f056a34f426b85b90eee352c2cf87f92c0615fc5d581d11a260a8cb9e4777834619a49bf8d3d09ae308c399857f1a264e3c99086030bf634041ec8d490eee0f1479e47ff8112031497047f9990e19a49bf8c23056a0c7c39086fb03ae200c18a8d490ffe469c3fc83692e1e0b723bbcc87056a) (ReplayFast.packedGroup 6 0x58c56f44fd870613f2b1fc7212df913f61c3963f06d21c8427e8c4d2dfb1bdc92844fd8dfa13f2b7bc0cd05055ba6334928883b71f943ec81db25c6070279ec3991e795b8e24f945489fb0da4390838f05725c9cb92886f10021fecb1f831f2c2a0b7439f831701ee04fc20a84fd29f55b663d894ecad5f0fdc29352098d264822b52c66d1eb158fe1c1838706d21bec1c7872105725cdc37d963f27be3192b51c57f16615a5e594857f16a55a56b20857d2d2716045925641968615fc591563f8e424942b00c6fb05725a5aaffd6490d6a18149334a778d1a29da983c3990321494615c838f144a1d849289306ab9f410480f81750302403c9f78f86a42348440ae8594aaf71ccc34c85dea80b0224043833aa76719ac8fe52118b2a57fc2cb4f47846a090c32b4db582f63e7a53bc68b17990c8eb1f83548543179435d41b7834606dc6a38323054229dc1c98ba9192f0a5cb0c4a7798421c8437d95cf1a860aac33692891a221a2c3bc88cf119a21bc3c09615254217942198cfe86471c84b208d2f08ee2ea471688cf10de29dcb3342a19a8e0a846a18323072611dc5d443239a8e0a846a187210df60c8c5d48e2d119a1e049508cff097a4c9469f82ab2e6a5922191c2a3075a0a8c4e389c906360cbc196926723fa1aec333866b0bca34fc67f83c527990a864e389c90e421bec33f865d2b9e0e2c1c98ba92c320a7415083a72c4a0cbc2f285eb012635041f7894884cf0eb48ef83a6836f1c840d186fb05720e3c1918267036e5d7456a4433897a1aea133c38f04ce10cc71082ab0cda4a2491644338e8e4ecc219426798ca0c7c1c782b90df6099c710847717e248445ad43238e42068c37d8323192e0ae41c7975d1b6a0aac3369289164a1a2c3bc88d1119a48d43c092a1162a12f48fe86bb2c922af42f286910d122d5264bcc971c413b762cf94050d1136c666e8db1097a151c2b785949b630abc9338cdda94616642a188c8992f0ae439086fb16b6325c2f2847717e21a3410e93dd116605d40bd90e91f3e0aac2b784590d75325e390847717e238b4467886f0e7a29de155884386360eb23dfc6952c9117de25e859688ef0a8cb0c4323871e1becbd3838f0e8e233c43788d10fd60ae4b8d867f0e421bec53b8a751c2e11dc6fc84d52322599cb9388a30bee17d418d83230c6a3d1c4598399075a3b745f8828b02ea55ec9da4477871e1d1c467886f0e42325a219cdf919ba3192133c38f0df65e9c1c78747119a2044467886f1002234442187eb0cfe13ec15c87210df629dc53a8c65063e4f7c1b59615064a0c5cb61873f062a17942fb8e1d03a21ccc9c795fb0bbe36c41ed869917e2087444580fb0f7e04bc04c84330f62099cb0084769b6b5d745ab4c5998b236d45a748558b3a0f1442a567f831e06441cc9504acdf1cd456f967f2c29594e3f78290ab8b1a34ae256418df654e4b2096530afa34eab29c65d0afe5e9c3af857d07160e4c45d8d0f174e218ca4d964f2d2a33f2b20c67f0e421bec6a38d2f0cba135429695cf07160e4c5d485811a22526c066964f19fe06549508129020a04ec46188c102aa21ec42b83a50a1a0a2c1ed96f70d51573e37d97a6aa73350c2be8d36a8d30584b2745558cba1d7c460886f0e7a15549014439a57a10e4bb080308e6f0e64b2742cb8cfa5d3a0d1c2cb199e51a4576918318220b2c0d1871b0e6e0e5c64354a98df65b62a34c2cb19c6068c1c586fb0e36333c97083970732321c5ca868d27af1de41a2c8cd0f024cc41a2876289cf21bc37d859d09cd4c1e512930ca5c3135c3135251917618c48c991eea47f0a2cb208250a3070e148c1521182260dac91f9172a3071c4c9bf918322ed3d8eb4996a32f413d0e15594748ff31bec7a14675a3ba1354b37462d8cc2203a273c4e711450b2e165839703450b2e165872103460e2c37d862d0cea0ae433b937f07321fe46da8f629a7b464c8b947f983460e2c55f973d0ff24f724a4c699295119d631682cb03460e2c6a6874711a2233c43e87fb0cea252469e937f234e594a4a4cb030df60da41c28949184519d637d866f0cea352468085ef23b93d8e15c8c5b1706135c0b196a511151fe61b491a68c5b0b2c334937f0e42068c1c586fb0e6a0e649288e2d119e21bc3fc855125c24844316852d1ec6573cb8347f98e420b2c334937f03460e649288e2d119a2044467886f10024c1c3fc82b927ba222c1b5816318b51fe6334937f0df6308cbcd87f8a60f068c1c586fb16062d4456b82b92e4615fcbab9614a4a32eac55f8db5170548465a28ad719bb0c7cb3347f98cd24dfc39081a307162eac61187f9063e0ad46a596e9062918b66288db51a610b2e0d1839705961c840d1838b0df618b46a893d71c6a0ae4b9c87472eee33744678e2b10de0e0c64bc1cd0bb217949e8873b063614a496982fb28f61bc4a7b85208c5b1bec0d1838b0e420b2c90882b90c590b2e0d1839705961c840d186fb192e35449839250992f135c1c5862705720e64a3496e28597383c16581a32a720e5439086fb17d22d447048e2d119a1e043b1934d06d2316c0e68c968597068ca9c83951c1e1c841658be8a40348049925539ad5e1c8469e8e0f2f3e54e29d2ca2527495b8e5818bab1a9238b446888cd246a1e049a696e318465e646a556af8732068ab4bc31f2c1b))))) (q (q (q (ReplayFast.packedGroup 6 0x66c1c7872105720c7c4599721108522ce37e87fb10de0b6c39f836b0a622d02421c8cf2e4a1de41b5868b166120769c78df88b475c8482245619c5a137e2ba8bf0844358fc1b786f70032160c1c787210572088419192a123ca22ec2bc85770c3638b45aa8b2516863cf455e422189be0884b1f836f0dee00641c787210572168c31384dd0ac22d5c59a853109aa1cec5a185e50bb22d4c2f48b550af24c8459245a38aea2c522b0c575003115762ba8b5689bf58fc1b6836f1636006226ec8af115a1e0430d93ca86eb57840ce42a18d264dc2110c6f7043f0e3cbd341b7828a53ea0b2c5d9290a51d200cc38f054206dc00c86f72f4d00660cd81db0aba006437c86fb16de2d043c681632b8a2f6a00cc19b0aba0b241c78747119a2044467886f11a221ec33f81db0e420ae400c8a3f14762d040b195c506aa2f6c31586350442087c3c688a31bc6137c26e96330bde1dec9a44019871e1d1c466867f03361c8415c84d718725944b93892712460dd431a85a10b462074459816702ca00622aec38f0e420ae42ae86fd05720e3c3a388cd10221c842ae884316820c7c467886f2c2a179414985609087058cae34561871e1d1c467880105721c8418a81d110de1a7c61c96672cde2b24abd8c588abb313461c8ade8527233c4378801119a0e3c39082b92b8a058cb7e816702ca2d044938923063e5944b3385a1052506de1c782a10336076c19e81b70aba1bdc7b187748abb066c6e844fd857238b4ae288d1119e228c2b087da8543066c6198c37186613f4511819b15b2066c0ed838f0e420ae42ae86f706460a822aec38f0572157415588cf26de20046f48c5d10860c5262ec1d708ee2f6a2aec38f0ef211dc2ae4c3389fa066c1c7872105721bec61c92e116ee1bec390838f057213f49708c392e46288c0cd8b7305564dba2aeca772dfe434227eca230336076c19e81b71b8e13f4150c19b03b60e3c3908c371b92192c33d86910d2a1de44689235054258fc1b7836d1e862b42150cd771bd22f6c15584bd05421a2227ec43f0336076c61b86671ba258fc1b7836d15a2073427e4323a542189c2ae88bb0c36464c1914a239446066c5b78c3718664de41c787210cf61a4434a877911a2233491a8781264a37b2511cc5d071e1c8415c86fb25c2288a62ecc5d0336076c19e81b716de30dc9a093799b922b629a0c38f0e4219ec34886950ef2234491a8ded2c7e3d8e1b78b349bdb37a4b178bda9b93066c6e4963f06de36ac5884dc99aee36ae25e964898bb066c0ed833d036e30ca623c2ab187719b49444c3383362dbc6198ad99bb62b6459b4c379bda2b6459e4c338cc61be42ce819b03b60e3c3908c332c7e0dbc59e82ab0cda4a24590868b085a1de4468887d11221f6c10d9643157130ce331859d087e37b4155866d09fa4a240dd8d9b0d1610b43bc88d110fa1f6c2d9937917b52dbe6f18b3915b30dbcb1f4a238336076c1c7872105721bec61c8b7716da167423b96512e8a2b223edc68d043a224229cc6fd2c2914de43087da85271c8418a83170e7e07540a296b883372b645b7819b052614dc1c78747119a20440ed82b902c615d4ae2834f06aa2f4c1b5821b052e19dc62293912f4a374a149c38f03361d1c467886f16de2b640ed91a7230630ca0cdcb6f15b2076c0cd82930a6f15d459b4293871e058cae285751bae19a49bf8c4517a60dac1cc913683372dbc56c81db071e1c8415c8b351442288c6e38dcd0cd21dbc9bf86f518860c7c1b58c3b22524f74b9291370a6e14e41d0886f219e444cb0a819b04020a4a5b7cad916de068c29886fb0e420e3c3a388cf10de1cfc18f873b0bd6179442882b92e3615d42bc8c370bb2068c7088dab271e15dc6f94c3798be317461b86770e2252a49c78c4e96df2b640d1857503b62dbc0d18b572ee20aac2b492810af22c925b7cad92306068c29881db071e1c8415c8c3b187231845b785692ee130e60b18f6296df0aac9408579186d2c6e2ba8ad495b3076c8d38b1b15b2592c1c78747119e21bc33b8c3316de2b44b148b3896df058c5b74c339b9258a46214b6f871e1d1c46688110cfe076c459934104360dac9c88c4695b3076c902964b071e0ae4b8d86fb0e8e233c43787fb03b6469c3908ad9063e5804b0a96c32cce1794b4b8b67271e2d1a58dc1db234e4814a99961703b64814b2586fb03b6469c1c78721057230cc18f93df06d62da458d8b57078a15f4b91857f279a2d2c5b796ed187154ce0ed92050e6a54cab95c36b2139523e37c948e98770e3c39082b9063e1bf41b5873f10de5c9261cc38f057230e49ef836b165a5c6c5944c3998765c6c61c55338cd24dfc3b782ab09fa0eb4b0194052a66009c11280bb230d5c3e25a85969ec71bec26b8f62adef0c149b791b4ad3f0cbc93356318cda13f2619cc3315b65a7c6304c3185565ba256ccad918ba5a7c6185617867a37346ef8d732c621674b13842f0da22f5cb0b961889fb0aac12795e504a24f6cb2442dd8d365bda0edc36909fa58fc1c381db0aea5c3a0edc369071e0ae439084fd2e4a21bc40087fb27ba0c7c37e961505ba0b6c18b83150e7e07dc29781db0f722292b90c0cd07320a5c34d937a83b706ac0ed570f87063192b86c2a329a15c26111869505360a02b83c3db113d5bfe2fd954aa76712f49d956fd98ca) (ReplayFast.packedGroup 6 0x354c1c883449aa7135c6a9871b0d1a0e449eb8626a31b1c548c685750032495638a8cd0a31b15d469f43458e3a4b841a2921c9b5734fc0cb857f243e345432e86651aaa340c3498daa9bcf00646684d5986ee0d824a6c221034625346f38d589bbf15fc6ef4de78716345c38a86f5269e463492a819725d20dbc45d861b2d6a379a92ad21d243e233432e86650f024ba46aa93b31a054636582801915dd38f6466878125d22d4a6f3d21d1c21377ea4d8d149ab3253438a8d59129a4d3c68b87151bbe35046f2c47705de36c26efc6850e361bd432e85eb240658941458ddd85de0eaa6d8c2a307552fae9a78d3e97c34bec45d97430e6d253638d8d170e2a2fec5f5857f17922f841c5894c97c31a1437a86d9243e1de432e8665119a2ff45de87810d2648643b18bad06de2b024a6c7151a2e08840d18bfb17d615f45f086850e361c4c37a8b97003225345d68bfd06ee17ac2aa494d929a252c00c8bad1abf0ddc6d883a89abb00645cb422184421c542ba8bea9ab71c7497988b08443345c38a8575269e34fc1108cd09ab3339400c934f032d352e38e865d0bd64d526a0cd550032339a69ac80b064d345e38a870f0e2638f468b8d27872e4c8a68bcceb0032356264ccd0300323262682cddf1bd617a46f24c8b9bba379a5d7cb01160f006457549d78bd6179c71e49d5855621e630586ba8f0b121c3b7c41b07f9111e155975885bb109cac541979a82065c2be8d34853f0e1c3b74197832e15fc6a04197832e3502117c4b50b31065e68b829f032e357c25a8d4b2e1d065e693829f1916345c393819713aa275c96a8d05085e46346ad865f088e1e146ae82dd0b32124c259822f10f2225c46686a50ef22e242f2838b175e2c1c34d80cd2b2e57ac14248799aba356c32f883b10f2110cb5983bf1aa619bc3889654845f124c6ae865f051656a43548b07045e225a8c6c4b519ba5ba2450c2b50e1222826afcd5f1ab5352e16e859890cb109424442dd8a8e27542c782dd10ca34143358d410afe345c21a869324ea4a2494f8487042a4952432c2dd0b1e15146ae85430a8e14a44ea89d71a82352c46496e910c9352e6a58d2685bb356c2a28d5d1a4e4634682865f0a520b7438d8ab523ee354a8c6cd5b0aca357e6af865d05b9352e38d86fb13aa275c6af866525f62304437873b0bca1af416e4c258bca4112583d2cd1aa617bc1e29154888f0b743ac8d5b032e1cc438585452ba2349c3a687511a0a2c1c6a084470b3121962bf8d16888f10bc26b82170bca124c21386a5293a187444b85a510ca20ec7bc8563088e05cc9a4478585ba356c0cb92f70b2a165c6a985290a8a124c6ae871b291e17bc95f42dd85ba0e2c6ad8d5f032e1e1461287031a951e1616e838b1ab6357c0cb87851a97583c64547859abe1bdc9b68d5c85bb357c16e8baf0f0a1bdc3818d5d26da30923c2c19713aa275c3af88bb10c635042bf8d17019a1a6ca4d8737032a34140b08137085e158c366878504360a1496384b307d6122216ecd5f05ba35749b68c250e061d7c45d861b1a950b7616e8d4b9712322a16ec6f7265108be41d9490832f065c33f8d5a832f065c3468bae832f35040cb942f0d16345c11784b5053f15d46a5422f845e07a43458d17019a19ec246865505460b72117c68b1a2e19ec11784b51a9615d46a0422f853e033424695f10caa082c16e41978d16345c33d89d513ae03341518399050a09fc0cb81b5045e4634af5537787ee595a740c1f11d011f863da87e128394dc62108043009a03a491b536fa24640c42769118a693436c87384ed203d4cbe116932ea68358ec7879324a66719ac43642a7854e580a975c5a52f194ba63809750a507103cb6e524982fa5a128eec0d92be504d603c8134a32b05d4a23478d87061e328c7c70526ed174e39185d2a1a319acb8250458e0a47721c0c381231d3d0e334937e836706ccaaf4e2da382024c02684889c2f1be49754ded8cd61ad26f1d71d01d206526e4c2b928c6210a638c3ad0d720cb4b4f4c65884a1322232c4bd08ca1184a0d84372b42521a436c4bd0d7118d6433886d114647cc31a835298c312bc2434c5d841a0eb262cc5eb0bd231c2626c85110de52a256ccad9264930e633796f0986f0aac1c19337039a51d4af2889d045256c4b244c338bf6171256cc5e915b1301e045933296df03348ca4b1b870e481258ac66f26fd1fa60eb87e92c5d2b66974922a94ef4c94924962e947f0efc2f292cc94474ef439f492799ba1aea459c4930b31210e15c9282903b16749e4948e8b4703dc9f24561843a0d3226fc7332d5d134eb258c6085270a4c71a4225844a07921e9c3b307a5076e2978dc4833719fc3524019844200640cd87210572076c2d1856109be210c46888cf0b3a1be491a886f114658bc269881d0e7614a429785751c3a37e4a539044903b1c840cd80190442168c26f81db1086158446892352c5e15d470e85e5208a15dc40e45a3844200640cd85a2908715d470b42938aea38820edc2210032066c39081db1086233c43784df2b8a0a4cb7e85d90bca48ac2ba8dd0852708840cd872105724f7416486fd06d60a4c5ad4843844200640cd838f0e421d1c3bc8e2d180e29dc86885770bf64e3c5f341db844200640cd81db0f1a210c2ba8c64908719cc0ed8223052e09440dd82210032)) (q (ReplayFast.packedGroup 6 0x2fba444c72516991c563309452835b1c54177870f035a2d8c1b78d271a9d06b638781ad05de08843308bd907060aac33586f5184a095410d82270446353c4448bf6984b1c3c0d682ef17b237641c18c250db21b5c11d94ef1b6e15fc7064c25855619ac12896350446353c5b18e3d17ed2f6611082ef0cc206b438786f50e2a37646c183c517b20aac612881b0ec21794461887d107e463c0dd889d2bca02bca5795ec984b1c3c38a8c2505de2d8c1b78d4f269e2fdc5c48ce097b31c3c38a8dd90442360c1e282ef0cc21bd49768b632d3a383238ac383035a1c5438786db0db21b5c36a866d05565a3c1d682e5065a0cbc5ec95e524ce130c35a87e30c3d16462b78590973b2e741c78bb2984b23343c08221264a0bba5f7cb8917dd2efe5638b8915e921b610e96d48c6319b4155838318e10bbe389870f1c462efc6b282ef18121a343188def035a08842ce86d90afe36f43498c252d0248640b0886c984b198c90c8d9297fb187c35d4beb89ae0f1427b4bd98cda579435c4bc98db61b542934bbf8e261c3c67b87130e1e0bbc6048def04421bd45c482b90e4e167446696511c450bbe0d68bbf05de11da5dfc3991b6206b2436d1f11b2518c61c181ad0e261c3c3188c0905361b5c36c866d1bde388c315821b0442094412a81bb015e2b046c994ef10d92b061e296b7231d18c63878713043a3594b40816106fa06b43368def1c46135c31b86310436088436c86d70ac615fc43492c31b7a53bc6c945f3857246748f741ad835a1c3c5608bef0be60e4c66b45f3835a1c3c2f98cd70e1e06b470f86f52f4d2b060d6870f1c3e17cc37a89592f4e335a4acc959269e35124acc38f19ad219e1c78ce08d430f6c2f3889e8be706b438787131c4514ae2958e0689fb0bbc1d443478cb60f142f992fa835b1c3c0d683470aea38ca1a3c70f035a0d1c11086610dea1b6c2ba857f0afa36dc6ec8dfd09ae47ac9928e2f11861c8c90f92351d42483c1888ce0868f06b438787130aea38da191c5db22a906b656082210e1e1c4c16486f506460d1c0d68deb0d4232f45ec823387265e9a0d6c221068e198437a82c90e261c3c56083230b0608cc6478cf3269e19fc5ce9325118648d42be81ad199632749b58cef0bce1c8c90f8d53241d08ce1a386f505921c4c387822115820c8c36e84fd07160e4c4338435095a526c4ac8bb312ae0ddc98e8d590462192c119816b0afa121c01883f117c9219e4338bb317c23422433d34f1ab24b345df44fd868e088437a82c90e261c3c56083232f4e349c6b043478dea0b24389870f04422b041918d271ac90c8e2ce8347064637bc67b84d70e4e0ae43c788770afa381c9b5938f184a364a191c3231bd633cc26b8727071e0ae48cf836f16e90d1e2ce8bc90cc20c8c6f58cf31c7e135c393838f05721a144518791233e204c43394dd0abe0d1a191c6610b3a2fac65e963d071e0ae427e832317b2526c6ba4beb8cfe19842c1859d09ae4c9446188bb10c6186c8c9857d177a06b410f8c9d29362e725e4c59d1bde390c67b8e4109ae1c9c15c85e70f1e3b7443b8c09208a526c6c94bbd87221f6c3bc86cb0abe5372560cac1177a15fc38786f51b76087c6574bbd95820884387857f1a364d3c9928bcb1176186c5c48cae95831c3c389886d8afe36f2350d34f1a551a1e2f386868be7481cb5e45378706093a0d6c8c110a2230c43e84d7078a1a848c7904509ee13c40d685f30be2052c0df85370a7d206e8228f0f0ec11fb629591228c4b03e426ec14723b50dce1cc8de484431c3c38a822119d21c3c38a82211bc2345c37a83731aae0ae470a84d70e4e0e3c31343738e2a08843878e1504421c54387934f17fe0ddc6f08d170dea1b741cb836102c24cc41a2c8cd171109a639392508443088438a8cb90032349c692422184d2189411081a284d3345c31281a30d1a1c6c4368779119a1e04a29865d0cb218ac9c286f511a61e0c467885111a21fac29884dd0e7e48ac10185e50aea0d1438a82c90daa09a400c92e916d24a3492c849303a21634132814d01c249b2134c6f51b56080c2f2871505921b54709928d24b2124c0e8858d04ca09a40a680e1052a01143f692131036103c1b9817f09f121b61c98625034615d492a46258c4a22ec30d8beb0e2a21b45608b8915dd2c6637a86db262121b638a8beb0c4a22ec30d871b10da2ef41c58b1926462eb25dec71b0ef21d1c33d868b17fa592425a8bc896331c545f58d5c90db345c38a868d1c7a2e243bc838b26463222312cbeb0e36345c1a287150dea2c64312886d25d21d7c69f865d0afe3554bc78d1490db2c145608b530d1a0e449eb92e08c4b345c38a86f526465a041c581610cf21d7c312865d0ef22334998886d1c252c6697d8d271a062c6471e8bbc97d74d3c1cc8bea9933006468a4beb868a345c38a8beb0afe15f48c68ddf003232a49b5964f19324b360b090829bbf15fc6ef8d031a2a51a48414beb9bce2faa95fc65d28a547ae9c794a72f5e137a8c6cd3300323312436c691055621b2841d67523d64bea71ec68d043a0e441b7908325d1174e02580490ba536ae01b803b09f1354e12e9202929b0584b404345868a0e5c9918345929a345c38a83451c2234fc1c88e3d24390d168c681a3129a345c38a86f5068a36ac1c98c88868b1bd438a8d17129a) (q (ReplayFast.packedGroup 6 0xaac35d492d883a0fea448c71d261d211e26b92c4903b211c822471391824bea2aac5950a6b166427ec4bd0add10ae1bb8397074d0dce88c85af21e10d2687381811f8d0cfe38d842a8617006465143079186230491a886f2eb60c2c97142bb994a0064688422190de2c620d6c555035a1c6c110859d05921bd427e80190a6a198415d8713103a2e4c49692971186230445d887d10f621bc30d89990b060dcc66a833f0cfe17bc27386a506920c1c236889093331c6c0d1857915b2329479e8cd2925b0dbc575481d8e2606b429a84fd0032155471e8aea8e2708842ce84fd0a6a19840d6855509ae4c9446188bb10c6186c8c98999118221bc43d887d0e361bd47508575034615fc15d801905920c1c3898b19103a24b44958bc117352076a4d837319362e3c6764713995a0dcc5c642bb835a13f400c82bb0e2620742bf8ca293331a345de481d835a13f400c82bb19821c4e0d684fd003215f42c08ca485775c8415d442bac3e523a19fc1ad0a6a088433084fd00321c6c37a930d0cfe335215dc1ad0a6a13f42aa871b04420b2437a87130a5a15f426a82bb08562fb433f948f103a22bc45687810c364a5c19f8778885700643468e3d043a0e44b1b8b56857706b42aa85770346135429685350442198427e80190e36167416486f50d2612d44cc868d07221de446888cf0fd61f6c42b886f114610acb3382bb090e12341ed80bd0a1a4ed40a19433100a471a4ccc1ad0afa354c27e471388d606b429a84fd0aaa1c6c11082c90dea1c4c1c88bdd0aea135c9928ea11186230445d834b10fa21ec437861b21060c1c5dc978f17c51c4e3898bdd1c7a2d0a389c999264a18bc34688bb10c659740b18aba8a6b06b427e80190e2614d42be8ccd035a155429a8575034615fc27e801904421c4c16486f51962268c64f949b173e26d4346821d072258dc67a49b58a6a15fc38981ad09fa006465885550aea068c4d989b51781268e2bf87131962155426b822113462e3c6784bc18d2618c245ac56f2e1d14d60d687131abe13f638984fd0a6a22d46a3934f17e122d629a84fd0aaa06b438985750afe15f40d18bcf116a2f349a78cb917812f3627e8535179e15fc3898bcd17ae155445a84fd0a6a2f3c26b82210e26268c9a78c0297af13f429a8bcf0afa1c4c5eb48b589fa14d45e7857d0e2622d45ebd34f17cd22d62bf855509ae1c4c5e68b8f11692f369a78bcc916b08840d685e90dea22d45eb822d073658440e88d5a97af22d411081ad0bd2155438d859d0e261bd439d8d5b115e22b4b28861b243a0c445cf48b58d0a08840d685e90aaa15d40d1871b0b3a1c4c37a86db0daa14a428e83db0b9e221444392352ca2233c45a8bd729362e7c38d97b524392f5e9a78bc0971f08840d685e90aaa1bd436d86d5171d2f3e0d685550aea068c2be857f09ae088438986f50db61b545da8d1d1a76526c68589a3032e17a45c7d2d7258a21dc29488752e0e14724d1c6f50db64e3ca5385e50a524b1229ac4fd0aaa06b438d822105921bd469385350aea135c2bf857d03463a8499288c3118222ec43e887b10de186c1838b8f1346065a5c7c1ad04424c94460886f118648d443e86610aaa1c6c37a86db0daa17a490f92d7113e5d6c39d83db062214a428e8b8f1715268e0d6871b13460dcc5d18b19174d268e0d6871b193a2c6468c45359a4e13f42aa81ad04421bd45d48399184a14d443789a31bca350a4d1d3251176186c38d85ef0e8e5ed44d1453598e20882183c6610e3619fc2f78a7728da1a9c352948f0e8e58ec39e83c303f2039429a830709465df41934b8f9946526c64a4a77ad66211e78792fa89fb1a340d682210e26349c27e838b108e15fc2be89991a3a34ec648868d035a1c6c110877911a2233c91a886f2c5e2c640cb49998e3648043bc48479a8e211c64244fd9a4e13f434681ad0e36088438986f514ee266414581ad044217bc32d86f51bba589253bcd63108e32324ccc68d0bde519c9018d5c89fb0aac27e49598c362e223f4c39326191c3e1c991088aab06b4110870f0e261b6c2aa85830af215d42bb8dd11b2e36fc8f58dcb196a0064690934f14ee2f422aac1ad1bc2088416486f50aaa1fa419e8019072225646d88c4719411fa636e87e9196a26644cb8ca1190215f41cb83771966356498e823102d605b401883f11792061caf547e98aaa1fa41108847a4022e222aac1ad0fd2378438d82210e261bd45e98bd1171e15f400c8bcf174a345c1bb839717ae211c2f785548fd337843898dd10e2606b465f80191a5a0ddc5ed83930d1a290451e82210dba1b542bf857d1b3637141cb8d59263a08c40b5816d0436192cb7d80311bd20fc43f480bd2bd537860d68de100325c846504de1a69e34842bf97211a19377ebd38d289b63348c00c8cb6994332d42bf8ca09b573d9c2554d659a8e357e00c8cd89abb0e4c64844fd89fa0eaa6a9c0191725345e49c8937171e00645d283971abd345668e8019196133de29881a299df358c00c8cf4997b006464f4cb9979a2f9c9b58c02993b2f8c9a78d3698e323049924c25990a4d3c5c94bef8d2219b4b4795fe97b3006457b4959908e00645c78cbb043a58da423c67f0d1a2f5a177d34f108d06b60d685770aea15e41778221264a22ec30d85830e1e1b6c6d78df723d6386c90e8cd712b2) (ReplayFast.packedGroup 6 0x1562772c5a50b4e53c276ec0fd24153b6e1a1831315c138fe0268e3e8e57169c2d4872a9da714ec67b853e950b16ac2d4803d15092236103826f11193b363e487d50f4e05240fd82d5022a004c0df4e438cc65262696c6ef0db208fc17f951486eb053407083750521079e322863d03ce390c69686b49c87390c31e8f5923fa082c6704e438dc21b646f48e429d0317a42f3829c9c8738ec3a74cf58dc216942d386d919ea1d3a720c5a70b56081c0f44e3f807e16ac2d480a501fe00c271dc5a70b56082c0f44e378f8e0672719ce991d56173474f4e2f9d6a3a541878eb69c53191432783a3073a0a026fecdfd1da5387e70f841508263d6a70fd3c11ec138362d285a927f137f676685cd1db537866f08f6e9bd7198437f95c9264937a62d385ab299d37967a585af1dd5378678485cd1ead377617690009bb33dbc7a685af1de5372e0b5816d2415206e382881a9b933a44a7f8ec89b8b193c31e82509b7710a46dbc21511a53646327863d0556094240dc6611035360ea6d8e909ac707ec0ff8ee483cf169c2d582af0546079a6b0c6e10db21d426aec383075935660ff80e10529354e16a94389a9f3d3c7a584411cb1352e7798f2905aa3a42696c20b111924b62d385a91259345e3518f1899eb1d44214926899e70414a95461d88521872678cc0719db10942674ce1884e234a658c54527313286321864b0d692ad60d6974926e527a6bb788a493c7036c0a3817d03392776212923893a7068c0b249cda1d216248ae49c5a1d2457c2c5915c88473994748817d1dbd0ed621183b4937f185430b8092937743a40be817320ae4fd4851476d93d232844e68053009a26ec2a289c50eda33844df476d8e1612242c7876d138718ecac149bb93c6270c658871b13d232844e68053009a14a424492911966163c4ee89bb25ee2ad44e949e999422734029804d13d232cc6584ce18af62722659c4ad091127a64f489bb196632844e6804d00a626fc244858f009e27242be8fff20fe43a49ea9083138532ce65989dd137601dc03e846b0996125c029804d197f3fec23a915699731bdc6a54cb3809a014c65089cd252232c64df857f139132862ba89c889171a4c029804d086a122a64fc41b084a121a64ec37106c532461b8934d2dca0b8263cc41b00b6145401683f898e308240f24c6b98d615dc2be8e0a98d737ec2ba8df4984b013c0298526980b0a5c1294bf7878a2fda5bac17d012a5b2a5b1c0bb0cda0282552c0532b652a8e32a86432e2d2156a0283a48b770af46ac439b8e0a215214ece1f0aea059414e8b7486a31a342dd429d9c3e0a746b0816306a23644217839b1c860dbc3328aa3180a5c846354aa3872218a4368439b9c3e10bc14e8d61070e469c64b8e3b180a167433186d086a30d4458d8e4286a3387c14e8d6102c60dbc1a8838f19e50d4670f829d1ac215fc6dd9721180a08745b18350853b30941cd822d1c3e2a94551837923ea4b6c118816b02da15fc0188dbb087647ec34d80cd2c22124414e83f322cd31ae2bf8dba984b30947218c61872e0e02612cb75180a33cc5c488cd0f024c949a68e3b086231e2601c38f2da52fde089904896c748bc9a5876290d705f47da4561902a1b142b04813a43a4834458472b88320ff20b2c1651c1918be26a87252e4d0a0e3958dc882cb338439381651a9e0e3c15c8dd909ae18bc71b828310d62d8c8c181632f4231ac2b188130e125a8208cc5a70e660fdc34b84df0de6178ca1f811897b710f4065849097af1674ba649b591761d92314c6cd0d821b1c367919e889747cc4638764888b112c314844491a7169c2d2861e8c5f2d8c469862f17ed234e0b28d4f1c7a3762433c9591175205e97d8f0f231d16ee8d685bb0d8a45d22ddc7790d7e46b223dc38f29750a0e0b28d4f10ce0a0c71988d317ae411a1b1c65d0ec10d4e39394b0850723140b28d4f17b638341418e2923ee38dc3c68c6b056e0db4381916f102e05946a7836306a50a0e5ed82a30d2a26d4320865523fa3d642138c031c6e3d0ca598387272a461c22682510b76293c23d828298072f6c462887f0cc25d2c37f92ec936b2f6c34a88c502ca353c7a08e3716c6198437f89b497b72fdc70681651a9e338440b888b06c7058c5b1416586c638a40b2929d1c6d2a06384811305c118ce33292fc82cb2d8c6708e0d02ca31ac1b887030ec622ec30d857f171236dcb908bf686c70de40b28c6b0e0e089c67082b50e4e0e5c706836302c218bc5fb8b89119a18cc6ec462f9c1a5c845ed4165886238a4b25816488630df4b4082bd26ea5a0c96941659c1a2a0471b81651b0619e4719968102c20df4113875b0dfe4c9446188bb180621f443185630c5e10c46db91cd1c5e179c91f920282cb592c5408e330cbe4c8c1c5837d044e38dc9a78bf719c21a34bd38b890dfe2344714887b02c9300e45d861b150238cc991838b0d92411a542c09f00612a06542866d06fa2a046018e0d2d02089c3ad9481038e15fc6db816b02da482c1504c03984a38dc9c98c02984b4c8c1c58c030b4e169471792c11c51300e70682270eb653bc5edc57f1b6d2f5e3938ce0979f06440528194979b12c4a704bc1835a0af4ba494b6977b06b417e8f7906052ee61b796b4971f10d46304b198032330256cc0491d0126d61b787609347225c3c092a09333)))) (q (q (ReplayFast.packedGroup 6 0x31bca9d87d5100e0c9c93c81d71e7e09c45c2405781aa015c73a416788fe070a02bc0572bce01348aa803d013a482c07a81671c1a3a9a0b3c57b013a034414b80ce80af013401e809d241615ec4468e5d0482015c06886ef1c3e1dec067825b11521df40e1816702d23bca0b3c0f500da169c74a8e971d323a7c71981ab076250dc0cb81670fbd070e2d385a92b9505a6036877d0b5e02743bd857b009a00f4905888d0b4a169c76e81390e56070c0b48e7d0f4a3a0a0b4c09d00da16bc026803d241603d444685a50b4e05a416b82451df63cbc3d2cda10b9a38420e1c2451cf105a603380690b4a04543d287ab0f7a1f5ca9d81c31d6a003c6d081688efb15ec72e8f6e8ef7387c026803d013a482c07a857b111a3974120805700ce01a4036803b08fe1df47aa8eab1e0e3b1c77883b11dba06ac7478171106a04543d287ab0ef61f5c8db48359d1e090477882d725be0e8c79a477d8af6090470f846b08fe1df4446806d0c9e1bbc2d38eb51d663a5475e954f035606342e6883506ce3aec0cb87e5072250da3bec09d1c3e2e640c6877c973350ac753477d819a15ec120809d009a00f490580f508d611fc377888d00ce01b41df864f03220d9c76e877d1d063bf47758de502e239c43eb87ab022a551c16b8b989ce354ec16b82d517333cbc1d18f1c8efb013401e809d241603d42bd888d0482015c784806d0762169c2e6954f032e20bc0b38ee907220e3c5cc416780da00ec2d285a7035616bc3be81671c21397621391829c3f15ec04e804d007a482c12080f52856387a72dc3b107c1387e2bd888d00ce01a40688eef1e0a06ac70680cf04b609c47a2831303b307640964e0d8252019c035806d08d611fc8b78f53025e0ec43db883307c115ee0708f188a4750a43d387c9034101b67a6961300d907a62029226834f1024913406d9e9a16942d495a103d2069c0368f6103ee37a4781406d834e07a470f81a70a4607dc2bd81e91e9a3dac7068edf1cb63c042c5806c9cb737a40f4406d80da01a46f48e7d1ca23c7c50e82c92b55148e2bd81a700da01a40f48f4d1ed6383476f95071d1e148c50e82c905d63cd40bf8e5b27f6398a72dc1e9034e387e29182411bd23bda2bdc1a703d20bc4291cde91e3d0f5e0b985be834f07a47a68f6b1c1a387c76f85a50b5215ec7ad81a72a16056472e93f51d82559ca7b8ea4834f15ec2918f51241e3b7c7a68f6b1c1a3d6c0718f610b4a16a4a8e8e87006e50443e583d708ba069c72e457ba41e15ea729c78724a639ba2bdcf4d0b4a16a42bd843f07ad15ee7a68f6b1c1a3b7c2bd8f6b1e9a383470f81e90a46396c70d8edf029e0c6c7388e731ca639943c392531cde39fc74196831d7939fe7068e7f02b24fd47644e7f88de3a12739d1751e9939c67b58f4d1c1a387c0f485231c363b7c0a785a50b5200dc3c587cb034e542c73241a79dbe05f40d34e5b9c363b7c0a7831b1e9a383402185a50b5253641eb807d011e1174a868e530f0e01cc929884d09463d3c72d8e6f24a23afc0be80b32b7e001c738850319e63a8a737c1732b1d394e01b8039006a48347234e1b9bd247aa2bdc0d11c5e543404e959a8a4748e47a641e99e9a3dac2d285a903d2386c291950b1cc5148e7a68f6b03d2386c37086d90ea63b7c8ed8e0d1c3e16942d483d70bb610fc22e8e591cba396c729804b0e72162c071852329ee391c01b857a8a4739640258e5d0dc21bb42918e490a062964ae041e98c9e18f42d385ab03d2080410181fd03ee3c347738ef9047e43620f4c1ef0b4e16ac79381f503d23c1a70dd20f1dbe476c7a68f6b1c1a387c70d8e6f1dbe036c01a8f4d0b4a176c74d8f549cdf3b7c7a6817d02e63a3c8848ec69c373b7c7a68e1b1cde05f40b98e7f22123ada737cf4d1ed6383470d920f1dbe036c01a91db1c3e48e474d8f1c9c37483c76f80db006a1b8436c875323b63d347b58e0d1c3e16942d48e6f1c363a1ca6c83d70bb6023c21f8f5127ea5044760879502e639ca70dcedf01b600d47a685a50e7248fc0b985db1c1a16942d494d907ae023c21f92510af6012ca7594f71d0515ee2d285a700e6570442684ab094649542bd8e1aa4ab179c2bd8e14a4a33a149fa8ebea47f1ce491f8ede9cdf483c76f80db006a1b8436c875323b63d347b58e0d1c3e05f491c8e6f0e7248fe4908e6a9cdf39bc7a852398b4a176a907cedf1e9a3dac70695029cdf080c76f817d01b63d3402585a50b520f5c21f8e6e816b1e4c05a4e73816656fc04b8e731c7e3b02906ce4f05e2394a761cec302e23a2a8f8cec302ea3cca76ec04f1db914ee20884a3247614ea8f7d5e1052147ae02580491df9476e0a78f23829a3c8a717c0e32a51332e322864d090e541263bcae900322bfa63acb4d1bee332c69c81631c5d31ce2d38c7318ee3a042f78c74a39b03ec0db51c7ab5a094a63bc5a718ee31ca8d6cee502c9467635992468b4704fc2d1518d9bc2294a8c3c6450c9a12328c1c5a50b4e1ac493444f789aa13da8bac5a50b52542a68bcf6f1a2e3d7a8b7cf530a123a9a8b3c8a5012a034c3db879f0181455e8ab84ff0a023a7a8abcf510a123a928aac04f020a2a12884c0ff29b2023c090508388e611d47a74ffba7ce02c27dac6e10dda013c02985229ecf10b42f294989e971094a894f4188b215c2794c15b084a) (ReplayFast.packedGroup 6 0x19e433988c313725b3c4e844e7940e38bc37b871b007a010400c822324fe22e414b89ab0706094c1b189610ce6230c46082b7134a21f42734e2f940e28dc380927f1172368414e836913c20d8c45d861b08f626ba602c2230cf230122f9c7270be5281e41a8a06970b36844e04aa3807e00f40218f8520a24122503ca3d155a2e149a78aa30106020419d898d007e49c481c4987930e281a70fc047259d38461ed81d1173129162ba8a449c1b28642bf8a729bcb16749314da186f222e241ac387106933ce3869334999700fc020925698733dfc80a817320152f660a6903497330334af59610970b26cc00c89e6959b274442389e68b8f17942e38a2a954726cc4c6831f155921ce4398a0f8a8a1652439c3991e7a46ccb088655154613444394a0d941e298c2bc8a0c958b1c14962497387f6149a4b4c9690afe25ca507c575141d281e52285811419261e2be857f140d22e614b968e9153197490f48478e2230e241ac2230cee546a40ec3b100e620dc9fb83e0802f16bc00b92828faf03ac3eb4417a3de06921e9c41707a5205e0678029004e029c05490dd2da20fea3efc16b058a59323ebc41908fe132a3e9c0eb083211fca9f83fa8f7b51149f595468f5b0364adb42f3a75e06b417947ab828253ca3d2ce9d03391da64e98b368d432f645bc422184421df21f2c2d5207d0b3e9c7819684431dec1108b0b0e162c341f28b090e1a2c1457e81ad159a1bd436d86d5059e2c042be932515fe230c2a2936b246a065c350851c859f2be41e28817103a4a842f285e71182065c428938f15fe1c9426a84f7059e3a821f2c22116161c34582870b161a198457e88f511e21bd436d86d506ce2bfc2a2851d0b32106424984bd096a13148d28af915f61d541e28f6686470d9c57f422195fa1c6c47a88f10dea0d9c57f8323160a1c44586857b15f62c0426b85dd161219741f2875f032e088446045dd8cce12d466e928887cb167c0d68acd0dea19743af83e511810c8e39a81ad0b5a1c5c19194b286cf15f458043438a722b82191c36706861c2c5858afd064633dc3888b05035a1b548b085e90bde065c584869124b2177418285db21fe16bc8a843e5a7162b82191cafd0e222c142b28af9078a2c043b4870b16161b6c36a834306ce1e941f283230a391e9658285ef161249d42bf8afa86cf0d0c3b4870b16162bf43888b050dea14a43be858f06ce17a42f78197294a2c223bec57316050d0e3858afd0e222c1437a86db0daa17941f283430a5210a41b39609011a055c30f852707ee1dee57d857b8afe2c021a1c70b0e2217941f28b0b15fa2c1437a86db0daa14741a184930ae6068c2b28b0115f210bc3318ac48ae715d458043e58e162c2c57e8711160a1bd41f243438bca1c44582870b16162bf437a834307cb2bfc26a852d258a2be42b28b030ae62c021a1c7110e1610745858afd0db60d0c1f2861f294e2bec2bc859903450f9638581ad0daa1b6c29091990bca1dac5858acd042e0f9467b905522620b4c8a043e58e222c142ce870b161606b456686f50aca2c0457c84d7208a21dca4a8ae0868717943888b050e161bd42948343011a58241b3c5651602211c57c43438e161c4420e87690c3e188c2ea83f70d722bec15888f12382151c2bc8b0284e311d4239914883834e4c2b7416780da0efc6c140679dbe015e035806d01b603542bd80572a1a391472e888d1cc639440b38e59076217340338e490382392c07d827107ca123ca76427182ce142472c41c180da059c72c83b11c7e391c2848169ab5e2292033c0db00ae15eca868e5d1cc60354722888d1ca2059c72c85cd02d20134679806682d301b42d285a7008205a4545406780ae036c2bd80d51c8a2234728950d1cba398c0b38e590b9a193c37785a71c96019c72a8365032e0d0c0e041698b5e393a033c067007e3b7402b80db0af60354722888d1ca2543472e8e6302ce39642e6806d047e393c2d7839f0c9e1bbc2d285a71cae0d9c0cb80c907222fea033c0db00ae15ec06a8e45111a3944a868e5d1cc6059c72c85cd00da193c37785a50b4e019c11f8e4f0b5e063472b8367032e0e3c67240679c96391c0b8888d1ca23974731864f0dde39541b2806702d207060c68e5682d3169c1a181970b9a032c0e18e5880cf22347288e5d1cc601342d3818d1cae0d0c47881972416173409c872b1cb1015e2bd80e300ce01b41df85a70db200f412080571c5e0914776804d013a2234798920b1e0203d40b485af1eba1dec3be8ebf04e23b740c681c11d0a3cfc3d682d7101a22e493c8f21282e540a3bec2411dda261ca8f8e8484e3038c02b8ea30af601b41208eed02d216bc7ae8e2f111a3c04026803d013a482c1228f3101a21bb432786ef1d7e0d94087817504e23b6c79f4271842a00f437086ed0b4e16a41388ccb2b3e47040ad85208ef7038c02b857b04823bb4717888d1e02013401e809d241603d412280670fa61f5c3d581c11d4650cc3bd830f1e7e0e8479041c19e6200f43be416981c615ec12080571dda38bc4468f01009a00f404e920b01ea0914798806702d23cfc0e087d30fae1eac3bd8ea30efb455476e8e791d0a0b5c08a477b80ce0c4ca1941c1835601a40e041698af60e8402b80e30af638bc4468f01048a3cc42d282411dda019c03486ef0b4e1b6479082fd05a2)) (q (ReplayFast.packedGroup 6 0x1a3403f8835136613344f34075807a010444e807f070e19b4364807515591b2603f803d00820b3444d89e6859b1c6c1b4823300fe4f7415b8383131908ce119801d00fe592c4ae423380fe00744ae8929059a254c33482330d922382119c01d125200fc45c89370466410245cc01d00fe0e1c4ae42cd803a0b3449b46c9803a0da41b5951b044e24ba29bc3872d1d0b3600e8929003a01fc4ae88471296196c33f869f0e0e00fc01e8041010602141c3824f051613ac4ab8623059a1c6c2f794ad07cb0b441f244eb8e164e52166c01d00fe2574423894b0cb61a7c383859d007e01040218083010a255c311871b0bde51bc2d9902521f221dc27582cc8467044c470408186da0d4203fc53700fe1b24040801d046624bc10f892a846714dc11946c98dea1c0437f8cf3145514de03f84e7807a01041138379298101fe45c807f09ce0e2c1c989971326462c966899e89cf139c04086c90a6e264c4d7973125f514de27385372f4e0202364c4e70a6e020433f960f132d14de37b8701146d139e45c883509ce22fc38180810cba0104a30921f2f4e22ec4d489970c3659a482389a50d920f1498488e889cf02044f685c7132501fe040867f003a24dc380807f2c1e24aa03fc8b9106a23c4040801d126224dc97d88c310f614dc4a3865d0cfe139c34f801d00fe007c04287310a8a166424984cb0d4a5d1c2f289510e9a179c386894a91e300744948081126224dc97d88c110de1c0400f80410086020c4ab8a7712960794495831f100614e4b3389510bca24f439985df0c76171245cc081003a08cc4988937125e4bec45d861b117108ce04088f113822644380823291e3020432e839106a20dbc47f80810cfe1c04b0788e8917f02044b0896b0b8f1c04bd3459182263da21a8c39106a114de040867f003a171c45f80810cfe171c2c88537003a020449788b988f624aa29bc0810cba19fc24f85c711724bec461887b0d520a2c01e80410a6e020432e867f093e171c2c888b925f6230c43d86a9051601fc042869f0b0613443ae893312ca15c44788113154524ce040865d007a01041c8835106d2093a45cc01d126e2e244cb45c78cba010402188d1119a21ec3c092bf13da127c9508a450d4a1bd42e34591803a164404085830cfe2e2432e803d0082264c4cb88b925f6230c43d86a905160de412748bf92622e244c945918aea250a273c01d127a15f44a14081937a26ac01e804101020da444e4081810224cc45f868d0b22139c332930d0e4e265a499c70312d522fe2c884e7003a24a4381866d0cca00f4020889b05564a8c4978253056e4aa22c8c66d09ce199400e803d008216441c8892906da517c15588bb04a6218c8c9821b11c222fc4a14591803a00f40208591113624ba2c8c39312d22642273c08109ce26f44f6803d008643442c88933072225a44ca4933803a24ca4b4c03d0082226a2c8c66d003a010402189690cc224dc51585c50b221794518921d11a248d4344899692d300f402190d112d21c0c4c49329134126263ae871b131126f60408a329373089ca8d49898cda01d44c444e789ce26ae1c189aa86a308741a849ab807a010444e44e7807e01041c189ab05f60cc42734933926615fc4a14995937a15fc4e34989807a010c4fd90d11c1902060408989132a1d7433680749343007401e80432e661de4498868b21a224ca4cac01d007a010449589af0d1a1c6c4ca87790722226c4c84995807a010c466878125f626e44c94989810226aa4c3c391271121ce1b4924a906b00fc02081ad06ee46022c8c041008630ca040c03d0082164441a8873010229cc00c889b138d020604180810676007401e80430aea15fc4e9898712ae24a4499831f096a43448958fb3225e110449849878e4e1c0401e804107264b8415a82b91136259241ac5910e4e1c0400e895314de20d44c048738e6a1644041801d003e0794380875d251e01d432c898709ae1d7c45d861b171224a415a8872930f1c0400e8943131229aa439c083003a007c0f2872711824d5c6f2857f0afa261c4398a1914b65d1c54e4987803a007c50a8a572e8e2a62439c043126a4a3c545483587260ad497045919996139e0d6803f007a010427380190706460444e89da89cf00f4020829d0706227200ec01d007a0104602401d93a220d438088730cfe00744cf960f071e36844e3401d906a27442bf84e7003a264c5f0899489cf21cc34f88350eba139c040807f010602142b389a11419007641a88730d3e1d74273807f010a00744c384cb0a8a164200ec4e713a220d443987010cfe583c1c5875d007e007402180cd032a4fc42b7973a90e7020c040807f010a20d43ae84e724fe29bc2bf857d142a295c2b78872934321cc50348b99342127c4c948359b4222e441a89e6917322e441a89b291730e3c4e884e7007e00f40208043044620d445c829714c62a541c1892504a62634089867913fe0f141cc904299e7010402186710b912e1633f86a694c701040218cf293a327442738041008633cc51549d193a24c9441a8a3c949305cc0b88f86948b1bfc9504a07940e29145244a078aee15f453149d19176186c4cb927f146611ec5c249b9a1a2267c2bf899489cf38bc2738da1138200644cb44e79b42139c1b488b889cf281c71786f7007a0104273822324fe0a5c4ed825306c6) (q (ReplayFast.packedGroup 6 0x1dd4a1e894e8eeb1dd44688b89134d1dd63ba86ff10722a223bac87d086a197401d806d007216dc5448671132a253c218897f122e0dc44d383930ee920e6381843112fd112634f844b032e197401a803b085e112441c883f10c6230c95086c30e06158c4a6897e88972a5c32e8a630896295a531c36f122d295e52b9721129d296e2178765240e112252bc843134d17761699438803b00742ee49dd803a2772522c01d1b9526fe00e89be947b00745524927803a249a35ec01d0d7918c600e8630946f007471642a1803a0a8221cc01d087128ce00e8cdc94630074b314a2b803a46ba50cc01d24cd285600e95d4941b0074aed4a07803a48da4ffc01d2ab527ee00e91a293db0074a3249e7803a4e9a4f0c01d27b1276e00e93ba93a3007495e49c7803a4b1a4e0c01d248124fe00e893e9197007446548c9803a23224dec01d244526e600e920a936700748e449af803a4702018c01d0061024e00e80929357081488348ad973a0e4c1c88c8e8a7314e44a188ac860f198437c9325060e487a0f5c1eb267a082c3aa49a9803a10948fc412d828604b24d2c2ab17dd07a602581e8810b104404244f9829a13e23d5c0fb0f55005e0fe801693430af455a499f80722b624cbc1a31b6126563ad932e8f5b01143d649938e0632724c8c435179926363828bea9313198c5604283871a0a0a4a5c7091295247e09f891e930b100c72d407f883601fa4c0c4e12ed525ee0d6933892d706b499542fd835a0bf2181c1ad06050bfe0d682fe8e2f06b438b496982b2056c3aa496585560de4b1a4961835a385a232c66b08c9257638092e092b31c8cbb949578dfa58824a9c67d25312546a6c91ca86bb06b41ae494b856e58324a3c70323c5250e37e9494927b1c6c9e849378dfa588a499c54f289924c601d92f8925f3634036492b835a51da494c65f2d792496aaa85892d91247e07b811483d3038c0f4491b888220d2489c13f01ee142445f9500810b161404248ff86de49da408c78110220adca2f862b0699219e43392a091e3056ca8988f10e62154a478c15b282923a60d587bc84bb038412e965304ba07cc3f04301835a0c02470d25d1da5181630291e88da700748d242dd803a0b722afc5090b7d0d5626b87270cfe0e3c36994a123e6157c1aa48df806a394a45fc79f1066030400883e09173052416a8326913b10fc1d783d08d37036c0718fc48c43022c044862083c7007434d873307ee178c5b78bdb03c6488c95e81390a4d21ce37b87011b9d211e37b8703189520d606d8e6e8d93102c209914c8d7f00dc01a8f7a85e7056c17943cb82a203941e5462383ea0c3c19495850265172614b937b04fe479caf245c5a08205f47dc4537805200b40b744f982e6475a279c0eb280d139e33c8229016e094a1fec17f2a410f9600e86e50de23094bb58030878706b4160830285af051409742cd89f21b0c27941b18cee093c12a81b1039d0a3600e8093246e08543a74271803a03c48d192370e9d08ce333860b2be902160a585011da639a44524083803a013c785407f8a2a016c01683fc80eb0c34a7e40438e024b44b2e40418dee480a01fc43511d100f63c0945280670b54853401f84e23fd42378ff2803b00742758033003e26141c386772a36089c4f0803d06d6247a01ec233003a13ac01983870cee546c11389e10722211c5478075053a196c325821b2d1e0a2c00f89850d1a226c8b987190e4620549a88a9c80670074019837b0cee26e2019c01d003e00f4019828b0a6d00f638d80750466276c4c0889b06d6246a019c01d108e1c6c00f823300fe0e1c0198acd12f6226c1b589128067020c03a8085003a211c39a86230e3608cc346803f0df2196c2f794670d4e52b41c8889912ca20ac1f285b2803f592c00ec23300fe00fc020801d106a26cc4f3821d00321b244398aac803b01fc4c6807f003a2ab437e8075155208cc020804311e22a5433988ff0b89007600e803f0082007c0199026803f01fc03a8a63152a1c1c554865b003e0074119868d007a01044d987271712226c46889e710fa21ec1bc84e70b6e1aa47d0844113fd00ce019801d046601fc02082d3113a0e844d9839321ed00ce00f801d008243c200fc01d00fe08cc346828b2d1e0da41bc892513ce0e4410e82b7113648c435f87f711c20b8200ec07f00ea2aa446f82330d1a00fc0198043003a0a2c146828f2d1e0da41bc8383124a279c4c68391043a0b3426682b7113648c455686bf0fee298c54a8a3d0226583482583c32356407a00ec5c904661a3403f803f008200744c68835066226cc4f382fb043a0da4266401d8b9201fc03a8aa90466007400f808314c62a5432d82d7043608744f383792a3607944d9863b1712234491a887b2c362e1455085e52cd90b5e03f8075155217245318a950cb600fc02188b9117e22545c285af20960b5c16a9139074644aa45cc07f00ea2aa42e48a63152a196c119868d007e010402190312d1e0dcc16b83790d4e279c44a83912461172603f85c915591b2636482328b9301fc03a8aa90466172454a88b928cd172603a807f155208cc02080430ce64cdc2e485c5131a1bd447fc5e52c4226ca478c6fd00fe588c4d948e98cf2118a45fc07f117e08ca470c113147922fe4ac89b291730e4c4d9489d807e010487982d72071226e15b93dc8d93) (ReplayFast.packedGroup 6 0x1f06047933a8f2f084410b83008eeb0adc6f2471384460892361c0db02e61eaa319c213041e093a308c0f91aa5178e17e82bf03c9170607b9520847703bc11d85bd814256e22dbc30d034a3a740964145828a14fc73482d68b6b0db44084505ab2211043cb44f78b4a1c3437941d986ee2682007c1f30fc21e7405f800d001e076227ac15b2b2512e61868132889703ec280812e8513083417e42818e5e0c6c19c8337062a07442f185df05120a0407489ae88931cbc2fe870d0e9d111620c847f2bad10cea3e856a87e3213c3fb87090226252ca4684f487d705443c442e182c623fa16fc11106360bfa16cc0c7032908ce3ac86910cd2195a0c2c6690d71019625c94e080c70c3c3d5401d806a00e401d803720463df422e9020800300041bc84eb06d200e401b801d0706018c03288ef12c61c0c0c292fd11821fec16c82e0830b112401a86610cba273c16f89d880cb13ac1c1806306d2061447287032dce01920c2c4eb0706018c1b48039006e06140b1823312e21c0c64842dfaf1e275449a860b08a61112119c2b70572257a0c2c035006e06143e187c10f8a1fec8c988c700ca4df48b4895e80c70da401a8039006e248c4f2898b056e018c0c287c30ff60b843618a7480c7058c53a401d870613ac16f80630ada0072032c703134d018e5438975139610cc485401d889213ac16f823306d20fac225801d00ca018c55343eb889200ec0368035006e1c34339850509ee45f42e191b504963e9c7308f851f9217344b48fc123a646e41f583f12ac113de01c84f68a0b112401a8039088a13de27b824b220113de01a803900763e8c2de8fbe888b19cc386917d0b8647848da824b1f823e9c2e68fc884670da42248035055619b4222844b126a08cc305957f236a092c3498fa71f9247842e68fc0888b00d401d866300ca21fc415884111821114431929709265e8c50d444b9222112c4e7406580ca198c2db898a88972a4c4bc84338e0618ccb7289a685bf00e401b89fd11ee259c46589b685b30ad44c7401d803a525c01a803b122d019601c803b0cc21dd2031cf0f252d018630585d880bf107c265401d8cb616d2000c01d0892253416f80011526017c282405da5ce01742cc405f8e1a23742a2873126da49349598751131618443098aa706360ce436989b1056a179446e8039007600dc9738599143628ac4fd89fd125220f43fd888705b21a241b4961912b50006000801d08920b7c38987fd08662204536805f29362504510899d07261c04454405f8896290c51084f713e1017625986d28003007416f87130ffa10cc22588810e1a160c000805f00c20194031857d14aa170441c879f000a030441d91b900b920ee4cd8449007243ec7fc91b5019a44340eb893a9073160c001805f00c2019401b87cd10be1edc0d2853f025e407c873906701fa4fc22e0c05f00c201940318039007617942e08839000a1f340d290db0b7a42aa41cc0390076453c2de90fa8b83197422486850e46017c030806500760f6c8dc85cf21b6221444381a5107622643e688392ef2066a225c70d0a8a1cc43a687510c22184c19c844b25ce26ba225c5452bde4b9c0414433886627ac5058853140110ce505867111ae1c342be8a050a8a1cc43a885c10b3212fc36943cf8e1a182c21983cf1192153c22548818c16552a3feca110ffa1514526857d14cd1ff65338599095a27d44298a288e270b7c389857f14cd1c4e00e85810e2615fc52147138e2615fc46c47138a8a1cc49b6870d0ea21d343088339066e024c01d806d006a00dc2cc80ef1f0e399c08192dc803b0b7c54687fd146a296446d894d15561c043898851118229c42bf9461142e007414e47138e02253c53844f78e0213dc42887128ffb15f453842df85be25543fe4839806a00ec9ce44f7807600dc27b47fd929a28ec01c8035131229d216fc449129a20e44aa89fd136226549d98aa70bce196c2da887710ea227c39188810ffa21f42cf82df13164db4282c97f14c10b7e1ed8039006e1c1c15a879105be141418d8a610a8a22aa4cac95b007225fc530854526da262c38389b12a5e2a9c4c1c4bd0b3125fe2be8a7492ab00e401d8dea907327e4224894d1556198441c882b118221dc43a897f130626544aa89ad0d1217947408999897a26624d3c039006e0db4bc44995a76624744c9829c92ff25345558661107220ac4609297129a2aac69389df06de24724a6c4eb129a2c6c4fc494d89d629c48fb8a8d006a00e44c48a348b6b00e401d85e70b6911262248a68922f127c22244498892245a2dbc03900761c1c2db444988922a7c4a68369234e2a242ce8995032e592ca5a939712fe2a6c37a8a2f09ae253c4278943134d26562248a9f06d6592c4bf494d88922a7c4a68a2f0e0a2a2433786c3032e1c249c1897e8d871b143618035006e058c0c294df0f81253601a8037129a06143e18851145e253e26b96c4929b05840b1919b032d232e38182b71921112653484490afe284a431c03500765a220e5c2ab0466182c0e586bb11962864225c3390ea9112601a803b089611244fb866514b629a2224c4492f1e2a5a429c70109ae5b14429883f006a00ec332939c8897112c48b4839807200ec3bac6ff0b6d112e1b8836f12fe349c0cb4449889627dc2248a6888971a7c3ba844b032d1dd601d806d0eb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65254dc69f18b217bc6374a99828e48a254bc147029a40ca54ac1572aed00ce8088033216d275e4eb967b1c710d8e3818362952705349124a8f809601240228fe2951b00dc01d80351f0529aeace93ff14d5295e52b8a8c93f327e480181432025295e0708a56951b295c07280dd1f351b2620286c895170c343d549b981322792087c10f13712a262d49284950f038c02381412b6e543a534c04714d129d6071819f0f961f343c581e90d9129ce07080e3223d129e07084a6947f28fc2534a7181c603547f64a55828e2952537c1412ece067251fc0e5147d29b604a91d729aa1f22535c5ab0de529a602480451fa5298e0238a6294cf0144103809294c701147e8411b806e046a530c9ad17b1285650a92aa94b7037c0718f9e911f223c0b249f98292051c09f906093ef27e44fb4955809a255248dd0931f5e246c88c4a5980a2024a0e4c1c9065a0bea52bca5701b6038c7d54a579f2a037c85d4a4394863f640698f9494ab05340a09004949b01340738092894f4f142538fe6911f17ac4474a4381b603547b94789861e1e2251fc0d71fb528ee0a3819c946f035c06e8f70946b3fecac0415582aa55da4f2c0c10f3238da0d3c04b034d098607589e4817f098405f4a2f81de1342514c6730e1a45f2510cf5905460be250dc047006e1dfc50bc7b10aa613ec4524a13914a4ea4a004a118aea15e415dc2bb1b5d282e1c783911725281631e864d08c51e8e23895530f46261224ac0df0efe1e2c3cc87952b02125405942e9835a0ba43794a01a3be42d24fed10503e644424fcc1f7040642ba4fbd0b303ea431a4fac1af23bd02fe0ce925f017d1a863508b0c93e3055c51e49eb84065b6a489c26f040e079247ad3530061236e34e8656914f14140c088a6912f0e5c11848418b3e17ac29c454182f205ec7bd45059f2e30e2007c25f001d13b623a8912802b1504276800d002a14123bec40508de244a353cfeb08e2446a23bc47308de3fe2171c1fb03fe43c2159c575168502ae15e80ab161a0acc7a18b0885670af41598b0305c62c2c0558b0d007a522458a8af92dc62c12159c2bd05662c241718b0b01562c3401e86dd25962be458a8b05117a2bf2171c2bd015613ac58642b3857a02ac7a18b0c81570af45708727007a0acc57e895d160100f615e884115c2237442082bd007a2bfc2be88da807b210415e803d16161a9c58686f708ee2c2432e82e315c223d41c582bf05821b943be80ab2e32065a055c699261628c406480ab03251df61c5828b112e065c3be930a912f200c44c967c8efb28c41f78bcf026e271a353c2bd108211dc584803d161619fc36e83850d4e2c0cafe8afd2c322c5457c828b2ce22c12353c2bd108215ca171c2bd108200f45858477161223d42f282e308521a9c58683850efa151c4e396188d4f14a457087210dee1cec457878128c10b8e15e884108ee2c2401e8b0b0cfe2b8439088f507161b743538b0d0cba1bdc3be85e50de21b94b1285210b320b8c09b89fb29a11a9e2f28b09161619fc5708721070a2c548b88b050cb21be4b12415f826e057a01ec2bd108211dc58484eb161a197433f833107161b9436e874f0bca0eac14586a7112e00f457e447790820af4570839308ee2aca4f2c41f09a121061c7884093bf0cc41d3484187222ac44208af308ef5c341718476912319b41c1965a9083224442049dd8e4a2ba2448c391156223b437286dd11222bd4198875112e315344c4489193ba2bdc1c88ab115d60af44488971293615fc57248918dee23b437886e50afe4a842be8ae51186230457481e3246a21bc4488af093bb0e445588385192d0b9e17391c4912319f42f5889093b315142cc44438cbe21ec41f8443147e1a924eac2230b4a19cc32b4353a326186c15c838f06a5273e9ad8b88939701344ee49b7883e50924d8c0fb0822473467b8144935b052c0a78151202502ae05280ab0509269e22e93ee934303bc20f9594933b03c435884270995140e07b94ec822f140c07b81169337135c56249958afe343a4c7c28b0755262e0b087370ee126262a7897f938e53424bcc57d1b9925d62be8cd4858f009c163497195c60e3c57c4969812213424b3cb450afa2d424b1cbdf0afa2fa24afc7270e461c94663493b856e24ea4add645146d25560748092929f2f3c0b7494da19244c42c5912e92970e44a2b42c7804a0b1a4a0c21d099924ee15a8c869253014410580929247162482943f1856e135c0b194df07e10d5615c8354922f45dc488d2730ad1242e25b84b301251ffe3ff88398aea15dc62747fd8ffa3e648658183202d1ff641c817f0ff923feb498b42893f127c24a8b2c91ef2d8458b8497164d2396198947b05f60bcc9af48dd87262aca46dcb01071e2baa46cd09321421a8c85248d7819a0be2465c48724dd22161c78ca690ef1cc443b487f8b12161c8ad4877ae221d32435c86b17560e4c643486b87220e3c5ca47079a0218de2ba8cfe862b1c9c18a434d8e0e0adc3319045078a21dca4c91930c6e0d32431c4032425006e00d956b02dd214e048808d0aa52106576857515d520f6381836d04d120ee1b5889a907321ac81d482b8a5232e21b0c17f1f3d0b16162816b06c10dfe1cb837e90231be4415886f0b661cf40dd831b05f91ff680b81811f011f1618f87210e7d1f0e1e292bb231d) (ReplayFast.packedGroup 6 0x28dc8a38fcb20ae43a48928fff028e02fa230c46102b6119c24cd6090ab6109463744678ca2118623084990b5a13ec5f790e920ae428c63784671c7e03e4b04819d02ae1f1cb6c907e88c3131c230869f084a28bc227892d283d126623085ad13ae12642a4854b149a2fbc8748c6f20ae44cc2338e3f042236840ce44998b5a275c5f784a721d23a3c3e387990012457482b9133224a38fc27c803703fe126491449d78a92118434f8a2f089e507c263892d89023db47b58d86898f11842d684c68f2742dc0a4901089f3428c9e18ffe898f092c87489d717de3a3c82b8da12265119e07080e3223911862308467098e056c27c8cdd2c1219463988f6d18b1191e0258b9c89f3131c1c293ae88c3119c263815b09f6118421094d90ab61cc427c4467898e16b434f846709a203aca7b818e8c27191c328849088cf131c212815b09f6156c398846709f31cd40ad94f7275e048416480f51cc20bcc7548f25028604bc0ff95850655119eb098466898f16b426384f9114e27343b444f98c261e4c063804d098e18fc2d685490a961cc404984f90a52229c63785e5139a2cdc5a88b1713362d723c9c4c70c2611ac27d84890a2a3a6a309c5ad114e355a27cc70d0c261d3a263c3ab0b5a131c34f84fb09f2031c0c684d1087e41fc85190e920ae3f2c2819245106913e62d684c708d6229c51b90a321d23ffc71f89b8898f1a7c67684c7087e28dc85190e920ae44cc7e595a30f2613e23d0c13f143509ce9c986d50db609cc29345ad8b5a062c1d545adaada24b4536824b047a52cc60393ef20ae44cc892910103fe0b547b690571ed61a7c27d90e90b5a30cc6788ffd28161e8423e8e448b5b5824b5481570b5a41fc0e280f727c653b23d0c1370a2a21942ad4291932e0592061c0d701861e841484e9b9f96415c7ff916720fd24b6496956d14da027c39a84fb07560d5c0c4839902de127c015974703da188e899907f0c46443a536d56d0756062451b8a6c925b24b40c483aa925b13ac74d87312ada0eac1ab8e9f013e30cc0b78745021a149c4968f6d28053a7e2538a6dae1629b48744e9da22a41b418691109d371a7c2a4941f2ada3a66b858d5699db03ac6764e9786f205ba74ac51703293a1e3ad8e869d1f28ec0ce814d206d3a1e1ac8a450de53a1600194ec9d0722946c5c7b10f8e28ea6abcd570af215d459240bf812a02fa6abcb270afe2d42566d0bf1fbe035c007463fad16506c31f8acc952707fc5494c01881213b25ffd04b209e401c284898497f711bc88d4a9b8dc21b7c6c349d781aa03847f4452593ae2a6c2f785e70a4a355c6004a9b97fe17ac54d8bfb1aaf02040cb4bff8a4a355c0408bfe93f327e46c54e81a08e473c5c24e7fa33206423c2c5a90b4e193432287849cfb57840d24e7382e23b12731cb650cba398a738d4cd031d39be4b382b38aee0aca733c7251135398e55f8b651606020456b4e619e263c441794d8fa1d23f2c0b990a29b17363c6c54e5b813e03fc0b74e5986620eb272bc4292375395638591709c8b415c8b190e9224a3ffc83f91591c8a03842764cbf9aa20dac636447788ee32fa729d3ef031d38b606d80b281bf037406f91208b8b17148674d539c5a2f62524d28b1492354c8074e519f1605f48034e478cba197c58f4a43a1aa391a51bca371485010e21780429c9f06040bf8f869c97437c23a8fdc94db29b483f4e49828e05048034e47a1723f6480884ed20bd39162078409229d38fe0a3814d207138e61d38e3784261502719ca0d060538be7e690eb02fa4162716ccc702fa327270bc0d501b63dd2706c6d912fa1d3a6e5cdcb074d37ae0be8fae801f42fc7ef8daf20ce003c85a4de582da0b0c0184dcb848a0eaa6d8d0e51f8a05f48294dafa192419c18790b49b433b348804d8d82e205fc84e4d878cf208f432b4c338ad631ba5f5cbd911b22fac0b88c32946f038451b417782ee05e47dc4d5382fa3e4a51fc141029a41ba351d08120da1a8c83e44a7894e28fa687c713040a094a679c33105f933762b38c6e999743a48a181752145331e7d78fcd0d463f122acc07d00f2156264ed03120b21a8c8294c97874633d2536c1411f9629b47ff4c9183fe48a2637d15d224a1a8c8b14c599ed60bca625c373224d134621284d0987303a41464c33a0621a8c82c4c05a1ca414c0b890a097c32f8485f48a7914e43a25f7d05721d205c48514beb91b22f640b8905297c340c40b8909297b346fc85f4bcd886a159a566c461286210d421089510766121a556c14315992aae5558aad1f6e05cc84d4aad82ea2ab25cec04720f1119e31e864d08cd23d611882c511e9043e37786ed021d2dbe50682fe891b503c2464b0f846200c256cc07d00f2154a566c30f001d2b163778f4695830afc1804ab58096011c83140878116021c2ab4237848e08da453d2a7201a05cc7c2454182ba0cea282c8a70a0a15047c6900890e3275c447865d10e21d92556c1811f212aae8668f9d02f6421205ac0b523ad2aa656b8b6506da2c0a553cb7916160db456e4aa5829a462212bc63d0c9e095a551c2390492195a550c63d0c9e095254fc641268918ee31d976494ab2a7c52a901c953f5a1c0c0817f1f0929569248f9c93f317bc2f58d8691ef1a7c54f449f94aa27e224dc69f11ee127c24d8b0e953f53e49104a9daaee)) (q (ReplayFast.packedGroup 6 0x38406d8fac8b5f3594711458d82b65c4a260c429084a1aea234c01919c50ab633582ac800f100c2388006800313ac000856b1ed50fc615c8cde86af01340298488800300041cf854b0a920d36b2c89c0865306541ab818e859b35445fc95c519c50196032864124b50ab623486b885074a5c330886d11850666199809281a3013c0c7400186f20e0c0cc87311772194c1798369000203442a48731059a19b491984eb0ae2152c14196a51bca1d8a141c4eb0ae217943a583f120ae44cc156832916fe0a0c5ea432987220d444a3866518550ab660e8d2505070b549a040d189d615c42a58ddb168229046f289bf055a0a0a000c1990a921cc45dc82cd2df213ac33692330ae2194c17980bf00021aec65086b50d263194527808901a203ac1298305039e2a3401783fb151e44948a9905722c63ffc874910f0402103c0a394d6859b194c386893526322a24b484001977213ac0cc85710e62194c179854b0a9202fc1b485e50c165be41f882cd00020ca41a684c1055a16345dd881b17e5163638083910c5216346c0868f1b651636330881b2c3a30ba260c60b0c2e17944df8a7b103627ca1a6cb1710362d72194cd0110363522000c7010e9619b4919873506d214a49c2912522a6415c89988c3118a00040a481ff246a1e0c1a682690652202c3f882951ab203942c6434d8bca1db40cb89bf0ba6227c0688862859b182cb7c84eb0ae21cc432982f3059a0d321f8c66d24661a5411192b51cae26fa1a6cb651b0a31b45fb8e2a859b13ac16696490d261d5a166c5e50c16223c24982cd0a961aac3a2866d0ca60d3415689bf0aea29e21a6c5710e620bcc2a48a4f2bbe229a166cb1f15be2db45648391069906665dc819907064a042a587310a920da416683f10d765a942608623103216bc3a786d3129625bc4a389388b5f1bd42d74819983a1c0c2d7476395a22bf459d88191571188e6228d2317a6224c04045af8ec622ec8c985791a1a30d44c38bc287e34a046248a270af2280a166d28109d6376c141c5791b3506661c18e73177219ac91992810a920da40cc86bb1bda5a94260867b05060e74b2c86d285070a0c39885290e9e1c341f8886b059a2f1c380821d0b5e304463382b90c5916be089961d14fe198470442cd832e308c6438d491756044c49d81d7252e230c460923510a21fec45882cd0b5e2a021f8d3851176186c2bc83ab071648743bc872719550a0e2a5854907e20c6c19b86d329a623b43b6828312310fc6398874f04421c049c2826911762b2c5589193130d06667398bb92502152c1b485290e8a1d2c624876d121e1cc40cc897707e229920ccc051009e19ac9c28e3d118a1e0c2ba8199092647f44a2419989d61cd427d858d033215ac311490f91f615e44874a1b94362fe2739cbb909d64a043ab4e578cda1a5414c91fc9bcb19b42a486bb19421ad43498c65149e022445382530a6e0f4449a942f039d3126336860b137e130405c964908d2192caa18252987309a466f4bb986f20e0c05f8369275e30e45dc8c491bca34a25dcc4eb0e0239cc5dc870104d2395c5794e73984e2c2472bc1130ad6415a6f2c70304d232ea5dcc269182529fe3808bb909ae29fa61cc4eb017e0a4a4b6c5751a85223e2ba8d4690e31984b0e428d9a860e3c66a40bf817e0a3434f8369074633d444788711ed5223e2d285a70d3e3b7c9758f5f0b12223a438c69f0b4e33d472b8529092610945419513272616942d38e7312da21c25cecde5207125ce4428d12851b0e1c146463f809a30e22efc5df12e512e632e8350851b02fc5ce839f07460a3431f857109f6298406690e9226645748a389cd01c605340d287c70f6212e483f8187233621aa31fcb9d017e0a34122856b0c7d3a3606a87aa973b02fc1cf8e8d048a55b45ce4e8d8ad606446ab94f717dd2e762b58e98904f1c2c2ad428d8d3e02fc2128827284a0e7c746828d0eb210d4747428d9d1a02fc122869f084a509421f84fb051a04f40ad856b2e1641fc82b8fcb21d2036c5ce4e8f832a120411b428d9d1a1a7c05f8425104e0e7c212855b0e6203c421281952cb211fc5e4828c9d1b02fc0ab804f084a2702739c5a50b4e1a7c47b92ea978f2f1c2bf8be898b3101462c4d6d82ca068c6b64e61965e391657d801915c9383604c89249bd707fc4fe4de582fa3eca6eecdeb206136862c4819e99e305c481947a3a1b61e8c870487190e243aa66ec7b10f8e278a05fc0bf19630e1c2b54b9d973a278a62cc8a5117e1eda060c147029a40b2003c0090f16001c3bf879d105a03044c28ff69867413c0be8fc2802f005c88b4c07849643c25cec7c70f921ec49299565025d2e3e0a0819c96eb13ac2b54a6d81f653b2530ceff0911286e6a88c6d103238c24ebc0d5033d24960718924898f051c26349818dc23832496c16b1bc9237e0a38a6087af036c1eb40ad815a05ba032c69300c9000639a80008897053c22544b9828212e245cc1fb1171192609f864883930e0c0e442338b4e08ca21bc4372ebd19463498b8e8b5b1cc4658443b88762602138c42504e113e606d88de898f036c5ba44999d1a39cc76c44618f62229205fc4611bba11840ae849908c202fc02685490da613ac075874b186502fe23080bf073a064c0ca809f020a3a5a05fc4612e160e7405f4467832a59640828030817f) (ReplayFast.packedGroup 6 0xb3625c886b12820cc45548963059a1d046a8834b17f1250643580cb11b22504935896786de35346438d490dfe5e9a4a0cbfd0e8235445fc8ce3069a25023a0c86b0e8112e66fd8dff1a6212e45ef434b8d061c949ee889b0d8a31b432e834a92c735345fa8e6718d12366397870d29251a3e314868e8eaf1d5c35c4865999e15f466140cb819615421b0c18306c120267618ed68ecb39e476846cba082433c0b8909c898f15ac5f743f1a55e42fa1a7c3f127b90d3633f939a83c30784a1d432b86d22aa419883a485ff15a4453824519950afe2638fb8846f377485f410b94f2450a065c10b0556042c065839709d6130411b82ff0aa6055c0ad832b057e13ac637432b831e59fc940957485ff13ac1b48e59155108de08584c101960e5c2758ad9232e1b4c1d68369046e0afe5b28b4516062bb46018b36846f042c2608ad9232e1b4c1d6838302160584065839707320e2c275866d246614dc935876f24de1ffc2dc89630d26194438192952afe2c5a085c0cb072e0e641c584eb069e0e841cf810b046e259c3b2815b02420b042b582fd04822aaa11bcaa90d95042e56c839f07420e2c275873502c2062c0c4834d2ada0bfc8bd82fb08521bac08582bf048608d40e6926913ce08dc164832a869b2aa41a64765adc21412195d0cf22523fc451f80d5034a1f2c404832b03ea07ec883820521e91d06a3c88bb0c36411ca5d872519850d3e1a7874109d615ac5e9474181960e5c1cc838b09d60da41c186cb98d649aca3c88bb0ffe16e469e8962869f032c0c5926f069e0eb40ae8337232e154c51e8864869f13ac0658399072e05841c58369069b2ff4166c2cd069a197436286cb2e3d0d361668bfd0cba1d9445d861b23260d3c6a694bb190d091e46c8bd902e6331a11bcb5f1b4e0dbc60e40cb955a0aac065874b09d608dc0ab8dcb02b60e9c937976906f20e0c564886b1f7908de0658aad08521d043a2863f02d72a740c940cb955a0aac9378aad2cb213ac065842501e25094369843502d6055c0ad81952ed211fc2408237048e23b4869424790d6328456f82fb0dd62b1211bcc97046e1b5c36f874e82d7032c212834d1559032e9378aad2cb213ac3c2816b02ba1d0c3a4833118920e8c31f80cd0196106c80087fd155221ac1238f2d28811ff61628231270e26f46178030848f21ac650416ba4de1e14556965909d6091c3ad87fd02ae056c0c881952ed215ac0b5837926464e1c11886e5122626f4aac8a1514aa259a50ac56b1546092412084852bea2a4456d8a1506e21ffa50ad073207a319489d47fd848e466cb2c824724de2a540b582d910a6154c51e842106f24e1c11886f1125a26f41de4247a4de1e14556965909d6091c0ab815b03220654bb4886b142a2dbc56f82fb0bb21bac08582bf0482090c11a89e70ffa2a425b7caa91592328479687fd090612145514a1590d613ac12283831f7a2b22123d26f155a091c0c88193299a033463883a6848f49bc556965909d62a545e781952ed20b6443588530aa64fd451e8421048e328456f8b6f0de22852650caa9159241c481d913518cb14245bf4247848a0e0c1238ac92e063192638c4eb048a0e0c5648c6f8ad6229a556caad0e960eaa556c3ab02ba0cdc62489cb0d7613ac5564c65aaea15c47dd4c49832605540ca434b8d960d2c9864aad8ad631bc63540d781ae2ab217fc1ad05fe30d6372874e985f1bc49554b7f96fe3702442c885183b34c460ac5811a25221644282690b02330a5fecdfb1c6a375c66f8c031a992fde32e93ac97ab2dd42a84bc798e2099a5ddc1f503fe440a54fce1701a63f7a502c2ab270121fe20e9545125114c603683bf140914ae862901d05aa42a20edc1db0a6214aa0edc1db1bdd14be695852f1a3d183e307887f153d183e43f90e68c1b183c3068092895f12bc349957d26b92a7e2c290e4822b052c08a4a35861a04b24eac095146918ee49d863b09d605940d18bba8c7724ec5e38bd324d60e5c31d91d52d0610aa31dc3971cde2eec99196790ffd06ce3ad8395052e4c5c1d2824f153e18ec4ea81b297a7332c7374bc7927616e4737926b06de450a5ddcdc10afa371a5dcc4ff080e14fa5bfc11318a12d7e5a28581164d25862f789609677497c9e14aa9955232fc554836f06e2308a58bc6612e0112e61b784b895232bb45488abf139e2d7a56fd17b05212b6e71a8e311016179c7154ac99cc62d8255cc0d501ee2a3616984dc951303541698624950303fc04f816f072e4c8ca724a7fac0e0dbc6468393176102d606d80b494f7450c87481811f9529e6874817f20ad299663b8b4c94831c943938ae8944f0dac68e4a03a67e2b6c5bb836d161127ce07793ee93cb03544f249698f8250144b4833a9373342c65e8d9292ef1be439e496faa62027ca8c49458e4a1c9c661433589aa0e6a0ccc335033124ee874858722bd24e60e38bbc926b03544dc462f8e0a0ae431746ab82ca068c4498d230d56376a234c4691aa1243e8d692ea91db193c3778a451829231614e88b196120064579489f975e2d62447cfa7205205f4858486d9ab2038473e48639a9a006466f481b95da006458148199f9e097c81547578d221d5a405cce31c62273c5fc4783872e06423abc4c117f91aae1a88bd28c471a54bd545d3880a102c8a540dd8ba642f406e8f9c8ba7))) (q (q (ReplayFast.packedGroup 6 0x332c45383692aea58e418c4357a85e27cc9fa81ed111d031e03081cb061a00fc2c885c70b2e15bc28685990a9a4a941ab838d018e1b4c49f83ed042a17941d683691086205491a86890893380c2be8e1c87db0cac09389c117d638142be8e20818f031cb22807f031d0e361c685990a9a0d5c0b0853711161dbc40a92c9196659143f5867b017a062c369898f27690f5634b83ed0c0e1d9a01fc6970e5e1f8c01f84b7095a12cc369856f0b2216542e389ff0c1255640ef826706d2210c8f988d5171100fe34b872f0fc6169c2cb85990ade153421a899125921b4c49f83f3089218241ea95590e9e077c36b82671b0e00fa31acd5f1c45171e5f3857d17e11646666857d19b1143634989910cd612d41ab92a528a248221a9c6f70e750c360e5830d0d26018425a9648833306643a8432b8706270472c430d861a54e41958cc9071e1c9c15c836f1b861c048cf93431be90cae1b7880b12e90c3603081cb06560c346418d1f1a5e171c1c98ba729361cdc9668cfc861b1c941a9862d0afa51846428d211a8a2304bd384d50a5a214442b886f0726523c39f8591175234fc18681ad019a52a428683db13850d4e31a836906e20d4c2be8c21032e272444946358e4a51e431a88bb0a9a1db430d857d208e32141c583931752033462489888657018432e836f06a20cac2be89e707321cdcbb486c7152a18d4439435386a61bfc2be86872e422ea2343cc850d0e34fcb4c89ce86a70da42be88a90d0e0e2c4ef432b8cba0dbc1a8832b11760d4cb908b908d8f15f4392836f2e5a5c8450546358cba16649738493096651e4461887b033617943aa805d06720cdc041804d0036063a316c7010dee34aa2c8c57d184235142c88d208b9f1c7433e85eb0ba238442e744b98e3620ea0e5c4b900c2072c15193b307322244170430b86163692314cde71c290b8634a866d04465c249bd95752dee094a0e5d22d03960b842b185f38afa26522b1c8d91a5d0f3e36686c70d9e18d42b142e1879e15fc2be8da5178a1bdc10e839105c10f3e15d858110d5072e03084b90396258c4a081cb86de274c2f9880f06de08741c881cb0afe291c6df8cc1079e1c0415c862d1be517ce5e28d9d1b2a328c10e83910e02135c31485f293a716044e949e794162e4cbd68bd093a7274c1c8857d194a5eb46cb480f8afe2f72347cc17003231f22d0cb9f003230222b0c0191c0d10b638d9732839708741b783910b42072c332842d0d1e18a43ed856083970dbc4f78d6b192a1c0415c880f0cc2072c6be45a186de328c6ca8d6905721c042d049d386de2f0c6018b8c8e3f0adc38f49bd8126232430246c5979600645c6468f86de1a3a25cd22d0d8a12e491649b58afa351a25cc941097225e62c08978897315f42c0836f097232924bcc57d1b591b1636289679bea15fc6d146c58d8a258e4ca8d2e90d72c646fb46c58d8a15fc660872710d51b161b78ca31b3a0e3c39381630d89251668a8dbc928315f446cc5811a21235e00c8cac8d8b197433f9047261a23343628fd691470734b344893835a4d949808e590a9e2702442c36f0cba411c1a888cd0f0251ca435c2b906de0e3c432c353144a26d238fc1130e3d0a0e2ce828290170ae41c791a112f11fa64e083aa8e830dc41b78c1a8d0f0dc41b78c208ca343448dc86508b43199440744db8b42136c4514381acc21a921bfc6972cd90d36372875080c30184737434b86f20d2a166c39701970aac1bc83a880c301841cb838100c20b341cb875b0196089c9c383790dde0d2ca77926e869715b431d42cd80c20d2c1bf834d06960b346e0434d98d60d2c03084eb253a05944e98dd3188a371c65b859d0bde136429c434b80c2349c1a58dff18a20dc45bf80610ad6466c1bc975486970d2c2be868686970d2c392834c8d57450428090748d0f383c1b88c5a869b0d342be8e0f1c16316c6678be90cba1c0c3f442cd89d6274a030c06109d60a42140c0cd11ae188a030c5b924d6018414097211b3e15fc6f842818afa5c842c08da880c30dbc140894510d60b34355836f0d0e2e5413486ff00c22fca343c36f06a238f444942cd859a0adc15c8c10859b4f749d2870317050a06140838b059a35346988d510cfe1c943bc88cd0f0251843808d22859b0b34935446990c60592166c36f05020e64166434bae4249ba140c5b905020594234828102ca1bdc1b7834a8c5f17944e744cd919a0d3e3c0832b86de51e2140c28106562aa41a78dff1c6a35446718e3108f6234491a84cd2e421e346dc86871c55133656d969910150d3e1b78d31069e5c8460a434f86de065c643886b1756273cb4c896686570cac6ff8d5119c61cb415c93dd17f25c846d3432b859a0cac6a68cdf04d21c0c37f8c690f1a389a195c5b9059a5c8425c832b19850d2e13488648657160465342cd928a0b346a6834f17e90b361a6894510d62fdc3bc4281859a0cac1988aa9050238d46a68cdf18d21c0c134428186622aa434c834b1aa2338c4a2867f24ca0e3c266972504362004140434b869617f49899721260a28a21a5c67f128a19741988aa906964c34b90888489730d4c45d947886570b3425c8297065512e606588d9097237fc6a88ce31bb638ac1c7862e8973032c46c8741097234c41348cc28e831c0437f8dd2897315f42dc8269199d0d2e38186ff18cd) (ReplayFast.packedGroup 6 0xce86a8033052a484c3fa884d095616e40a4901880671e4c01942ad8d7619b48e382ac84670eb41c38534814f063c28f8767088a13cc3e9844d014e08ca3b3c4eb0e83183c14845358a6a15aa39cc66d0732063c28f856b0b324a2427987d32a0a009c114873327461a44a648252836b06d468786058c0a07b206bd07f221e44cc89280d71ffd1c7e587816e836b06d4b75470fa68e07922dec0ef0b791bc639881348dcb41947c4817320b51b5e06c8e1e8d1f4ee40cb836b06de1a3a36ac51f0a421b4639983fa874b0e941bc8e5a8d9f129c86a9213148514168cc8504853f1d04513829e8d9b4664a72818e8d8f147c02989da8d831b5436d85208d1311cc9e145b1844616c412940c39fba030c85843f5925a4e1a1f2c09f032a182409c9155112e4e1c1f29659013e225c1628607270e434c018818723a20fd42e4869c8b4303ac0c385a086971bc4271834a874b471472d839707491a1e28992868cf7011c3e387cb0f623a143c54635827257742888e872d6116862d0851e8c5303ac2d04621a68e1502304c195032604e4b584607872e59645e78379270e225c37289da8bab1ce4b6f43bd832604e4b2c81b908ce27441de851b0ba917ce01b8035000604bc7bb45d790fe175c31045d5acb209fc0dc846713c228c41dc88da806742b48538033133d171e84f8171209916e684a8cf1218116c69bd91e704fd164646f89ad0b211236af2848c851b0a3414e45a188fe0a1a146c8630aea0a322c8d0c30292053480d42e78822128c91d82e68ac750bc4ed813902dd15862a58549012514b60b28c110032308a15dc2bb27dd143675c8ed0897301ec03c833a8917175434e41eb98f607ac14e43f3853a0d5c677934d118222ec3fd91931c4a34a43fc8c8c86af2ec400c8b9a8697027c1af816e826b049c09293af02690b9e208853e853f1d0461f42878832133a12fc15d0aa508ee67d81858032324a0aac18502aa160c93741eba67e309c5c38c13108648bc9cf41cf8dfa1f120d8c6291a7d06661ab8d42830b06643368693039e1d649c982ab053e0e1c0c28711140a5e3cb18823b042206c20e7c1990d26073c02e972103d6122c12f88ed243107aeb90805d0b0607ac12fc57704bd07ae8cd837912de07aa10dc5a1176907ae349875b044e48641a58379088e0a1c5b14199833210d40e7805d03d648542bb821b04bf20e42ba8d2f17ba12e46fb421b886a48542c1929d18d615d410d41eb80ba160c2bb825f18d506660e7805d03325c842bb81eb053a315438d82e683d7160c1f987ff06d607ac38d883b279d07ae6fb8d7f17ca197c0f543f38b0616e2173cd3710762f8a0e7c1cf2f1e139402e858318d613ac12fc05d2e4215d46278df928ba0b9c45d41cf80ba0fcc272866d0d265c841558a052afe48cc30b81cf12be15d46278bdd107634ba061c25f0185073e1bc8965112e073a1f9c4eb00ba160c1f984e518d65c842868575189d1436286945d1176464c2ba8bdd130e34ba286c5751bf10fce02e85830ada1394b90839723364e1c16183f303da14b42c1850d0ffd14b66668e030e1e2f9a286d34d117615d4173c61b05cd13962bb805c87e71b9434b87e325fe0fcc49644d3a17a42440b98fac8903431484b9036810f4fbc4f980870b31017601f8d2702aa00fc03083972cb20174269848080bb0e5cb2c8379074e0ea402e82a90a9a281a240c4810b31134e1cb919b06f205b415d83a707521ff45034481895a0662224c58f06c10b9e1738bdc87771bdca30415582aa4d8c01f4155807e0e5c1bc919b074e0ea40aa8de286170eecabc42e7971233020ccc39706f2466c99683a9074e05b417382a901760662142c69905090aee1548854843733046fb8bdd189e24dc6f9403f80c200fc15d821b06150fb62be8cfe86170c2c2758d1f2c96307c0898d39272a4b543888cfd1a6634bc2ce898d1906135c4a1884e861713ac9ca838725aa1bd4388857d1a8a33fc6908d3f09aa14b43e196ef037658c46a1421b857600fc0308c4704360c2c1f684eb053a00642be8cc887db086c27583ed25aa13ac9ca83872c961c440b1857d089242741b58c5718a616c4616430b84364b542758163070e592c1f6857d08925cac620421b8902086c27583ed25aa1d649c98677272a0e1cb25871108920c2c28293af0b3218a425a859d1bea0a7438f84d28903086c6188dcc879f14dc272421b843613ac435421bac960f3c27583ed25aa1d649c986772e424e541c386d50e2211241f6830b0a0a4ebca7b8f79024a39c42cc86ab03220eb4015848108fe55341b5838b0516303c31492ff04362e044a98c5e861755d4b398e710d2e1b2c185836b0032318a224d4e527de06621f6c08725cd0f3e275838c86c35c2ca5f8d8e85770aec2f982bb0ac50c2e6078cd719a60d8466042bb807e13ac15d830b0afe21aa15dc4eb0afa160415d438d9b9e006465a43618b3e1c7a1abc01919a907ae0b1842f03d61b4218cc21d07224f82186c97912cd07ae36083ce807f0c3401f89b51a75072e8678fb902e6427201fc1cb2e4200fa0ccd5cf06c21712063c1ad033100fe01f830d0c6a16442be8560807f01840e5830d007e031c25b84ad0ade493c2c885c70892087439181d7063207ac88743198a9e0d5c18c8121005600940f6908b216205cc05d8fa68633)) (q (ReplayFast.packedGroup 6 0x740c483a71b9632c4b85401d82aa01bc00e970b04e6171461e800702aa007c037801d04e617141cf81951f7a03740078291052a02fc14642958b42183a139ce4f1f3e060c80f401d82aa007c003806f093e003c27d8dcb01da09149f7839703160a94120810b08ba116400e8273055a13ac8d38291271a5ac4a1780f523be0a5483389f71fbe36bc86b86d721c90a56491817f05290ab62b5810a852b162489f4273a55a1d02007ca4917de15ac1398b7523360e1c14883a7031a0bfc22c800f0c1d09ce3ac8191031e59fc1cf891704720924139406fa33253949d786f10d821e0c9ca856b00dd093670b8a9f1f3d08f632c868f0a4a4cfa10cc2451491048e4a78190821f05d480740f3a0ae428c0bc914281af0be42d840c19a8615fc68c400f89f6063c6028139026e016c2c497130431001e1d683870756007c0aa84fb0182160c08781890316048ca72849f000e28dc007851f046e035c0d287c70f6217cc0048e51114a04cc81c9055061e07fc2ea902b0bae416206bc15509f6007c06085830756043c0c4818b02465394003800f0a3e08dc51b849f0d7e298c8738acd2192175c0ff85d521d5003e007800708920302007c0c10b320eac087818b000e03cc0aa94a301ae28f40f78a370312007ca72849f024605842c18397075a0da41cc84fb046e030c00784171aa6069472885d70f8e118440c40d7818205542cc85430756043c0c5800701e6528c51b8189003e539424f812302c2160c1d6836907320e5c27d823708ee08cc6d880c3034a30cc6a987cd080a24a46f58004800f0eac087818902aa007c06094e50316160c1cb83ad073213ec11e824d000e579c4f984ad089e12ec29b96b101ea138c06b852707f6127c892829501c206943e387b1025e41fa14acacd1dc2437206bc73301ad001e1d58397075a043c0c480c129ca127c0c585830b32165c2538295034a1f1c3d8800702aa528c12584fb00120ab4163856e874b327445286a2858f160c27d845d01720074b588a3d01ea07bc0978a7d20ee102c83e400781820eac087818b0b06129c0c4815529ca127c1cb83ad04960a540d287c70f6220b42cb85990a86528c2b7847709f6117405c801d17fe006c45281ef000d0ab681888a520d90a5606081550756043c0c4801f29ca127c091818b02c20eb41b48399072e13ec14a800f894e003c06185d717b10a562538233a1ca407c8708fdf20ce11dc62c410f81820eac1d68155021e1bc41198122821f03041d583ad02aa043c8cc8233831a04dc09c804f0b0613ec5248bef17c2092c0f68599180a016c2a1856f0012117405c801d012607bc10c8e3f14fa1014205914e8433421c3d18fde83db11642b7410f82aa03041d6801f03da4ebc24f82330ade08640c7804d149208f4b3f809d090a043c22f8e931d9605c47704233831e229c2cb967f095a55d210ccbc90a8e150c0c7858314922fbc5f0824b049a59fcaba8a4d0b1e00742359369087e11740f794c5180a186407286c917d612946d58ab483db05541d583990182063c28f85950b3215bc22c87d30e6607ae09a8a48836b1ccc3e940c387e607aa060c155075a0eac060818901ba062c1cc8397285e15ac061870f00dd03061d583ad003e055406086f102932dd45f740c1872e0e641c584c706d205548cc80c1031e05249d785210e321ccc3e9860f02ca14b450d88630dfa5cb20a4c15523324ebc28f40d78d3a2a6a060c6db0dd21b8c37696be803f0aac00f40338d8a2e8a00fc01f0755001e83d90771faa001c83e401f8556007c1c383ac803f0aac1cc8033031606241cb869f02aa030406b8583003e539424f8a37159a08dc0d28deb2bc5007e0c48123072e0e641d680c103160e9400f41238a8a4ab200fc49f049629a400f89f32979007e33692890b061a7c27d843f266612f42fb80b92d6214dc34886bb2946129c2cc89a7004603d430684c1003a187c1fd81ef0d9e06943e387cd0f621fc400f94ed052a41aa060c66d285e030206ec0012559035e019818b0312030e2b580d680670aac01940c18c0a0792053c64324f500ce1d68387006501be2ca893b052100ce01983ab0732029c060806f0291029e1d683ab072e19b40aa8033014e030c26080dd009e04e409b91990a225774453824b01de024c10c860d28a24d1c2fb80bb0e2e0b1c40484990de50376061815500661a7c27d8149114e3ec40ad812301ea134c0ff80dd0dca0a540a193d30fdd05260c7967f2f1e55d2061c0a7075a0eac1cb815500661a7c2ca893b0292013c09b9199031a40bc2408591114e07fc436824b01de030c20c89ed0a5614b2061ce4b018505269568290814f00ccb2486931b1e59fc037d19917dd00ce1d58399075a0554019806f070e052405380c10a8e3d02037c3ab073200cc1d6815500de04dc1c3814980a219b405380c11e8250ac07784c3004e26f40f640c18cda06d2053d6490d761a44bcb406f87320e5c0c7851f0e721d6433480a72dd21664262881680670eb41c38233275e13041d58399075a1a7c0aa866d0ad6160ca1385450a8e4a242c7864b0d2215bc21f82ad2cfe092ca8280b908ba013c09c805b003a129c0498a8f03de00cc06082950fea1fcc42687cf034a01bc2558a96818303040d287c70f9a1e6400f8fe70b8e423c23a93c2803f2124adb801f0941) (q (ReplayFast.packedGroup 6 0x59e2c181670a8a01720b3c59902ce1b842d2863d0b4e1b643a687511472397410b815925ca4a242628a192b9a070c041915714110a860a8814f1d9d09ce6b18f0c82cf3dac275827302ce163c03683bf0c9a18f4231856e82cf166437085a50c7a169c36c874d0ea228e472e821725ca4a2426295cd0386020c8ab86d90dc21d443698167143d09ce1398545053d09ce37686e104e64554290829f8b060172139c59904e611640e041798eca39e475881791cf509fe0fc81f31dc509ce37086450b4a169c36c874d0b361d4421382171cba03bc97293332a12470c404417b9d721434726817b1d61097637086d92ada5a0c3a84023804601e4090424799ee14ba11ec4152bf108de12281ca846701f403d88d282fb3b7c748817d048a3992114c2051582079210cc2f90c4508269d4864883db050c0a6906683d72eec4fe41839e2a393476881831cf5072e72f8ed6836b009c010802504520a820c9c41902a9043e3658219021e407a0b7d6490d761a44aae408f811e024419d415588b2293a0a4c403081a3d4206ec2c70395030e2b48772814323d40b68030803b1c6ca4f873e802f55d47294007802e52cc00b8387002e001c00e84eb02ba0cec71b80c30aca18cc2758759280a0cec05d820f070e4e4c33b95e50141030e003801d002e13ac0ae833b0122209c9ca401782aa005c378801d0a8a0004085801702aa00742a2856a802f001c0618017200203740c38bee81bb001c00e8e370292030c00b8597200205744e58209036a07bc0b74017802e00740038e370292163c800858302ba4fcc19d81ef0ade10fc6a98a57046e38bc6d88413095647b44254017803a05540038e370292163c06190010a86160c0ae8529063613ec06e8a4d2aea085c107843f08ba064c1d4836906f206545f58bd9193a061c0a383a50f721ecc3d887d9104a1f1c0d280e101c629cc00b90ee832b0a74677871b108e288a0c9c0070186055400e8e370292150c0ae8a4d042e0374800818b072e0e7411e40c3803a064c1b0819303da0584003801d02ba055419d820f1c6e05242a1940513664fcc25c90010b1e1aec6a981eb0752065474a8eff04fe0da428880c302da0d6c74383590ade1c5c0dc843708cd064e003801d02ba055419d820f1c6e05249f984b92002064c2cb844913e61154b668717046606d61ce810a832700740aa80071c6e05242c7819302ba12e4a0293f30676269c10796cd0e2e06d4119c3a90c6a06520dac007003a057419d820f02aa38dc0a4858f27e6150ca0289b3032605842c18397073a062429b95e5091a4d641fd84a7000e40040aa84fb08ee08cc14f8e490369064e003801d1c6e40040c993f3072e0e7435d823d97d64cfc365416fa28e415c83f90e9224a443c09f831304b905260038621003b001c0aa82470b32165400e833909d60cdc0a4804f0271052628f8053027328ac2b7401d8272055400e81870a3e091c2cc80a509e6062c9b182728273001c0aa81390742084c9d08194827304e43bb8007003a47140a481ea8273001c0aa84b9048e16542cc801d047a04dc0c494350676084c10783a902721d6c0b68a4506b60d640b7856f08a6115c22683bc82df15541234139800e08f400e8155026e0cec109820f048e04e42ca816f0add091e00e8007238a0524b858007029200748e28cb100dd05be273816e847b001c00e91c5029206540f5c39d00dd00760aa814903d629248cc9307003907ae0a48155047a1cc40f5423d829229240a481ed02aa001c8cc92dd02b2064428f8783004a0cec1d08399042e13cc12386bb0c1e11a20f6c0070326063c1ce850482930fcc0038155029216642ca80ef2bce1164a15919b2a124f6caba80270326063c1ce83a1073204dc5e382dd047a16b40f6423d82aa063c09b81930716001c19d8091041e0a9c12895e5099619dc33989c326b20f6c11e86ca8293001c0aa834b009a039c0a481870d824e541f288770da50f962b5893b02ca181c4cb414987e605241a5957507e60f9422c8bee87cb466c3a0434b800e05541f287310672105c8cd8227072e0de41a5965907ea0ea428e83e91381105e1f28155000e105c224809f0c121cc40c4942f0d8d11262248192882f2dd41f2c155000e105c1f983e505220de40854449873a332a1f2c007280a0554224919b072e0de416693ef134e11441f24449800e055414884179276183caf38f4108b2063c1c38969026e0a9c19d43f3a002001a0f5c1eb02a90bfe398870b1caa00043a842c7858e36d484342c782ea06047c942ad81c656da14ac295055a091489442ad973a432214ad0c902fe40e20dad0cf222641d44f4978a81bb55d49d992812a09007eaf3806e801f22ac4d78754800f001c0aa800f003e06d4a72838701b90a369758d4b18e509ce29b9659179e065428f856308fe106436841b582aa06d45248bef01da159412295cf0d9608666c68179210d06d68cc917f0039007e007800702aa007ca7280dd073e0914b2c970b036a150c2a389c0836b53940af839f2cb216643f484bb0add03761d3810b072e01bc07695e7054a528c2cc8543003501be13985c4803f001c00f839f1cfe086200fc00f000e05541d38399003a29245f781ed294616641528543149a03444e0401da332049c36693af026a528c0da851e801f0554003806f001e) (ReplayFast.packedGroup 6 0xaac043806700ae005c2c785830dc21bbc08b808b29d2573409a81530512242a045ce5d0115045e043863d0db2019c8b88057002e0564109813880cf015c04380171cba163c2c1823f07460974a73806702a646641cf8377022e130c464411782a639742c180150116573425989c705d5022e00a805d248d019e72e801500da00ec2d3806729d21cac720823722ae3c7c70096d7277d015e043863d0db2015c8b880171cba022c32294870add015e00b80871cba18f40459275038608dc2c7811b0b06091411f817b03ce015a00bc015010e18f43228117002e1ad426188d3011a047c7a18126823f021c08b80170c8a4ccc2b74017802e047c0a583ac823f00542d385a50c32163c00b814b29ce047a0bec2f704fd047e00a86e10c9e169431e825307060de40e58305233204d4046872b023e455c63a40178c9e18f400b825105e20eb200bc0ef08b20e0c8cc8016822f021c322808b2666070202bc42300ad022e2c78116810f005403686450b4a18f42d38599010e14c4045817d1b761acc0ca8f6e82fb14c4327863d04aa4ebc1c2856e8117021c3228599002a18f40458dbb0d6605f40c19246832b3d7c732892f08820a820bec0151b76191431e86b302f300540be92468117021c32285990c7a509c21182ec810f19142cc864d0dde0654043956d275e022c12080ed05fa0f342a18c9f04e65a52045c64f0dde0d9431e8645002a16942d394270c32345c13988c4810f166431e81950c8a00543778087048236ec18186b3051a16640ca808704821bbc18180151c6d021e2cc81950c8a18f4a1383ad02ba00542d385a50c32345c32785ab04a2083ca678179150a021c00a85a70b4a191431e94270c32345c32680b92ad6150c64f830c810f455400a86e10c8a1bb42d4957527de021c8c3808b0bbd05e600a864f0dde0d940bc88c4832b16640ca8383275d065612285990c8a18f4a138195002a092c1c1828c832b16641bc838327260c6c0a48d170c8a18f4a1383690a5200540ca4117802a01b41df8d83022e4baa0a4c0150c8a169431e85a70d72186208bc0150b4a169c645814880af01b401d8edf022e015a176c0150b4a169c30c924685d722b47a442a193f23622139cedf1e7205d47644271802a191431e919c829300542d285a71a0904f62988570802b052415080150dde04f417e82410c9e111c67a413d8542005467a81492a2a364200ac015027a0cc49d7413d9ed60a842d581490dde0bac18182410b4e533c31e86d9002a084c3a5815d027a01b41df86e10c9a09cca5c827108c509ce15085ab0b4e533c10980150e96057409e86e10db209cc078827184e228f4176427382921b6431e917104e615c2176c5a71bc22462139c0150542052437782eb0606090436c815d0dc2153413942eb802a1d2c31e81490542545436c9171027a01b41df86ef0b4a0e849c38f391bb2554216ec4250b1e5092150c149075a0cc40a48a1d1b8905260a48f6a82970bc413f40018a8a00020a4c015029213ac2c7856a8293052c37086d902921d3a0e5c06d077e1b8437686e70b4a1b641c18a6a829300540a58429039601b41df864d0c7a0914231814909d601b41df864d0c7a0914231856c84e718fc139414999ea005409e806d0b4a153c0a488c88397072c00a427380da3b7c7af8e751cca102c2208844839710a4322863d0d7225f413981ca829700540a5858f0002109412f427f8c9e18f4129414b84e6169c2d4801500021dbc3a5814b027a01b41df85a51bd237846ec8b6684e7005409e85450f0a5a5202bc0571cd508de11b888d23d507c61788256829701b41df86e10dda1b9c2d286d9041e0bac53540159ed613ac2b58d61002a0ce409e86e10b4a18f42d386d90e9a28e472e821725ca4a242628a190386020c7da91571209052648a8903078a23e208dc14900d9005636c86e1002a1d4208bcef303e23c2200ac01502b20cc409340158b06005495b86450b4a18f42d3827322aa046c12086b9022e4b9208dc11b0b061bbc181814a84e71cd42c18edf00da37247b2425d85423c8c76a423780960114736417baa3a549208dc6e10db21d441d1811a802b01b47b2840d027a1cd40368f651ebe3a4400a8e64829704f439a806d00760efc2d28f651b063b7c7798e91081a052c56889011672015c0de923c82371b6437087510e9a04f432285a50c7a169c35c92e5080228b470d817b05920bb41758e3b00da0efc7b28d831ebe3c64748814b01ca09fc08d417b8dc21b643a890010dc21b643a686450c7a1ae473b875106d204f46f48e2911da01b41df85a71b061d8a08bca2d080204f439a806d077e3d946c18f571d22045c75641678706001a09ec2dd027a08dc0bd8237027a097416e8167058e55b417c4237827a0b740ad825d084a059c0e5c0010aa504f612e813d030605e4af38f331dae05fc745413d85ba059c12e842500020bfc12f81cb049608dc788806d0b4e16a43b78f530806154c0ab94eb00ce04f4036803b13021a7c0f3827324250bfe27581670ad505eeab6817a84bb001c12e86e10db24c5212ec2dd02ce1d2c21482ff02b6154c12e82dc85ff0b743a586450dde169431e85a7060109760b3863d05fe000412e856b05f10c0600387970602187469686b884e709fc13942f9a3e23b5a16ec6e126be001a163d3931e81))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c1bc83a682b315f45ab4135814e031c2a7854d0a8a0a7c09a8545053e153c2a68159071605ac0cc832b84e22b841c88ab0833315344b880c50da505665209047119a1e041958158826b0cac3ae8af316122d2c59e8a031805029e063854f0a9a163c46486bd0e960eb41bc80c70b1e15142a6854f11921af43a583ad06d20eac1c58879014e194c3ae835527660d3414f81990b0204d455d43558eba15ba192c70d0bfa19cc2ff413d8e6227441a540c7827a031c1928aeb18c22c0400c82cf89d62d6215dc38d1a4104f60638325078a04f4275822f07d104f61e28325018e0aec2b2813c850717942f582ce827b23140f882730b32124c32f842f0cfe592c1f9835500320a0c2bf8aef1cc2469c221836910d204f44c5967486ab23140f882730afa299432f842f09ae095c57a81e715ba0ae42bf87092cbe39840b092e709661cdc3b8821d06aa2564337871116e24ddc90d938f0a3e04dc49443f384424e521aacaf516d61674382835484e709cc57c43c598c2031a192c2f1018d072e0e5829c85e3592c00342bb89d6031a146d64b18510a0e37d842f078a17bc4598e42803f007c08741b1863e2b9a0afc2970eed04d65a78b2316862bfc1418b46818f057c09a8b5b026a057c2cc858300ba001c2b784bf0976031c0d84253ae5e22520d8c2c70b5d04d62cc84fd026906961558d5c83332c8c5908ae52da62bea09ac15f0b32124c2c181a50ade114c146819916ae24244838b3516b2197433f81830e36230c460887b10de1aa40cd85e5040217ac2fa85ef16aa2d4c3999367026a2b549a4832514f906662cc815f034a15bc1468453000e124c43982bb118621ec1638253033219740cd85e50bde4d9c0d842bba8c20aec176428d897612fc24980c705e22d5c32e828d118621ec0cd85e50da61d52178c4bf0976031c00341a582be16642c1856f095a017447f415f834a16640af856f095a5a8a0afc1a50b3215bc25684bf089a12ec25e84572d2a057c1f4857f0eb62c845968b2f15ca1c040c197a7118209c4401822d16561a6417f415fa6c21cc437886d30ea2057c3aa870d12fe27ec1d5838b072e15fc17843e98afe39820dac377075106962cc81a50ade12b41638583000e01749b6857f1289005600a81b487cb0054a1643df802a16f21e6c0150d0d0ba600a82e8877b005449c43a5802a2a8a1d1c0151b0d0e7600a88e4870b00547a34375802a23c2179c01505e50d9600a8b6286c300545de435b802a5ab21acc0152c590d3e00a8f78869b0054a77434b802a25aa19dc0152a9909ae00a826a85cb005417242f5802a0bd218cc01528310c3600a944a8607005422f4301802a5122081c01502050bfe00a86568423005437941a58b32124c2b78453095a12f41638583000e01740d6936d042206942bf88d71a31069632e81a50afe230c43d819b0bca17bcb638c9919510bae32e819a818f1cc40634211853a0bac466834f04210be6196832f143107c60f88b3e85e32bec55b8b2910e22b3a176c19905390bae2bf821108f632ba163c3972646001a15dd46122d50a8633594aa851b5184a2e870118850a263af8183269509fe5838b5884e72b8c00c8b1c84e30e3c46e425d96ae15f45a542578e361c9c57a4253853a335c6a284cd08f5046e1bc811b23e909461bb897a848b15fc597423f95fe0db456940a18462028211bcc9b0032341a119c3972d020ddc0b6871e842315fc68d41c38e3a070a0f8cae700322bf20f3cb0b071e2bd20e5ccbb003234a20e1c67d2f210696a3c81a528c1070623d8803032d06ce518894882370e549a783790576046a0d2c36f0c5906568ff96a68307518438086f7167d05f638d888882f71a343bc8b8913b905e63bc921d0e4e2bc20acd46128ba1c0456841538dea1d420a5c6dd069905260a081a4827b1a3418c4139895e1aea093c1710c49047e0a085b6815f02bc54f40d381a6275208dc3790365045e2c78f4a811700ec40e4087808a1252036c14f11c1015e0ff837480a70384549405183f6184200bc81b02c900567b5801700ae0054119805300a2013c37086ed0b4a169c612855922ae297c5258a5114a617a4a968dfc80af005400b823300a6014402786e10dda169c61280570b1e455c8c640578c8a005c026864d00a6124437686e1184a160c73a908300ba23ea00bc0570236022c0368017002a18f436c9171010e045c0f8811e810f191431e808680af015c1d1811b0116005c00a811fa9ce04e40b2411b8116015c00b80150dc2191432686ed1cba36dc20e851d1195015e9c98056811701b400b80150dc21bb42a89513083653dc293405780da022c08d8aa100ae05f4003408b802e005432285a50c7a169c08b81490d6e345c14e8e191ede3b942ba85e91c2501b600b808b023e049c0c1806d04e204f40338d2d04ad04f600a813c80db005403683bf0dc2191432686ed0b4e36ec72e8db7284214c420e8165034637546b6851d090e353c6e083df1b31049e0459393023e005c09382ab02f104f63b481399dbe161c7b241279cba04f2043c6b3010d047e00b808b2726045c15580868117047c00b808b058e108c02b411fa726046e00a801701163384108827f022f005c7a0408b8c8a18f435c8087802a243c7af85891dbd019e0788425140d015e00a86450c7a1ad49234017802e) (ReplayFast.packedGroup 6 0x10fc88d804b009207bc046814d01b604e489084532232100c27c909327ea40c46ee8a988273036c01a911b009610145fd85892cd5022e21f911b0092116422e9121223242fc0a680e308de012c205803b03de1dfc4168931011a024400595bd2cd6022c3f64049811a022404891111366083c10b910321e2449c0d590bf053e04e40aa912106e6446c024843f224a117488c8c4b07620f2441488230fca20b4a1b954f04b611aca8286a68093448410b8139041e43c40448091011a26cc88181ef01124fbc849829101c600e4024877f0f32554c2324373a22242fc0aa912101c6085c14f8139041e43c401c8089012202344d99103009207bc23487870faa0dccacb912721e257dc88c4373a222083c10b829f224a449c240845d06e512068888217053e04e410790f100720224048808d1366440c02490bf02aa448407181ef08d21e1c3ea953b0592001c91444698282053c0a3906d224655c48184155853e0244005846902aa4492234d111053e0244005846915064492234c69325e9112600589a11ffa1a4c2244139a24e002c209840f0812448488c911b13423ff41d98138853f444414f80a39f5e42fc6ee83f10302028c889429fa222085c893829f0826103c20491212232446caec9124853f07bc8888089012202344d991030092083c8788039217e3ebc06d9229217e0a460a0814720da040ea7b903081b3140409940598a2e144417a402181aa2cec4eb400ba24a002c83685830042448c2c794f7217e448481880e3028e0a4402c8be1030e3fac08185152236101406c924280b30a440109123217e002c83694f72062051c2c7912101c6160c0cf87c70f9a20b442480590a86145488d846f2b7a56ecab4889d22310a4627d80598042448c2c79121001641b4a7b903102063fac0c38be10b0642fc0718147033e1f344248059013a039c148846b2d290166005906d0042448c2c7912129ee40c40818feb030e2f842c190bf01c6424c0a3819f0f92494c0ab8faf123653d4210843f00b20f42148d5752b3610fcab79118820742fc005906d02ae008cabb90928047051c0b88e0c8043002c836804f0a52031a005c583025242fc892800b2242163c01180c7009a0084148942b1f5e00fc0c083292225008e892800b2242163c8918501018e0a44482400b80160a7c8928023018d002e0818feb053e42fc78d956d02b6424c23993d509f6142488d953d05e6106c005802d2ac1040e14f90bf01c644942c1804d08d255d407380c7275e1174ab6815b2d0244648498103007e2a1c2af81ef08e328f488d4103a24a11a414f957508ba446401d804d018e4ebc0d68f1b2a7a040c07a815b01ce42fc0a084fb0a86144c097956b22361edc0f781e888d3013414f91251f5e11c423483f088e3013414f90bf01c6124c0a08583033e1f2492984712b2202cc88c843f2b2e446c2cc855f08ef55b48494471a24a025c8498469aada031a14fd0bf01c644940a085831e2e40c407b829f1f5e37740cf94830f8e1f243d892530f4e53b4a7e891f09aa1cb415a87090f1e213c1a28feb009a031c294952309e10d1604a80b0853f40c407b90bf01c6160c78b847122460a7c12c8eaf02e21f1c2df855f2a82520c3cc85070a16446c15a870908361e3c42784f1150e07bc18e911102ba2934234429fa24a03dc85f80e30b06424c23b84fb0a12446c1a2957501ce062c22e91152232047c888815d147a07bc14f8a86868b11dc285850701ee42fc07181410b063c5c7f584730902067ca4187c70f921e64a1187a723ba247c4508344890311dc27d90bf0b0605fc8898379007d11de85f80e30282160cad288a488cf1df4233956888e3124c294859888d31a247f544679fd610fcaba4465aaea3faa231ca170f8d11860d68f1b09f6168c83681890a22145c88a803d0421117e07180d52242272c7f544499e3603bc22a8364802b50ac54181550cda0052223d64b0ad5110eb25856c886f3e7c2c38fc687031a0c2f583812f29089634b921b05fe485c11242a189d6029c2b78a0e814f12f44ec80a70ca60a7cb4a84350d260e9494040a7930626643058465097a0a842a28651053e574421180a7120a160447d4423969e1604598441d927e1662199c5110a1e138427186e90a921cc42a5863f0002151427d846b090e190432a843522e225442b3915d224a45648a9907f0c8e174c0728985007620bc41b9253083a07bc039813f0286415c89983332cc910762a58549149a3f2c4dd9522882f20c4769406b80d6067a043c095008a036c01a80871cd510567f2830f1fa90d5e1ab829c869b031c2ca4207840e0d321fdc16503460692104c20911490d3e398834f25590a4602792b0834b069469182c7166d069619e83fb188a06946eb8cb7052213ac6ed847b119a1e0420a878d1ba6582c94b4415834a375c65b833d052213ac6ed838f0e4e221459b41a5867a0a4420a83fb034a311220ac3fb066231121fdc2c9000e2cda1fac2c9000d0fa61f4858300ba2c4a1f9c0c70b250fa66bc85751af50f162be8aea871b2dc400c8af086ab2af41aa8575157d0d56a3f8abb1f1e2acc4718ab100322b1c2a281350b290d3610285e285b306b4398833126be1d3c2a589be81b3036423888be83331bdc9aa4135818e151409a854f0a9a0664abb919a83330a7cb4a839705b2)) (q (ReplayFast.packedGroup 6 0x3fac00489cb02b60574818911101ee024488a8e9d00ea1ee43d987b1101a1e9c3e388b907fa278c878911304963eba048d03100463fac85f800b0316424c5f091250176111421f84591f5e036c41a9253012102ee022906d217e446c28488a50b461ecc16982d524a6444c05d90f08207011483680231fd600240058f1b020644844e5815b02ba40c4888811f00ea53f488a830f220609e40aa88a50a12446a0aac0eb088a18a423f866b102d047e818911100463fac85f87b10f8e047c06d8154823f011483680f700463fac85f811f04b244540c59092820742fc022906d0282008c7f5800901c6040c81880f702c2062c88a811f222205740bf88a50f6e1ec442487c7033e3774073846708e105fe005804e82c301148368103206200dc85f80e30282011c005909317c209642af85bf0f96446c27d841b04be44444f58063224e438c881410388ee056c85f804520da050400581031f5e0f5ca7a84fb088213d488c4103808a41b40118feb217e00240738a4d147a108488d91190a1255cc2478a6c808b011408141559f5e027e04e942b2249011685f800b0222011407180db22423ebc224809f22464dbc2c381a4813f42fc004815708bd011602280231fd6061c84990bf02e228ea022d0bf028e04440118feb030e424c00587c90f961e9c42e9429008a448c9b7858719ee44945dc911b2b2e10fc22e94f51f5d01160118feb030e424c85f87a728520634004800b02ae272c89085890346059403080010751008e011909302c201148368189075101160b090bf0046424c04f91252ada40c40a3804501aa00240058f1b01ee05540ae817f0ab6118c3a4874b0e86067c89385892242300488d95d92232103c3d081fd03ee43c488181af2b3a079416482e52c8e11841e7417f8802106c276911a82c3058427d90bf0046424c04f956d2062011406a817f1d0641b20bfc09f02c2000427d8023212642fcab69031008a035400581570a2a5c4c88d911908ea100c45f87cd1475058604f912500162f520aad113008a42fc06a8a8d222102f63d288a4813f42fc891814f008a002c2c389d70f96217405e8411013d02f685f80452246053c2c389d70f92494c0119093224a035489095e7068a3eba04fced3009f13ec03040458046424c85f800b224a0114836804f2246161c03084fb013e4484af394f71bb9027e2c3814f08223b4c42e85f8809f008c849804520da062488a804f000e06b485f9125017a002ca7b90311bba05fcaf391132242162423980610a2e14445308e8712e5011600381ad217e4494011909301aa02f40058f1b0252011488880a3013e579c8908155224655b4818817f22260ca43be858906b6446c289806082ab008c84990bf224a011488880a32bce44840a080d50016162c07cc41100c213ec20b4045a17e050400382c9224a008c84980d5008a002c06f80f92ada448c08291212bce3ebc0c0911305ee43c41718d35281254dc20391192bb2446a082c1410b16104403084fb026639a476940f98046424c06f831b217e050489290311bba00dca7e95e70f6e44843cf810501f207aa082c04503d202243d68155223503e60119093217e44946ee95e72242001c004822904b6477206fc31b0252001c85f91250012002c78d830f1d3a440c06f8ddd045209d413d83030885037e85f800b1e3655b4891858700c20d3c0b28cf70349008e05e8161031e53dc01140918f9228ea011d031217e051c0b08be1126a42fc818816117c2035451d90310f92494c23590bf0016008c23a9121223644940c980908177092c048c7291f5d02361878141278d021e23a8984810b14042c289b0809306bcab1400980125e1c0244009811a40c40248087224605440049093001606240c590bf20da44947f585010b0e0354042850322421ec4af387c71bba067a046c009212602349fa4087811a024400580870ab5022e1648208810f00248498049217e55b4818808b20da03dc0f78735010e062c7f580d50176000488982d302fe137205dd0bf0012424c045906d00924494ab69031029a0234048800b00c2162489095e71f5e377423191d681170024849808b020a016a004c009217d021e83681430636445474e95871469002604380090176116489240bba24202ec7f58049029a002c7069125088e001a05dc049010e0024045831b1e36037c05d9505090a0e8c1d640df88a2449205dc04906363c6c18c827d0755022622c845d22420ab488c4087801210fc0b080491f5e42fc1f8814d2bd220d2004c161011601240f780890122002c78d80df00123fac85f814d01aa021c264829108d63ebc1f89581006a00843ce879b0b0e1e2c892912306ea03e2043d0bf01aa05340b081ef011a02240489121041e021c05d829f004a11ac9e1879d0f1600dc0909030810f42fc7d783f1010d0a7e89090bf029a026400580bb00520fe427d829f20da1454891860f2aaa4984769429f81aa053407d94ed0cf61edc8ca9409180e444a148ca2f149e11f41b2420f88160556acb911881bf42fc045800b088a448402481ef011a022403d85892aea0584957814d001611147d780df006a4484a7a819f121a11043e58e6b13d6446424e912707a618345b040f9abb240c488c80f90781022e892808b001615a209cc04b0076100c735408ba24a42fc0458faf006a) (q (ReplayFast.packedGroup 6 0x8920e1c1851ae101b639183912e66234443d92350cba020437b85eb0032070c2e8967d00da24f40e9828f080e0faa0f1cd71019613ac6ba85eb030b273c64940cb9ae6032c7a181ce8197078c0658bb7030a35c464981d70726442c8d8933d0755078e0f18d75072e08ea065cc9303c635d46b9801919f60e5406541e383c635dc6b98135054235acb8785811acd08962ec8d6e830b06140e741e3834a15d40af41859ae608946ba8245030a33ec399834b09c2138c0f1424b86de2c42122cd6b0afa057a119c6bb0b360ac41578092844b1a443008a04839f001c588415f82de0e0c0af416f82de060c6e88d211ec6450c0b781cf09d60aea0e7c56b02de060c15d81351ba106c67a1800683070bc459a416f9a4e057e0038b34813f027c166815e813f027c2a2822503621c6c0b786fb02be1d6c2948b5703061cfc39d831b0bd62d5439982f304a22b540e78aea83072d6c5ab88af0f02060a04fc22503621c6c0b786fb0a52027c5bb823300622dcc2f5806d0e76356c457969b06222bda119c2252d45027e0b784d703621c6c37d815f0a5215fc1cb809f15ca2cb41229461269e2304567886f039d027e0af839703621c6c0b786fb0a8e150c29480310466027c122c2711d12189a119caf319722bc20d8c22502be05bc2a385430a8a2de43808b5915ea06c414e857f2f4e2cbc138809f813e47ea112c15f2c961514119415f82be15140188e610afe227a03ec5470a8601f4112415f848a057c2a3854300fa2ebc2bf8e45044b4a0411288b4848b057c0d8c5450362151c2a1807d16b2092c2b7970f0489092eb748244836315142a3854300fa4a041228b5882bf15140af8b7104962c6c0d8424b8a8a057c585829d16e22c740d8816f0a8a14a41258add056e2dc43918b5909ae0e6c8fb8b6a84972c545ac8b6b11ee266a0d8c545053a05bc5bc870103ce22a20afc8b10a8a06c4114838d036208a42f5816f0df614a400c806d07160e441aa815f15ed08a61109395161906c629481b11972065a0d8c54510560e320b7c545167e05bc5a086f704521c6c2a385430a5202740d88b3d0cda4a24590868b0ef2233c466886f0f021cec2f286bb097a4a8458841b18dee19fc19f806d003a2ce42f285d903622b420b7c2290a8a2cfc2a385430a524e541c3809d29661c442c78b39075a0cfc0b78b3c84670e5c1bd8e39075108a62a285470a862b9c0f88271013e47ec59a857f1641089603e96e880630fdc018408982ae05ca00dc01b0111083e00d841c83b3006c0ec420980360fca0f5c01b069907a600d82d8827b006c09e41e580360be2063c01b018d04d600d81348143006c05040678036019a0f1c01b0465077e00d85608327006c719417f8036242a0b9c01b135105a600d81e282c3006c4df415580362f0208fc01b124d046600d89a4820b006c3184103803610e2077c01b1465037e00d8a1881b3006c50640d18036281a05dc01b13f5029600d91848147006c4e8409f8036271a04ec01b1381024e00d893e80fb006c464407b8036024a03cc01b0da501de561940c803f007c085404d8b060a8402e401b809a01e403b807b00fa59641cb801a8123441c1879128809b0134068406d8e3651ac3a340318122027426f8157271e582439986970fc64e3c214921b0416027426f8157012618043a2806d2c8a12c44e59179289e184c21d843d061a0c0404480310586046204ed38f0852486c10587330d2e1f8c04f96090126000404e80f1139603bc4e195eb04a9027e28886db271e10a434b84fb0b96056c04f848726d20ed432080a2813f4a6c36d938f0b96027c990973f0d5e0f6427d80a3a572159c82b915322b241fc20183b102d1027e37486db271e486c34b96ab0f8210d4338849105fe09dc112409d8db60ccc2444091a71e10a490d820b0e661a5c3f185471216256a044c1ad141a0842042d74724360fdc1ea81df14b204dc94d406d87ee4c4a035c00715b9016620c941e809f13ac3b4404586ee0af467940438cca010a011c0fd00b204ea005c7bb0f6221843e3806b1da500260058f1b217e008c7f5804520da011c0a08091224600247d7803501b6013c89080852126029489285870a020224222862909e6115c22684530d2a446417f840d04ee01b476980a310be07ac91340898122448c02290bf0b0e002c28f8060810b008c7f5804f224242fc0048faf01b602749298091224601148368141001603ec0b98835087e111488d87a52a91013e0489123008a41b4005804f010a424a027c0912246104485f858b00123ebc06d804520da002c280806d0146041406f91108013024489190bf009e44842c58008809f008c04f8fea8013002c02780231fd655d400487bb10c21edc0489123217e01148368141008e002c89280890b0e01c4769400980463fac07380912246011483690bf001202ec06c82d7114a29b488a8e9d062603d481890932206555c8de8713116d03660489123217e0114836814101b102ee0489123008a41b40118feb217e062c2259092813b008c7f580bb013a1f240489123217e01148368141224a50ac89080e32b6902ee3d987c90122448c85f804520da05047d780db0176444408183f101be0362081d0bf008a2e3c83640bba17e3ebc06d87c9008a41b40a080a30339024685f8103282642fc022906d0046) (ReplayFast.packedGroup 6 0x69e0d381d3042f039c8a141d3834e11ac89f859908de074a0d3c1a700c2069c86785890b0e44fc8a0842503d3055c2a941a788d6433c09b81a70b12161c89f9143228210940f4855b1fe210cc67641a7826e433ca7b9041028e00dc23581a50346059410b851503d244f47f8846f030e44fc087821501d6272c676819f03de05843e681a72289085e398846b2e2a450c10b85db23c2459498d4217a27a147423784e12a6a44fa10acf3b01c2036c06a91131f723fc4aba9505089e116c1354177802a05da0f4c46b08ea074e63c913c809f450c063804e838707ec89441aba9ee043a089c4532df2469c2b840e78b1e031a02fc0e71e76090411c824921ea0ceca82899d04b60a6c137914500be1f5c8839139227a06acafb93ed286d044607180d5228644fca888ff080eb16248a195e7227d015e0889129029a4a4c0898057226e01d43d887c7171e475c0708fb90482444a02bc25b029a015c883830f03ea1f843e58b8f01aa062c7f8405784b609b402b41af835e08148ef825b00af015c00441bba19e44a40a680370f161f2c0ab8b8f20e906ce16082fc832b0cb462e82fc82f71cbc3998556814b0854052411b81c63682064c42527f9005e576811b06aa013c00b878d16b9005e00b8b6101922c0c23d88cd0f024c940bd411b81922c0c0bd839115da0ae43938b5112ba0692027c17b15ae1c0c064804f15522c0c1348aec819305ec00b8b6101924c8c56b870315da5e9c13897211aad03265768727002e2d8433f817b07161de446687810192517456b40c9802e2d8433f8aed0e4e0e2c3bc88cd0f0205ec2189728802f0b345818aed002e0e3c58182b90e4e2d44030804f02f6069438084d70afe467c5938aa90cda0aac92d81e8814306ec06481b1032a074c32f843f0afe2d6457580191602046c57580191602089c1bc835504e22e241c0945511a22d545a98397058a21ec339835f01420bac2f294c6832b06c406481d303861cd406481bb0cbe15fc1a3819525f61794461883f2ba60efc0d941e3813e07aa0e9c57f16b5070e064857f1669065632f819525f506ce5ac8a2916a506c627580c9036215fc5ac41b1870e03248d381b10afe51c45a941b18afe057a064c0c91662070c39a8e610192318459840c983622b9473081d303660d541ca80c8836706c459786f713450326116867f03622cbc0dd865f05d61aa42f285eb05162cac11582852d2a1f7c06481b283a706c459786f710cd06c66ab81b1039f15140f541b183622c8a0ddc43f0936125c0dd8b23013e22ca0e1c4eb165d06ee24b81b18afa2c920bec3f702d25914042417b809e2d92002c0e308de0012040c1bb02f62d2c0408a65014e5e3c5a28579164502065a7817b16960fa40be835501021994532829b044619b434a8b470dfe47f4919865316920f7c391868504aa06c41b48383060a4c341c5970882fb02045a386ff02f62d2c57f83910cda0aac63b8b4d246647945a440818cca05ec5a58aff0102182c53240818cce02047ac8354810302042ec8ad282f705ec1598b4515a62bfc0e183550722073c5a7817d06d213ac9028b4d234e0fa459988bd168d05f644d84eb02f9073e0bd81c306aa2bfc32e823f06a1070e0bd8ad303862d3457f84eb169e20f457441c398ee0e541bc85c9019a59020dec2c5014105ee1c181bd169a05f45748c77269e0af4218835504e22d1c0bd865b12c106f657481bd168e228c2ec878d169217944e78354837b349c2758b4f0dfe2bfc10f8ae8837731dc2758b4c83630a6c1119762830b00c4a534135800e1572019c033174e15f45d4403383762ed401981b106a900ce0c28bb103762ed427d8135174606f40e181972d821ccc9b583f7243600c45d08ba50a3a0edc0198205117a5bd45d641c397622e945d481350df617ac5c58033127a204c1849722837b516c5d541bb974a04d40dd8bb10cba1bdc3af88bb0c3600cc3a341bb9752516c5d5857f174601f603e822e830b15fc5d44135975204d42ba8baa826b2ecc0c2858303762ecc09a8a0e837700fc1aa418589d62ed2019d45b17562ea40c281970aea2eac39a857d174e07ac018857f0065061626b86fb0e6a2e2c2f58803108222645be81850a52031c104838909260bac10d41858b3e1c846ad873b06224f22065c6f90bde196c38d88d1119e21f443d886f0eea51b42d9819b170a523c4bb84d9081a06f41e54083842e020a022c045176e032c6ba81cf269e08ea065c1cf09d635dc0228bb701964d3c67d818528c222ec30d847b192506160228bb709d635dc37f878d1add01160e7818503a635d406581c31aee19740dd85e504b6011467d824b06a101160d6872f06621d4c3ad82bd008a0d2c102837f0bc20f3418541d3819606ec2f285ef1ade17640e741c3839e06ec06584eb1aea17bc58a8d6e8377324c0dd8cfb0722096c0658727003235d42758d77110a2c420ddc1c3030a032c34f8377057a324c3938b89119e10c46b79627102235d427580451aee06ec3978b8911a221f4b1d83251add070e0658c2b1926255c5c48d75119a13ac3c08d7713262c420c2cd71030a078c6bb81c31856074c1b88b1083a7078c6bb81c318561c0c6b880cb0cba1c8c33f930d0726324a0e1cd710196179c6b781c3086233ea0e1c0cb03c635dc32e8d71010230ac0e185e50bce)))) (q (q (ReplayFast.packedGroup 6 0x1483a8011208204fc01b80470046007c89f80210f161f2c0a44023802a433c01c8583000a41d40089041027e00dc0238e6b0042085489f4021802a433c01c8583000a41d40089041027e1014209840b227a451489c83b30046067c3e387b1114a53f427d8020804700442e29527021500560118015227e0044820800520ea433c07b80e30b12520c030800709f6022a011c015000a41d400890410046108420d913d004a14244524025a27244fc00290750f6e20ccab94023804a427400a913f219e038c00290750022410407b813f0046171403a806109f6569a011c025213a005489f90cf01c6450c011856b104e057401d4025a19e00448208171002a44fc071800520ea03dc09f802509f6362c0974025a19e00448208171002a44fc071800520ea097c3d5800520ea433c008904102e244fc0719129151644dc1879107024e06bc9494015a19e1094016804b01d6427400290751e76450c00a8fb9012e0044820813f004a13ec8cb855123b202cc21f857128fa1342025d09d0022410479d817701e500b601684fb000a41d4008904101ee04fc09787b10f8e433c02589e31f71012eaf39142805b1544008801f005a1c2ca3e9273232e134201dd129000a41d4008904101ee13745c7929300ae1f1c3d894fd061e26aa016d1432bce3ee4016913d2bb244e4af38fb9219e036c21280112082001483a8f3b0192154412f8735225200ec8a280211266014c9d58bcd08fa00241c29292807744a40089041000a41d4023840f040606ea016d0cf000a41d4008904101ee142466e94ec804b29b43d99253106a10fc2b44023922215aa008d0cf1e7600442c185890b0e44fc8a0842506e9004601180111e7606940d1816500c21cc417940238022056c0029075219e3cec01c802309f60484ab682f3005a03d484e851329da16fc89e87b722860374419858f2a4e44fc89c846f2b79008e00890cf0072056c0029075219e3cec090956d05e600b401280f5213a008c89e855f0a120374a76914328561edca93913f106655cc89c4023883605ec3b74021800a41d4acc90e3012100460f580050d56450483a90cf02823cec030851f2286004489f84192bb2005489c8fb9081a036c20b4011800a41d48a086ab0282038c2088416800b00140f5802100220182002c021000a00448678023299a2a5482085232139008686785872282162489f84250022160c0f440058022433c00285890b0e44fc8a1914102ae0322002c011034e433c002914102ae008c02a919710a6154c4f88421084a10a489e9139227e4514025803b152a04ec0e9909d005629d4010820103ee3fc48898913220d01560029141219e00e402f80550836055c00890cf1e76533454a813b18f201fc820909d005a00940838109061a05ec1bf8eaf09ee510c00d83052525017e8678039000a450401181570022069c89e804b00be44fc20294cd152a04ec0e99041213a00b40cf87d1006e00843e387cd087e39ac7f8882d10925a440f784a922720ec422083e31f7217b452684292289017e0028215228100e6071805f227d008e0088a950355001629481eb219e053c2948011034e068c1fd94cd2e2a450c011913d080e13fc5dc885910be20b442483e707c20ebca9a8005227d008e98291b922ca4fa4a65837e8023433c79d8147004645042c38011227a146c28c803900ce068cb8a919902ca03f40d682f50ea1019e86780232282161c0a381a48073433c01191410b0e051c27d81a7007210fc033913f08aa114c53d801680cf053c071853b03460b9a01cc0112b2e44f2008d0cf004645040a78587028e13ec0d384071da6216442d882d24a626141f09139075e004401c913f083e0f44867843f08aa114c7dc8a7b1c5900e627d81a70046450420390cf029e051c2c38ed310b220b41f383e1075e261489c885f1092001607180050952128c2f6843f2d1a4512011c515227a144428b8157028e13ec867803903a603842c4913f228610942ad80eb0046100c089913880471cd40258157219e008c8a2874b017644a400481ff19220fd45524023884a012c0ab90cf1e7601cc894802300ce410400f800904022a62039c5e5063601cc3a781ad000d03ae06d81111f7101ce101804b034e433c0398c91106e444c1f380f114ce173488340e1828e06940d181650a92069c8678217227e061c84e81ab00423fc4075818d0272038488980d1074d04e610b913f02ae069c86781870356051c28a913d0a2e144401c81a5034642740108ff1139607bc0758165009639ac09c9143081244e48a2845302c209820c3c217227e069c86781871fe2450cab695e7057e410210bc147034a068c0b281a709f6145489e85170a2200e486780e3042e07bc0ef84932c8a089465381ab000e06241a59137071e344a01ccf3b006e00e482090f505d2466210bc4050096087a0a3c4fb034e433c2c18217227e16640718515227a012c202821b208200dc0a38227043f59ac039843f106e087a113c2170b32150c0ab81ef00f6433c10d9041028e085c2cc8515227a44fc2c184fb044a06ac037818901da0ea2112c405034e433c08d87d10f8e10fc416821fab7a563489c83af2d21086e10b85990a2e3cec17942158b1e450a0e9c157219e3cec0a681472252008c820405f81c2036c06a821522263ee47f884ad00bd) (ReplayFast.packedGroup 6 0x10437b886f2d860c6c38d85eb06a6054433f88872d76101c2e881f50cba01b452e80e501d601dc1c58369074d015632e867f0dee006447588e700da0d542f5859f11322304467967d05d61d843a3828b09260e2c1a086392eea11b4572402f83ea00ba00dc75b06fa006a018cc7f0e0e041c018819702fe340c183819e806300c434f817f030e060c9c7921b0192109c105930301ce12dc061403199fe00c42be83e88063341c0c38cff0aea340425a811f0bca0614684817f1a06061c0838031271e0212018c187020e341c0bf8d030cc21bfc02a82a30d6203bc0198d01139e183c018819680ab1c9c03280cd00661a341c989cf261a065c1b4860300aa020c1d640cd873203340b48218830b341c0c38185171200cc1558399019a0a043008a20830b05fc6819201020d05fe0bf8d09030a1c1a0bfc17f0bb2069c08386f70346065c2fd97a71a0d05fe08386f70e4e30640d58d070cba19fc0d3817f2619069e0c38393034d06ae31b8d01188e061a0d3d7210065068e3c685d90c5e00ca0cfc1851a11061e67c857f19fd06160f5854503070fb41f4417f86e22be20bec001127505ee0ad8172809f1cc43a6870d035a570c8cc804f2e76176c28e404f927616540d2402d809e00b20bbc04f084505c60278cee82db013c4dc4165809e1a820b0c04f1c8d055e02781da82ab013c53f414f809e2a9a0a4c04f1551051e0278292828b013c5bc413f809e2d6a09ec04f15ed04ee0278b408273013c5b94131809e2cc2097c04f163d049e0278b76822b013c2b54113809e3812088c04f1c4104260278c16820f013c68540f7809e2db207ac04f0add03ce02a803124364e3c09b8209041605fa03fc07f0b2900be02381430f11009eb40816d0279006e0178027003503ae33f82530d4903861cb842b036a076419689551d29037e2f285ef0bb201f2068c66116d101de32e8076802b092411c80148197109c1f2833b099d030e0498594809f592c003804e80d7252ca2c83931901013e630806b009e015c5d7404f809e13aca59856518c209ca027c0df0186032c027977101ce0344b4a404fa72a037c061876b009e5a5206fc0cb188e030e0658669087e0e1c06140cba72a1c440658b690cc6167459e806b035a014c37a871b18c22d5c110842f09ae0e1c33b82b70f2259dc3ed822306a9032e9ca806b0362318411080cb2f0a5c841aa40cb80d64e540d6805303621b6c38880df18c2088415b88cd01965dfc5a9969b0afa2d9c0c28b4681973184110806b035a014c3888b390306240447e80ca81bf014c06f8b390bde522c44c886f2c522b9a06fc5752de62d4a03ad56d024253dc160818f032a2552035c06b2912001c035838709d648140b2857516b101ae275806b00ea3184585407598c201ac275800705920a32035c2f1059e01d427580df2c9601aa06fc369067a0dac33b94b30afa030c073808101a3027c1044085860e065a03eccd101a233140428ce70aea15fc66d807d195103462be8cd0810b037c0798cdb010a22ec57780e126da33a406883bb19d5021604280f319b5021657780e126da33a430d8085071621d4668857f195203d45cb97851912318467586f701d503d60b485cf19c903aea3088bb0c36230443788c310f619741bb934f172e03ac0798cdb26da33a4216838b02aa0b2c67240f38aea3342075caef01c3139466240858cfe1d1c90e877919d233943928cc519a215d42bf8cdb195205a40be84b70109037e0038aee81a30bc457740c98062082205dc1eb0c1e0182059c15b0c75025e2bc8e608123001c029408b91ee538c14e407f82e6165a03ac387000901ce10484c5098601e2038c2a106720cdc03880df2b320822038c33901be08ca033c4eb014e15ba02fc38f05721c9c432405395aa014c02bc575002d01561fb80310a3d014e0298ad50afa2b4c04f80c680a72b542ba801715aa15f4569804f813e1652025c38300930cc415583ac807703dc2ee40398dba30d2008c0f10021003e0ef800e806f10547f7402d95c22b2c1b68af6804b0284139401b81b2006c1de80a28047001c1c18cca80431b7c3748520803f00049b0401586765412002c00501d6433a008c6ad06ca113c1d24005802a45040028587219d001600a80050d56008400a9141000a41d4008904101ee007c0db8021003e00548a0800520ea004482080f7228605140638cf6803f00548a080110822007c89f4021802a450400290750022410407b813f006e3cdc010802309de13a4012913d080e00b43d487b510ba57e408a81310a7e0ad429c8943064207f493e402d802241040029075027e1f2c0cf90ce804b00548a080112082001483a80f7004a04541648015009d009600a91410022008401197152082450cacb8453227e10440029075027e1ebc43080c71da5008e00290750022284c8204021802a00143554015800a41d4008904101ee04fc79b80150b06433c01c80210046520c0cf87c70f921ec43d388a529fa247c27d84d50e120ad418e931f22521fdcacc82db03fa4512011c025004644f2012c0150022007c89f85c5004201c486780390b06001483a904101ee04fc23785090efa04bc7f887b72aea212429e402380221714010841b0046090407680d1038643d2011c021001207cc10081f9220e451402490f48043005486780390b06)) (q (ReplayFast.packedGroup 6 0x1bc12082fb000d002e005818b00120e7c00283a10732001c0308189040e004405982a500e9004600382c900c20aacab680bb2bce01f41a48437006a0604057906721b642d4206802e801703fc155839f074255b400580f1072e02b400381890042147c9db828705fa11f41c2400baada001c9b0860f07f500261cf8005074243240048295226605d40c090991f66062c0c495e72ada28fc4a6912f041229c407c913080130e8479590c900663ecc07683970016062c0c48fef147e41bc06a819d0f8e1ec4013912d001253b400689e5124a11ac897804b00a607ac008828680a70aac04f8058804f03540ce87c70f6211d428489e5001a53b2005c0270742432484c800b20de06347f780d50132014c03289e5278638fc3ce879901fa533441087c700b613ec0d0912d0b06021c2c6912a80cb11ac23a8c792259014e1d090c9226207ac2c3801680170e848648141025242640198fb31e56063cb3f800b00a61f1c3d88a6d0a1244b424284830749014e1d080331f66432408d912f2266116415582dc801743240a0913103d6112c2c38501001500ce1d090c901b6014c01981a080a7009c1d090c901b60e7c002818100f244bc02982af0b06161c8999131022e022481c8e3f20de02f427d855080a703c42c18587226644c408b84d11c7e10fc05a4027874243241cf8005004e3ecc0c080db00a6067471f94f7147d014e8648fb301b60604019c7c924a6545c0589099012a062c7f74027854a0904076839f0742019402980332dc20bf4013814b00d7056c04e4065812607aa029c24107420e5c1cf800500a6052c17e814880a703b40ef80608067001c2c1839700e60014029803d00960a94154836d02ca077c08a893a80630214018816500660454042803102ca019403880c700d60f0cb58810e80d753dcab6953d03660e840c8406582ca00ce0858a7b1cb6332a018c085006200141b788c504ae197414b83552ea623343c0828880630214002803d00ca18b40d6828b00660a7464682a5052e0aa40aa83570d1a2e2443388d1119e233401887eb0f0219e4a299325013618ac6aa8239016e09942e1881f22da3134a6181d1014a34dc06c81930372047408140338c5a0a2c33f9461240622ec30d829700662e2406f8c8e80cb02143168065052e01aa04dc08514f601c603780dd000a53dcb41956d06920bf406393b700e20fec1b782470aee34e2042c92b06ba06cc1d085ba81070e9c03983aa8103007c4ef407d88a626da03cc589219101ce039837902ce012a03ac93b02e62732039c073022a0e0c003893b017e0aac2ae407382ce005a018c03106de05b2038c15707f500e61988006804f052c21480388037009c398801a80cb377c640404b8012020200ec007073e0e8403a96e100dd002603883c5001200f41c7883d00a60e0c02581592f4e1c042be816e801300f40398355003a2bd4ae282b900ca01f41c887250d1a1de446681650b6a014c1c18781119e2004468887b043a13ec00483ad06360cbc18b8315025603ec0f981d703aa2dc408c88c50cba0a3c041819b09260824b029325266e01e2041c91d124217942ec8b6b0dfe2f5c2f884db013646a200ec06500fa00f4039835507221c943468779119a05942da80530706233c43780190dee0eb418d801d0e7a14a406f820903ca231203ec03d00e60d541c887250d1a1de446681650b6a014c3c088d110f60a2c15588c50cba2e142f285d9264a01e603e801916d501ceb90807280ef0a5c9d98695020a0b82039c5811cc1019e32e80d0808b0114033806c80e315f409f406d802e15d409f4067807a019c1aa832b0096251c029406780ce020434a86532d4a185430b86010cda1efc1ac829908f201e40ef88aa80cf0114032c577002d011601e82a1014e020403382ab00e20eb41b48065025e01146018ae280cb0aac0338071075a0da4032857d0b022bac6018c3b16410196150813d0e4a0ae403280f7110205da032c06d00e6054c032406d8a520cd409d40658b3a029c09780730eaa179433a813a807b15cc00b803d06ce073c040403d8ae6005c1148b0b00da1dec0328493096a2c2433f803d00ee0a0c19140658ae6005c032820880db15cc00b806d041212b43bd406d8ae6005c032c09f064500f60328735004a01b402a8053007a020439a81610d3e0a24460886f03e2006406f9190807b1cd40b0869f051222ec30d805500a6020c01e8746810701b402a8053035a020c0208733042203d47b6408386d2015402986e90dc60d84020869707ee071c5ed80a280db058402a805306d202ac57c8afd25f6230c46088bb10f62144437861b010601b404040839ed20b7cb33406d8e3619fc3bc886f11e623bc37b828324560664901819b0e7a005c0a88533092603941e380c903810156032836d0442015457c80a115fa4bec53b88c1160a2144437867329520204141834280ab01941b68055032e01b457d871b0cba2bf4041801719ee15dc0cc82830101020e9b5832280db01941b6857a80cb1cd40b240558b96015437e865d00ca4c9cb61406585920c7c0164055827201b402a82290bd61c6c39a867f072e04fc09e8065139e014c1aa831f155e4bc42bf83db03a22e64098406d827217ac39a86fd00a6019609e8165139e0bba02ac0190279010633f801911ce23ac57885eb00aa) (q (ReplayFast.packedGroup 6 0x28441fd4009801600a400880091106093a008c011000f002c0178005000d004608a8022801700442c1805d002a004400994a3000e002c9fa8121020207ac0c78543001a065452680dc802b53dc005c00b00220b1c0008583007e0054063854301ea004ca5180b9039201ea00ac0130b2e0042009c01101ce008c00881eb01ce55b4006810a8023045400a80110026008c2a880bf1502042a00ac93b00220fea009c01107f624ec0088a7b017e0184b858f29001d004600680390011003e08a89cc8017003403740038026003c0018397039e005c08a817d0015000e00780030001003e007803d04fe005402b400f9a4e001c008400d87060de40004005803200a41c1801f001200740168027041100060038091009600141b4803706aa00340128001039e005c00780210832109c28f8115009d00860108016801f073c14b97210732003c010c1151389003e010800f018a035a012c007009600140488369007a003401b835504460a5cb90839902ca398401283630d0222ec30d8031013e082425d84bf006a04dc03d81e102f201040f34031802e02fc04180330c1d003601b83552e420e640068031012e005a01bc03d04b60cac8b991f3118e235401b8031007a096c195917323e62354bc18bbe806300c4025403786c652ec09e40358322048c29b810d0da900160028007012200f41b68035000e012c048803d06da01540a281cf00d900d6025803102c900ce0479405001d00c63988030801b01dc0064031808a0032017c04d001900b60f2800c80570124006402985560032013c7570019008634f941e803f30dc006401d854e003200dd29f00190066336800c801f1a7c2674003803e000a006c00f0b06003400c81e3039e001c69381ca80330174009c04b00230e5c1bc800a801f003c00685750349003e0af800d8022003400c8d27001e0dbc009400f92da003a00cc135001d004600880138aba003a008c00d001e4e1445d861b000e004c0088b890aea2fb2009d34f002600460088cd48027003c006805f12d900462ba800e800702040018e58801300241d6400f801e0044009401583c6012a005c00b0751004e0f1825c8023003c003805d1a4e001c9b6829d001a0bb42bf8011195a32341b78e3d02c60d5c021949b046d00469b6829d001a006406080f3032e0c1c0d18d40801f003438083fb002e0184003801b1a9a0dbc61c400d828e00340e7829d03d6150c2a38171001a03840038126801b044c2be811080170a5c00581e3022a0d54004800b03c6005c00191470656000c8a38231037a2f1c014910f04c63ffc07480cf08764dc449d400b9cde012c00482130016003419c807e801b012c004921100170454063815d01ce000c109816b01d2083c693854080130e9c001c011000627d4106800b07420e2c145839705520aac0258137001e027400481cd118a059403382571d02179404583ef2bf50026001801107420e7c0058397009604dc10682a9001e001401e802d0032053a001c01d002209041558297001207b4106800b073e00141d08021049a000c77080151f3e3f7c01a809501a602c423587950f521ed42e08133203e13ec00690eb00264bbc245962b07720e12009c42900d50036023820313d608f4872817b21cd000e0238241171e1f1c3d887dd001a3dd40158a6f025a508c001801308d6009c27d81f503ba48a42e583dd08020ffc7e1402b861e009a006c7c924a61f1c3d880b1001a02540968205006d008600e801104820a5c106800b00120e7c002818b004201a401580db0d363e4c1028fa9061e023401d87b11f0e1f1c0bd8437034100ae00882410042296c034818b003a08d412182a9052e00240f6820d00160e7c00283a11dc2005484390e5007603ec19d901f2b12033c0bd80a925b207ac0654021831600740088241052e002c00483a1004200547cf908701f6545c922812c804300847c98063004f08147d44021971e1f2492987c70f6202c4394800d025a0c3c102908c803b0044120800903da002c8338f8b01b606743e4925301621ca404a905d03163f5200ac9f51b5d00461cb8297054a00241cf80050742007400890672156050c16881fb002a0c9c40288070f621f540df8013025900566d785e3004100460158009003a00540c582ab052e0a94005839f074200bc0088026805f05348348fe101aa2e3c3e3802f21da0c3c5378581284500be07f85e3024900ae00e80150316002c004839f000a0e8417d802720d23f8455c9026803b062400ac2ab002a00461cf83a105fa1bac008401580120e7c00283a1002a00740139069061e43b4133802b01220b4c0929026804f00241cf8031000900860198004803b002c004839f031a466400e90872156407c3de88e90352280200ec0050062007200ac2ab052e002c004839f000a0e2c1458015031a46640138021003b42247f08a89204d00561cf800505560a5c005800907160a2c01980211dea41a4844801d005e1b0c0718fa5002a43f2010c2d1182604246058c0d16f619fc10e8020806742ac018c2d1012100be83487ab2111009e80f908700a242aa010c1fb029a0c9c40387d5038a4ec438a87e704c9007685590691fc23a34844400b800e0e7c00580dd04820e7c1d082fd0dd60aac008c39d0061002e005858300ba07ac2a385430039002e1cf83a10016) (ReplayFast.packedGroup 1 0x182c7001a002c00080110056001c00489f3000a003c1fd4009801201ba003c00b00520ea400580110316006c000802b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34413 : (runProg 6 (evenMask 217) (s34413,get4 s34413 0) p34413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h79 h80 h86 h91 h96 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s34413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R (R Z7036 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R Z4513 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z5304,Z1818,Z1818⟩,⟨Z2697,Z5808,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z165 68),Z3783,(R (R Z7292 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1177,Z4662,Z1177,Z1177⟩,⟨Z2013,(R (R Z5421 u91 91) u106 106),Z2013,Z2013⟩,⟨(R u53 Z2809 53),Z6130,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4011 u78 78) u106 106),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1338,(R (R Z4818 u78 78) u109 109),Z1338,Z1338⟩,⟨(R u47 Z2196 47),Z5525,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2952 57),Z6426,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z666,Z4298,Z666,Z666⟩,⟨(R u86 Z1535 86),(R Z5200 u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 (R u47 Z2418 47) 63),Z5687,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3331,Z6739,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3620,Z7087,(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R (R Z4557 u106 106) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),(R Z5332 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2717,(R Z5833 u109 109),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z207 65),Z3835,(R (R Z7387 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u96 Z1216 96),Z4702,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2051,(R (R Z5454 u91 91) u106 106),Z2051,Z2051⟩,⟨Z2865,Z6208,Z2865,Z2865⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4039 u78 78),(R (R Z7677 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1403,(R (R Z4849 u78 78) u106 106),Z1403,Z1403⟩,⟨(R Z2238 u111 111),(R (R Z5543 u106 106) u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3003 57),Z6510,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4342 u91 91),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1637 96),Z5223,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5719,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3388,Z6796,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,(R (R Z7136 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1114 86),(R Z4584 u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1937,(R Z5373 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z5866,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3876,(R Z7438 u80 80),(R Z303 u15 15)⟩,⟨(R u121 Z1271 121),(R Z4778 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,(R (R Z5473 u91 91) u109 109),Z2072,Z2072⟩,⟨(R u57 Z2916 57),Z6274,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4221 u109 109),(R (R Z7762 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1449,(R (R Z4866 u78 78) u106 106),Z1449,Z1449⟩,⟨Z2268,(R Z5561 u109 109),Z2268,Z2268⟩,⟨Z3086,Z6581,Z3086,Z3086⟩⟩,⟨⟨(R Z887 u22 22),(R Z4382 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1723,Z5256,Z1723,Z1723⟩,⟨Z2607,(R Z5754 u106 106),Z2607,Z2607⟩,⟨Z3451,(R Z6865 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3732,(R Z7191 u80 80),(R u4 Z149 4)⟩,⟨Z1137,Z4613,Z1137,Z1137⟩,⟨Z1972,(R Z5393 u109 109),Z1972,Z1972⟩,⟨(R u53 Z2758 53),(R Z6016 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3982 u78 78),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u4 Z351 4)⟩,⟨Z1313,(R (R Z4799 u78 78) u91 91),Z1313,Z1313⟩,⟨(R u121 Z2123 121),(R Z5491 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,(R Z4254 u91 91),(R (R Z7848 u64 64) u128 128),Z599⟩,⟨Z1496,(R Z4885 u78 78),Z1496,Z1496⟩,⟨Z2313,Z5581,Z2313,Z2313⟩,⟨(R (R Z3180 u61 61) u64 64),Z6682,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z950,Z4410,Z950,Z950⟩,⟨Z1787,Z5279,Z1787,Z1787⟩,⟨Z2663,(R Z5776 u106 106),Z2663,Z2663⟩,⟨Z3501,(R (R Z6958 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3583,(R Z7053 u80 80),(R u1 Z9 1)⟩,⟨(R u68 Z1004 68),Z4520,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),Z5310,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,(R Z5817 u109 109),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z169 68),Z3789,(R (R Z7319 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1181,Z4673,Z1181,Z1181⟩,⟨(R Z2025 u111 111),(R Z5425 u91 91),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2819 53),(R Z6153 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4019 u78 78) u109 109),(R Z7601 u46 46),(R u65 Z428 65)⟩,⟨Z1343,(R Z4822 u78 78),Z1343,Z1343⟩,⟨(R u47 Z2207 47),Z5529,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2956 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4304,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u86 Z1544 86),Z5205,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u47 Z2463 47),Z5694,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3352,(R Z6760 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R Z7103 u46 46),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4565 u106 106),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u68 Z1864 68),Z5337,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z5840,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3841,(R (R Z7407 u46 46) u80 80),(R u65 Z214 65)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z4714,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2055,(R Z5458 u91 91),Z2055,Z2055⟩,⟨(R Z2883 u64 64),(R Z6220 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z493,Z4190,(R (R Z7696 u64 64) u128 128),Z493⟩,⟨(R Z1419 u32 32),(R Z4853 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2242,(R Z5547 u106 106),Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R (R Z6530 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z811,(R Z4350 u91 91),Z811,Z811⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z5227 u109 109),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5725 u109 109),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,(R (R Z6817 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3692,(R Z7148 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1118 86),Z4594,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z1949 u46 46),(R Z5378 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2744 117),Z5962,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3880,(R (R (R Z7443 u64 64) u80 80) u128 128),(R u79 Z321 79)⟩,⟨Z1288,(R Z4782 u78 78),Z1288,Z1288⟩,⟨Z2078,(R Z5477 u91 91),Z2078,Z2078⟩,⟨(R u57 Z2921 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4228,Z7797,(R u4 Z560 4)⟩,⟨Z1458,(R Z4871 u78 78),Z1458,Z1458⟩,⟨Z2276,Z5566,Z2276,Z2276⟩,⟨Z3094,(R (R Z6598 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u86 Z901 86),(R Z4392 u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1735,Z5262,Z1735,Z1735⟩,⟨Z2611,(R (R Z5762 u106 106) u109 109),Z2611,Z2611⟩,⟨Z3470,(R Z6879 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,(R (R Z7214 u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1155,(R Z4629 u109 109),Z1155,Z1155⟩,⟨Z1976,Z5399,Z1976,Z1976⟩,⟨(R u117 Z2781 117),Z6036,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3990 u78 78) u91 91),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R u68 Z366 68)⟩,⟨Z1322,(R (R Z4804 u78 78) u91 91),Z1322,Z1322⟩,⟨Z2140,(R Z5496 u91 91),Z2140,Z2140⟩,⟨(R u121 Z2940 121),Z6366,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4270,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1500,(R Z4890 u78 78),Z1500,Z1500⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5654,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3201,(R (R (R Z6697 u46 46) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R Z967 u91 91),Z4416,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1793,(R Z5285 u109 109),Z1793,Z1793⟩,⟨Z2668,(R Z5781 u106 106),Z2668,Z2668⟩,⟨Z3539,(R Z6978 u46 46),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R Z7070 u80 80),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),Z4529,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R Z5320 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2706,(R Z5823 u109 109),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z173 68),Z3806,(R Z7339 u46 46),(R u68 Z173 68)⟩,⟨(R (R Z1203 u22 22) u32 32),Z4683,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2029 u111 111),(R Z5429 u91 91),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2833 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z440,(R Z4025 u78 78),(R (R Z7642 u64 64) u128 128),Z440⟩,⟨Z1352,(R (R Z4839 u78 78) u106 106),Z1352,Z1352⟩,⟨Z2219,(R Z5534 u109 109),Z2219,Z2219⟩,⟨(R u121 Z2977 121),(R Z6478 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u111 111),(R Z4314 u91 91),(R (R (R u79 Z754 79) u80 80) u111 111),(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨(R u63 Z1568 63),(R Z5213 u91 91),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5702,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3359,(R Z6775 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R (R Z7117 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R Z4570 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),Z5357,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z5845,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z249 u22 22),Z3860,(R (R Z7419 u46 46) u80 80),(R Z249 u22 22)⟩,⟨(R u96 Z1228 96),(R (R Z4769 u78 78) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2060,(R Z5462 u91 91),Z2060,Z2060⟩,⟨Z2904,(R Z6234 u80 80),Z2904,Z2904⟩⟩,⟨⟨Z517,Z4206,(R (R Z7726 u64 64) u128 128),Z517⟩,⟨(R u96 Z1433 96),(R Z4857 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2254,Z5552,Z2254,Z2254⟩,⟨(R u121 Z3028 121),Z6546,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4361 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5231,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,(R Z5730 u109 109),Z2581,Z2581⟩,⟨Z3422,(R Z6835 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3710,(R Z7159 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1124 86),Z4600,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1959,Z5383,Z1959,Z1959⟩,⟨(R u117 Z2749 117),Z5978,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z334,Z3884,(R (R Z7457 u46 46) u80 80),Z334⟩,⟨Z1299,(R (R Z4789 u78 78) u106 106),Z1299,Z1299⟩,⟨Z2082,(R (R Z5482 u91 91) u109 109),Z2082,Z2082⟩,⟨(R u57 Z2928 57),(R Z6310 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4234,(R (R Z7811 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R Z1471 u61 61),(R (R Z4876 u78 78) u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2289 u106 106),Z5570,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3101 u128 128),Z6634,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z917,Z4398,Z917,Z917⟩,⟨(R Z1760 u106 106),(R (R Z5269 u106 106) u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,(R (R Z5766 u106 106) u109 109),Z2635,Z2635⟩,⟨Z3475,(R Z6902 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3759,Z7248,(R u4 Z157 4)⟩,⟨Z1163,(R Z4637 u109 109),Z1163,Z1163⟩,⟨Z1984,Z5404,Z1984,Z1984⟩,⟨(R u117 Z2785 117),Z6078,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3994 u78 78),(R (R Z7511 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1328,(R (R Z4808 u78 78) u91 91),Z1328,Z1328⟩,⟨(R Z2157 u46 46),(R Z5501 u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2944 121),Z6394,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z653,(R Z4281 u109 109),Z653,Z653⟩,⟨Z1519,(R Z4895 u78 78),Z1519,Z1519⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5667 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3207 u128 128),(R Z6716 u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4481 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,(R Z5290 u109 109),Z1802,Z1802⟩,⟨Z2678,(R Z5789 u109 109),Z2678,Z2678⟩,⟨Z3548,(R (R Z7000 u64 64) u128 128),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R Z7076 u80 80),(R u1 Z18 1)⟩,⟨Z1018,Z4542,Z1018,Z1018⟩,⟨(R u68 Z1851 68),Z5328,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2713,(R Z5828 u109 109),Z2713,Z2713⟩⟩,⟨⟨(R u1 Z186 1),Z3828,(R (R Z7352 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u86 Z1211 86),Z4694,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2036,(R Z5448 u91 91),Z2036,Z2036⟩,⟨(R u117 Z2845 117),Z6182,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z464,(R Z4032 u78 78),(R (R Z7666 u64 64) u128 128),Z464⟩,⟨Z1367,(R Z4843 u78 78),Z1367,Z1367⟩,⟨Z2230,Z5538,Z2230,Z2230⟩,⟨Z2999,(R (R Z6490 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z771,(R (R Z4332 u91 91) u106 106),Z771,Z771⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5217 u91 91),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),(R Z5710 u106 106),(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3382,(R Z6784 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R (R Z7127 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1105 86),(R Z4579 u106 106),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1907 117),Z5367,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R u53 Z2736 53) u61 61),Z5855,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u86 Z270 86),Z3868,(R Z7427 u80 80),(R u86 Z270 86)⟩,⟨(R u57 Z1248 57),(R (R Z4774 u78 78) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2066,(R (R Z5467 u91 91) u106 106),Z2066,Z2066⟩,⟨(R Z2909 u128 128),Z6254,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4216 u106 106),(R (R Z7747 u64 64) u128 128),(R u79 Z532 79)⟩,⟨(R u96 Z1439 96),(R (R Z4862 u78 78) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2261,Z5556,Z2261,Z2261⟩,⟨Z3072,(R (R Z6566 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z859,Z4374,Z859,Z859⟩,⟨(R u65 Z1698 65),Z5249,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2600,Z5736,Z2600,Z2600⟩,⟨Z3428,(R (R Z6847 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3725,(R (R Z7172 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u86 Z1128 86),Z4609,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1965,Z5388,Z1965,Z1965⟩,⟨Z2753,Z6002,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z341 4),(R Z3942 u109 109),(R Z7466 u80 80),(R u4 Z341 4)⟩,⟨Z1309,(R Z4793 u78 78),Z1309,Z1309⟩,⟨(R u57 Z2095 57),(R (R Z5486 u91 91) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),(R (R Z6336 u46 46) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4244,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1479,(R (R Z4880 u78 78) u109 109),Z1479,Z1479⟩,⟨Z2293,Z5575,Z2293,Z2293⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6652 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z938,Z4405,Z938,Z938⟩,⟨(R Z1764 u106 106),(R Z5274 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2658,(R Z5771 u106 106),Z2658,Z2658⟩,⟨Z3495,(R Z6934 u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,(R Z7274 u46 46),(R u68 Z161 68)⟩,⟨Z1172,(R Z4644 u109 109),Z1172,Z1172⟩,⟨Z2004,Z5412,Z2004,Z2004⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6106,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4004 u78 78),Z7544,(R u1 Z392 1)⟩,⟨Z1334,(R Z4814 u78 78),Z1334,Z1334⟩,⟨(R Z2162 u46 46),Z5521,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2948 57),Z6406,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z658,Z4289,Z658,Z658⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z4901 u78 78),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u63 (R u47 Z2409 47) 63),(R Z5672 u109 109),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6732,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u4 Z982 4),Z4501,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,Z5296,Z1813,Z1813⟩,⟨Z2690,(R Z5794 u109 109),Z2690,Z2690⟩,⟨Z3564,(R (R Z7021 u64 64) u128 128),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,(R Z7038 u80 80),(R u1 Z5 1)⟩,⟨(R u4 Z990 4),(R Z4516 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5305,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2698,Z5809,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z166 68),Z3784,(R Z7297 u80 80),(R u68 Z166 68)⟩,⟨Z1178,Z4663,Z1178,Z1178⟩,⟨Z2016,(R Z5422 u91 91),Z2016,Z2016⟩,⟨(R u53 Z2810 53),Z6142,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4012 u78 78) u106 106),(R (R Z7577 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1339,(R Z4819 u78 78),Z1339,Z1339⟩,⟨Z2198,Z5526,Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z6430,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z669,Z4301,Z669,Z669⟩,⟨(R u96 (R u86 Z1537 86) 96),Z5201,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2454,Z5690,Z2454,Z2454⟩,⟨Z3337,Z6740,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,(R Z7091 u46 46),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z4559 u106 106) u109 109),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1860 68),Z5333,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2718,(R Z5835 u109 109),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z208 65),Z3837,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u96 Z1217 96),Z4710,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2052,(R Z5455 u91 91),Z2052,Z2052⟩,⟨Z2878,Z6210,Z2878,Z2878⟩⟩,⟨⟨(R Z490 u106 106),(R Z4041 u78 78),(R (R Z7681 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1404,(R Z4850 u78 78),Z1404,Z1404⟩,⟨Z2239,(R Z5544 u106 106),Z2239,Z2239⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6514,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4344 u91 91),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1643 96),Z5224,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5721,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3390,(R Z6802 u46 46),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3684,Z7137,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1115 86),(R Z4589 u109 109),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z1945 u46 46),(R (R Z5374 u106 106) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2741 117),Z5869,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3877,(R Z7439 u80 80),(R Z306 u15 15)⟩,⟨(R u121 Z1279 121),(R Z4779 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2073,(R Z5474 u91 91),Z2073,Z2073⟩,⟨(R u57 Z2917 57),(R Z6278 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4222 u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1450,(R (R Z4868 u78 78) u109 109),Z1450,Z1450⟩,⟨Z2273,(R Z5562 u109 109),Z2273,Z2273⟩,⟨Z3088,(R Z6585 u46 46),Z3088,Z3088⟩⟩,⟨⟨Z888,(R Z4384 u106 106),Z888,Z888⟩,⟨Z1726,(R Z5258 u106 106),Z1726,Z1726⟩,⟨Z2608,(R Z5757 u106 106),Z2608,Z2608⟩,⟨Z3454,(R (R Z6868 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3733,(R Z7195 u80 80),(R u4 Z150 4)⟩,⟨Z1146,(R Z4622 u109 109),Z1146,Z1146⟩,⟨Z1973,(R Z5394 u109 109),Z1973,Z1973⟩,⟨(R u53 Z2759 53),Z6022,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3984 u78 78),(R Z7477 u80 80),(R u4 Z352 4)⟩,⟨Z1315,(R (R Z4801 u78 78) u91 91),Z1315,Z1315⟩,⟨(R u121 Z2125 121),(R Z5492 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z6350,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z609,Z4257,(R (R (R Z7851 u46 46) u64 64) u128 128),Z609⟩,⟨Z1497,(R Z4886 u78 78),Z1497,Z1497⟩,⟨(R (R Z2320 u46 46) u61 61),Z5582,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z6685 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z956,Z4412,Z956,Z956⟩,⟨Z1788,Z5281,Z1788,Z1788⟩,⟨Z2665,(R Z5777 u106 106),Z2665,Z2665⟩,⟨Z3503,Z6964,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3585,Z7058,(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),(R Z4521 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R Z5313 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2703,(R Z5819 u109 109),Z2703,Z2703⟩⟩,⟨⟨(R u68 Z170 68),Z3795,(R Z7328 u46 46),(R u68 Z170 68)⟩,⟨Z1182,Z4674,Z1182,Z1182⟩,⟨Z2026,(R Z5426 u91 91),Z2026,Z2026⟩,⟨(R u63 (R u53 Z2820 53) 63),(R Z6154 u46 46),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4021 u78 78),(R (R Z7604 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1346,(R Z4823 u78 78),Z1346,Z1346⟩,⟨(R u47 Z2208 47),Z5530,(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u121 Z2973 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4305,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1553,(R Z5208 u91 91),Z1553,Z1553⟩,⟨Z2472,Z5695,Z2472,Z2472⟩,⟨Z3353,(R (R Z6763 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7106 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R Z4566 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,(R Z5353 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z5841,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3854,(R (R (R Z7410 u64 64) u80 80) u128 128),(R u65 Z218 65)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z4721,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2056,(R Z5459 u91 91),Z2056,Z2056⟩,⟨Z2891,Z6226,Z2891,Z2891⟩⟩,⟨⟨Z503,(R Z4194 u91 91),(R (R Z7711 u64 64) u128 128),Z503⟩,⟨(R Z1420 u32 32),(R Z4854 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2243,(R Z5548 u106 106),Z2243,Z2243⟩,⟨(R u57 Z3014 57),(R (R Z6532 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4354 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5228,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5726 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,Z6823,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3694,(R (R Z7151 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1119 86),Z4596,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1950 u46 46),(R Z5379 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2745 117),Z5966,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3881,(R Z7444 u80 80),(R u79 Z322 79)⟩,⟨Z1290,(R (R Z4784 u78 78) u91 91),Z1290,Z1290⟩,⟨Z2079,(R Z5478 u91 91),Z2079,Z2079⟩,⟨(R u57 Z2922 57),(R (R Z6292 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4230,(R Z7799 u46 46),(R u4 Z561 4)⟩,⟨Z1459,(R Z4872 u78 78),Z1459,Z1459⟩,⟨Z2278,Z5567,Z2278,Z2278⟩,⟨Z3098,Z6602,Z3098,Z3098⟩⟩,⟨⟨(R u86 Z903 86),Z4393,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1736,Z5265,Z1736,Z1736⟩,⟨Z2613,(R (R Z5763 u106 106) u109 109),Z2613,Z2613⟩,⟨Z3471,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,Z7232,(R u4 Z154 4)⟩,⟨Z1158,(R Z4630 u109 109),Z1158,Z1158⟩,⟨Z1977,Z5400,Z1977,Z1977⟩,⟨(R u117 Z2782 117),Z6052,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3991 u78 78) u91 91),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u68 Z367 68)⟩,⟨Z1325,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1325,Z1325⟩,⟨Z2145,(R Z5497 u91 91),Z2145,Z2145⟩,⟨(R u121 Z2941 121),Z6374,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4274 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1506,(R Z4891 u78 78),Z1506,Z1506⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5663 u106 106),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3203,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z968 u91 91),Z4469,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1796,(R Z5286 u109 109),Z1796,Z1796⟩,⟨Z2671,(R Z5783 u106 106),Z2671,Z2671⟩,⟨Z3540,(R (R Z6981 u64 64) u128 128),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R Z7071 u80 80),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),Z4533,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R Z5323 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2707,(R Z5824 u109 109),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z174 68),Z3823,(R (R Z7342 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),Z4685,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2030,(R (R Z5444 u91 91) u106 106),Z2030,Z2030⟩,⟨(R u117 Z2835 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z459,(R Z4026 u78 78),(R (R Z7651 u64 64) u128 128),Z459⟩,⟨Z1358,(R Z4840 u78 78),Z1358,Z1358⟩,⟨Z2223,Z5535,Z2223,Z2223⟩,⟨(R u121 Z2979 121),(R Z6480 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u111 111),(R Z4322 u91 91),(R (R (R u79 Z755 79) u80 80) u111 111),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨(R u63 Z1571 63),(R (R Z5214 u91 91) u109 109),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2502 u80 80) u111 111),Z5705,(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3373,(R (R Z6778 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z7122,Z35⟩,⟨(R u117 Z1069 117),(R Z4574 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1887 53),Z5359,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2731 53),Z5847,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z250,Z3861,(R Z7421 u80 80),Z250⟩,⟨Z1235,(R Z4770 u78 78),Z1235,Z1235⟩,⟨Z2061,(R (R Z5464 u91 91) u106 106),Z2061,Z2061⟩,⟨(R Z2906 u128 128),Z6238,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z518 u15 15),Z4210,(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z518 u15 15)⟩,⟨Z1435,(R (R Z4859 u78 78) u106 106),Z1435,Z1435⟩,⟨Z2256,Z5553,Z2256,Z2256⟩,⟨(R u121 Z3039 121),(R Z6554 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4362 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5232,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z5732,Z2582,Z2582⟩,⟨Z3424,(R (R Z6838 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3712,(R (R Z7162 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1125 86),Z4604,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1961,Z5384,Z1961,Z1961⟩,⟨(R u117 Z2750 117),Z5986,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R (R (R Z7460 u64 64) u80 80) u128 128),(R u4 Z335 4)⟩,⟨Z1300,(R Z4790 u78 78),Z1300,Z1300⟩,⟨Z2083,(R (R Z5483 u91 91) u109 109),Z2083,Z2083⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6322 u80 80),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z574 68),Z4238,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R Z1472 u61 61),(R (R Z4877 u78 78) u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2290 u106 106),Z5572,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3102,(R Z6638 u46 46),Z3102,Z3102⟩⟩,⟨⟨Z924,Z4400,Z924,Z924⟩,⟨Z1761,(R Z5270 u106 106),Z1761,Z1761⟩,⟨Z2639,(R Z5768 u106 106),Z2639,Z2639⟩,⟨Z3488,Z6904,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3762,(R Z7253 u46 46),(R u4 Z158 4)⟩,⟨Z1165,(R Z4638 u109 109),Z1165,Z1165⟩,⟨(R u47 Z1986 47),Z5405,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6082,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z384 u80 80),(R Z3995 u78 78),(R (R Z7521 u64 64) u128 128),(R Z384 u80 80)⟩,⟨Z1329,(R (R Z4809 u78 78) u91 91),Z1329,Z1329⟩,⟨(R Z2158 u46 46),(R Z5503 u91 91),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2945 121),(R (R Z6398 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z654,(R Z4282 u109 109),Z654,Z654⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z4896 u78 78),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u47 Z2402 47),(R Z5668 u106 106),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3208 u128 128),Z6719,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z976 4),Z4488,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,Z5292,Z1803,Z1803⟩,⟨Z2679,(R Z5790 u109 109),Z2679,Z2679⟩,⟨Z3550,Z7009,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3599,(R Z7077 u80 80),(R u65 Z20 65)⟩,⟨Z1023,Z4545,Z1023,Z1023⟩,⟨(R u68 Z1853 68),Z5329,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2714,(R Z5829 u109 109),Z2714,Z2714⟩⟩,⟨⟨(R u1 Z193 1),Z3829,(R Z7358 u46 46),(R u1 Z193 1)⟩,⟨(R u86 Z1212 86),Z4697,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2038,(R Z5450 u91 91),Z2038,Z2038⟩,⟨(R u117 Z2848 117),Z6184,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z466,(R Z4034 u78 78),(R (R Z7672 u64 64) u128 128),Z466⟩,⟨Z1394,(R Z4845 u78 78),Z1394,Z1394⟩,⟨Z2235,Z5539,Z2235,Z2235⟩,⟨(R u63 (R u57 Z3000 57) 63),(R (R Z6492 u64 64) u128 128),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨Z773,(R Z4333 u91 91),Z773,Z773⟩,⟨(R u79 Z1593 79),(R Z5218 u91 91),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z5715 u106 106),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3384,(R Z6787 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3672,Z7128,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1108 86),(R Z4581 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 Z1909 117),Z5369,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z5857,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3873,(R Z7428 u80 80),(R Z276 u78 78)⟩,⟨(R u57 Z1254 57),(R Z4775 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2067,(R (R Z5469 u91 91) u106 106),Z2067,Z2067⟩,⟨(R Z2910 u128 128),Z6258,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4217,(R Z7750 u46 46),(R Z543 u91 91)⟩,⟨(R Z1444 u91 91),(R (R Z4863 u78 78) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2264,Z5557,Z2264,Z2264⟩,⟨(R Z3073 u64 64),(R (R Z6568 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z864,Z4376,Z864,Z864⟩,⟨(R u65 Z1700 65),Z5251,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,Z5747,Z2601,Z2601⟩,⟨Z3430,(R Z6852 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3726,(R Z7184 u46 46),(R u4 Z146 4)⟩,⟨Z1129,Z4610,Z1129,Z1129⟩,⟨Z1966,(R Z5390 u109 109),Z1966,Z1966⟩,⟨(R u53 Z2754 53),Z6006,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3962,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u4 Z345 4)⟩,⟨Z1310,(R Z4795 u78 78),Z1310,Z1310⟩,⟨(R u57 Z2097 57),(R Z5488 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2933 121),(R Z6342 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4245,(R (R Z7836 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1481,(R (R Z4881 u78 78) u109 109),Z1481,Z1481⟩,⟨(R Z2294 u106 106),Z5577,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6654,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z940,Z4406,Z940,Z940⟩,⟨Z1765,(R Z5275 u106 106),Z1765,Z1765⟩,⟨Z2659,(R Z5772 u106 106),Z2659,Z2659⟩,⟨Z3496,(R Z6940 u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R (R Z7277 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1173,Z4650,Z1173,Z1173⟩,⟨Z2007,Z5413,Z2007,Z2007⟩,⟨Z2806,(R Z6110 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),(R Z4008 u78 78),(R (R Z7551 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1335,(R Z4815 u78 78),Z1335,Z1335⟩,⟨Z2189,(R Z5522 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2949 57),Z6410,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z660,Z4290,Z660,Z660⟩,⟨(R u96 Z1530 96),(R Z5193 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2412 47),Z5673,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3317,(R Z6733 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z984 4),Z4502,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,Z5298,Z1814,Z1814⟩,⟨Z2693,Z5798,Z2693,Z2693⟩,⟨Z3566,(R (R Z7026 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3581,Z7042,(R u1 Z7 1)⟩,⟨(R u68 Z999 68),Z4517,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5307,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2699,Z5812,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z167 68),Z3786,(R (R Z7303 u46 46) u80 80),(R u68 Z167 68)⟩,⟨Z1179,Z4664,Z1179,Z1179⟩,⟨Z2022,(R (R Z5423 u91 91) u109 109),Z2022,Z2022⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6146,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4016 u78 78),(R (R Z7587 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1340,(R Z4820 u78 78),Z1340,Z1340⟩,⟨(R u47 Z2200 47),Z5527,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z2954 57),(R Z6434 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4302,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 Z1539 96),Z5202,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u47 Z2459 47),Z5691,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3341,(R Z6744 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z7093,(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4562 u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1862 68),Z5335,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z5838,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3839,(R (R Z7397 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u96 (R u86 Z1219 86) 96),Z4712,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2053,(R (R Z5456 u91 91) u109 109),Z2053,Z2053⟩,⟨(R Z2880 u64 64),Z6214,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4042 u78 78),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1410,(R (R Z4851 u78 78) u109 109),Z1410,Z1410⟩,⟨(R Z2240 u111 111),(R Z5545 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z6520 u46 46),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4346 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5225 u106 106),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5722,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3412,(R (R Z6805 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3689,(R Z7141 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1116 86),(R Z4590 u109 109),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1946 u46 46),(R Z5375 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2742 117),Z5954,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3878,(R (R Z7440 u46 46) u80 80),(R u79 Z315 79)⟩,⟨(R u121 Z1280 121),(R Z4780 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2076,(R Z5475 u91 91),Z2076,Z2076⟩,⟨(R u57 Z2918 57),(R Z6280 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4224 u109 109),(R (R Z7768 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1453,(R Z4869 u78 78),Z1453,Z1453⟩,⟨Z2274,(R Z5563 u109 109),Z2274,Z2274⟩,⟨Z3092,(R Z6586 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R Z890 u22 22),Z4388,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1729,Z5259,Z1729,Z1729⟩,⟨Z2609,(R Z5759 u106 106),Z2609,Z2609⟩,⟨Z3458,(R (R Z6873 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3735,(R (R Z7198 u46 46) u80 80),(R u4 Z151 4)⟩,⟨Z1151,(R Z4624 u109 109),Z1151,Z1151⟩,⟨Z1974,(R Z5395 u109 109),Z1974,Z1974⟩,⟨(R u53 Z2761 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3985 u78 78),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u4 Z353 4)⟩,⟨Z1316,(R (R Z4802 u78 78) u91 91),Z1316,Z1316⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5494 u91 91),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2938 121),Z6354,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z618,Z4258,Z618,Z618⟩,⟨Z1498,(R Z4887 u78 78),Z1498,Z1498⟩,⟨Z2388,Z5584,Z2388,Z2388⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6686 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z964 u91 91),Z4413,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1789,Z5282,Z1789,Z1789⟩,⟨Z2666,(R Z5779 u106 106),Z2666,Z2666⟩,⟨Z3505,(R (R Z6970 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R Z7064 u46 46),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R Z4522 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),(R (R Z5317 u91 91) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2704,(R Z5820 u109 109),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z171 68),Z3801,(R (R Z7331 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1189,Z4681,Z1189,Z1189⟩,⟨(R Z2027 u111 111),(R Z5427 u91 91),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u63 (R u53 Z2821 53) 63),(R Z6156 u46 46),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4023 u78 78),(R (R Z7617 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1347,(R Z4824 u78 78),Z1347,Z1347⟩,⟨Z2213,(R Z5532 u106 106),Z2213,Z2213⟩,⟨(R u121 Z2974 121),Z6450,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4306,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1564,(R Z5211 u91 91),Z1564,Z1564⟩,⟨(R (R Z2480 u46 46) u64 64),Z5698,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3355,(R Z6764 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,Z7107,(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R Z4567 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z5354,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z5843,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3858,(R Z7411 u80 80),(R u65 Z219 65)⟩,⟨(R u86 Z1224 86),Z4722,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2058,(R Z5460 u91 91),Z2058,Z2058⟩,⟨Z2895,(R (R Z6230 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z514 u15 15),(R Z4196 u91 91),(R (R Z7717 u64 64) u128 128),(R Z514 u15 15)⟩,⟨(R u96 Z1431 96),(R Z4855 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2245,(R Z5549 u106 106),Z2245,Z2245⟩,⟨(R u57 Z3015 57),Z6536,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4357 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5229,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2560,(R Z5728 u109 109),Z2560,Z2560⟩,⟨Z3418,(R Z6825 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3696,Z7152,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1122 86),Z4597,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1952,(R Z5380 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2747 117),(R Z5970 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3882,(R (R Z7449 u46 46) u80 80),(R u79 Z327 79)⟩,⟨Z1291,(R Z4785 u78 78),Z1291,Z1291⟩,⟨Z2080,(R Z5479 u91 91),Z2080,Z2080⟩,⟨(R u57 Z2926 57),(R Z6298 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4232,Z7801,(R u4 Z563 4)⟩,⟨(R Z1469 u61 61),(R Z4873 u78 78),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2285,Z5568,Z2285,Z2285⟩,⟨(R Z3099 u128 128),(R (R Z6626 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u86 Z908 86),Z4396,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1744,Z5266,Z1744,Z1744⟩,⟨Z2623,(R (R Z5764 u106 106) u109 109),Z2623,Z2623⟩,⟨Z3472,(R (R Z6883 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3741,(R (R Z7237 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1160,(R Z4633 u109 109),Z1160,Z1160⟩,⟨(R u47 Z1979 47),Z5401,(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6074,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3992 u78 78) u91 91),(R (R Z7500 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1326,(R (R Z4806 u78 78) u91 91),Z1326,Z1326⟩,⟨Z2151,(R Z5499 u91 91),Z2151,Z2151⟩,⟨(R u121 Z2942 121),Z6378,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4275 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1507,(R Z4892 u78 78),Z1507,Z1507⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5665 u106 106),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3205 u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4474 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1797,(R Z5288 u109 109),Z1797,Z1797⟩,⟨Z2673,(R Z5784 u106 106),Z2673,Z2673⟩,⟨Z3546,Z6986,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R Z7072 u80 80),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),Z4538,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R Z5324 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2709,(R Z5825 u109 109),Z2709,Z2709⟩⟩,⟨⟨(R u1 Z176 1),Z3826,Z7347,(R u1 Z176 1)⟩,⟨(R (R Z1208 u22 22) u32 32),Z4686,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2032,(R Z5445 u91 91),Z2032,Z2032⟩,⟨(R u117 Z2836 117),Z6170,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z461,(R Z4028 u78 78),(R (R Z7659 u64 64) u128 128),Z461⟩,⟨Z1363,(R (R Z4841 u78 78) u109 109),Z1363,Z1363⟩,⟨Z2224,Z5536,Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z6486,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u111 111),(R Z4326 u91 91),(R (R (R u79 Z756 79) u80 80) u111 111),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨(R u96 Z1581 96),(R Z5215 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R Z5708 u106 106),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3375,(R Z6781 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,Z7123,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1103 86),(R Z4577 u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1900 117),(R Z5363 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),Z5848,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z254 u22 22),Z3862,(R (R (R Z7422 u64 64) u80 80) u128 128),(R Z254 u22 22)⟩,⟨(R u57 Z1239 57),(R Z4772 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2064,(R (R (R Z5465 u91 91) u106 106) u109 109),Z2064,Z2064⟩,⟨(R Z2907 u128 128),Z6242,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z523,Z4212,Z7734,Z523⟩,⟨Z1436,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1436,Z1436⟩,⟨Z2258,Z5554,Z2258,Z2258⟩,⟨Z3052,Z6562,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z849 65),(R Z4364 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5233,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2583,Z5734,Z2583,Z2583⟩,⟨Z3425,Z6839,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3713,(R (R Z7166 u64 64) u128 128),(R u4 Z143 4)⟩,⟨(R u86 Z1126 86),Z4605,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1963,Z5386,Z1963,Z1963⟩,⟨(R u117 Z2751 117),Z5990,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R Z7461 u80 80),(R u4 Z339 4)⟩,⟨Z1302,(R (R Z4791 u78 78) u109 109),Z1302,Z1302⟩,⟨(R u57 Z2086 57),(R (R Z5484 u91 91) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),(R Z6330 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4241,(R (R Z7817 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R Z1473 u61 61),(R (R Z4878 u78 78) u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2291 u106 106),Z5573,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3103 u128 128),Z6646,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z928,Z4402,Z928,Z928⟩,⟨(R Z1762 u106 106),(R Z5271 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,(R Z5769 u106 106),Z2645,Z2645⟩,⟨Z3489,(R (R Z6916 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3763,(R (R Z7256 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1166,(R Z4641 u109 109),Z1166,Z1166⟩,⟨(R u47 Z1995 47),Z5408,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2787 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z387,(R Z3996 u78 78),(R (R Z7530 u64 64) u128 128),Z387⟩,⟨Z1330,(R (R Z4810 u78 78) u91 91),Z1330,Z1330⟩,⟨(R Z2159 u46 46),(R Z5504 u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2946,(R (R Z6400 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z655,Z4285,Z655,Z655⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z4898 u78 78),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z5669 u106 106),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3209,(R (R Z6730 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z978 4),Z4489,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z5294,Z1805,Z1805⟩,⟨Z2683,(R Z5792 u109 109),Z2683,Z2683⟩,⟨Z3551,Z7010,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R (R Z7078 u46 46) u80 80),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),(R Z4555 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R Z5330 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,(R Z5830 u109 109),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z202 65),Z3830,(R (R Z7361 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u96 Z1213 96),Z4698,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2042,(R Z5451 u91 91),Z2042,Z2042⟩,⟨(R Z2857 u127 127),Z6188,(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨Z469,(R Z4037 u78 78),(R Z7674 u46 46),Z469⟩,⟨Z1396,(R Z4846 u78 78),Z1396,Z1396⟩,⟨(R Z2236 u111 111),Z5540,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3001 57),Z6506,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4337 u91 91) u109 109),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1633 96),(R Z5219 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5717 u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,(R (R Z6789 u46 46) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3674,(R Z7133 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1110 86),(R Z4582 u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u117 Z1913 117),Z5370,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2738 117),Z5860,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3874,(R (R Z7430 u46 46) u80 80),Z281⟩,⟨(R u121 Z1268 121),(R (R Z4776 u78 78) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2070,(R (R Z5470 u91 91) u106 106),Z2070,Z2070⟩,⟨(R Z2911 u128 128),Z6266,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z546,Z4218,(R (R Z7753 u64 64) u128 128),Z546⟩,⟨Z1447,(R (R Z4864 u78 78) u106 106),Z1447,Z1447⟩,⟨Z2266,(R Z5559 u109 109),Z2266,Z2266⟩,⟨(R Z3074 u64 64),Z6569,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z879,Z4378,Z879,Z879⟩,⟨Z1706,Z5252,Z1706,Z1706⟩,⟨Z2602,Z5750,Z2602,Z2602⟩,⟨Z3441,(R (R Z6855 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3727,(R (R Z7187 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1134,Z4611,Z1134,Z1134⟩,⟨Z1968,(R Z5391 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2755 53),Z6010,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3966,(R Z7468 u80 80),(R u4 Z346 4)⟩,⟨Z1311,(R Z4796 u78 78),Z1311,Z1311⟩,⟨(R u57 Z2100 57),(R Z5489 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2934 121),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4246,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1490,(R Z4883 u78 78),Z1490,Z1490⟩,⟨(R u47 Z2308 47),Z5578,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3158,Z6666,Z3158,Z3158⟩⟩,⟨⟨Z941,Z4408,Z941,Z941⟩,⟨Z1773,(R Z5277 u109 109),Z1773,Z1773⟩,⟨Z2660,(R Z5774 u106 106),Z2660,Z2660⟩,⟨Z3498,(R (R Z6942 u46 46) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R (R Z7282 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1175,Z4651,Z1175,Z1175⟩,⟨Z2009,Z5415,Z2009,Z2009⟩,⟨(R u53 Z2807 53),Z6118,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4009 u78 78) u106 106),(R (R Z7556 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1336,(R (R Z4816 u78 78) u106 106),Z1336,Z1336⟩,⟨Z2193,Z5523,Z2193,Z2193⟩,⟨(R u57 Z2950 57),Z6422,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z663,Z4291,Z663,Z663⟩,⟨(R u86 Z1531 86),Z5194,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z5674,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3319,Z6734,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z986 4),Z4505,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z5299,Z1815,Z1815⟩,⟨Z2694,Z5799,Z2694,Z2694⟩,⟨Z3570,(R (R Z7030 u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3582,(R (R Z7052 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u68 Z1002 68),Z4518,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5308,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,Z5814,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z168 68),Z3787,(R (R (R Z7306 u64 64) u80 80) u128 128),(R u68 Z168 68)⟩,⟨Z1180,Z4665,Z1180,Z1180⟩,⟨(R Z2024 u111 111),(R Z5424 u91 91),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2818 53),Z6150,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4017 u78 78) u109 109),(R (R Z7596 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1342,(R Z4821 u78 78),Z1342,Z1342⟩,⟨(R u47 Z2202 47),Z5528,(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u57 Z2955 57),Z6442,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4303,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5204,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u47 Z2461 47),Z5693,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3351,(R (R Z6747 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R (R Z7094 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4564 u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u68 Z1863 68),Z5336,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z5839,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3840,(R Z7399 u80 80),(R u65 Z213 65)⟩,⟨(R u86 Z1221 86),Z4713,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2054,(R Z5457 u91 91),Z2054,Z2054⟩,⟨(R Z2881 u64 64),(R Z6218 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4043 u78 78),(R (R Z7687 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1415 u32 32),(R Z4852 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2241 u111 111),(R Z5546 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6526,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4349 u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5226,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5723,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,(R Z6814 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3691,(R (R Z7144 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1117 86),(R Z4592 u109 109),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z1948 u46 46),(R Z5376 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2743 117),Z5958,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3879,(R Z7442 u80 80),(R u79 Z316 79)⟩,⟨(R Z1282 u91 91),(R Z4781 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2077,(R Z5476 u91 91),Z2077,Z2077⟩,⟨(R u57 Z2920 57),Z6286,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4226,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1455,(R Z4870 u78 78),Z1455,Z1455⟩,⟨Z2275,(R Z5564 u109 109),Z2275,Z2275⟩,⟨Z3093,(R (R Z6597 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u86 Z895 86),(R Z4390 u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1734,Z5261,Z1734,Z1734⟩,⟨Z2610,(R (R Z5761 u106 106) u109 109),Z2610,Z2610⟩,⟨Z3469,(R (R Z6877 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u4 Z152 4)⟩,⟨Z1153,(R Z4625 u109 109),Z1153,Z1153⟩,⟨Z1975,Z5397,Z1975,Z1975⟩,⟨(R u117 Z2780 117),(R (R Z6028 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z3989 u78 78) u91 91),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u68 Z361 68)⟩,⟨Z1317,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1317,Z1317⟩,⟨Z2138,(R Z5495 u91 91),Z2138,Z2138⟩,⟨(R u121 Z2939 121),Z6358,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z619,Z4265,Z619,Z619⟩,⟨Z1499,(R Z4889 u78 78),Z1499,Z1499⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5653 u106 106),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6688 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z966,Z4414,Z966,Z966⟩,⟨Z1790,Z5283,Z1790,Z1790⟩,⟨Z2667,(R Z5780 u106 106),Z2667,Z2667⟩,⟨Z3536,Z6976,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R (R Z7067 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),Z4526,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R (R Z5319 u91 91) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2705,(R Z5821 u109 109),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z172 68),Z3805,Z7337,(R u68 Z172 68)⟩,⟨Z1192,Z4682,Z1192,Z1192⟩,⟨(R Z2028 u111 111),(R Z5428 u91 91),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2822 53),Z6162,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z436,(R Z4024 u78 78),(R (R (R Z7629 u46 46) u64 64) u128 128),Z436⟩,⟨Z1349,(R Z4838 u78 78),Z1349,Z1349⟩,⟨Z2217,Z5533,Z2217,Z2217⟩,⟨(R u121 Z2976 121),Z6468,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),(R Z4313 u91 91),(R (R (R u79 Z753 79) u80 80) u111 111),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨(R u63 Z1566 63),(R (R Z5212 u91 91) u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2491,Z5699,Z2491,Z2491⟩,⟨Z3357,Z6769,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R Z7114 u46 46),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R Z4569 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),Z5356,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z5844,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,Z3859,(R Z7412 u80 80),Z228⟩,⟨(R u96 Z1226 96),(R Z4768 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2059,(R Z5461 u91 91),Z2059,Z2059⟩,⟨Z2897,(R (R Z6232 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R Z515 u15 15),Z4198,(R (R Z7722 u64 64) u128 128),(R Z515 u15 15)⟩,⟨(R u96 Z1432 96),(R Z4856 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2248,(R Z5551 u109 109),Z2248,Z2248⟩,⟨(R u121 Z3027 121),Z6542,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4358 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5230,Z1659,Z1659⟩,⟨Z2576,(R Z5729 u109 109),Z2576,Z2576⟩,⟨Z3420,(R (R Z6828 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3707,(R (R Z7157 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1123 86),Z4599,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1954,(R Z5382 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2748 117),Z5974,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z330,Z3883,(R (R (R Z7452 u64 64) u80 80) u128 128),Z330⟩,⟨Z1296,(R Z4788 u78 78),Z1296,Z1296⟩,⟨Z2081,(R (R Z5481 u91 91) u109 109),Z2081,Z2081⟩,⟨(R u57 Z2927 57),(R Z6306 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4233,(R (R Z7802 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R Z1470 u61 61),(R Z4874 u78 78),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2287,Z5569,Z2287,Z2287⟩,⟨(R Z3100 u128 128),Z6630,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z914,Z4397,Z914,Z914⟩,⟨Z1750,(R Z5268 u106 106),Z1750,Z1750⟩,⟨Z2634,(R (R Z5765 u106 106) u109 109),Z2634,Z2634⟩,⟨Z3473,(R (R Z6900 u64 64) u128 128),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,(R (R Z7247 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1161,(R Z4634 u109 109),Z1161,Z1161⟩,⟨(R u47 Z1982 47),Z5403,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2784 117),Z6076,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3993 u78 78),Z7506,(R u68 Z373 68)⟩,⟨Z1327,(R (R Z4807 u78 78) u91 91),Z1327,Z1327⟩,⟨Z2152,(R Z5500 u91 91),Z2152,Z2152⟩,⟨(R u121 Z2943 121),(R Z6386 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4276 u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1510,(R Z4894 u78 78),Z1510,Z1510⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z5666 u106 106),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3206 u128 128),(R (R Z6710 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z970,Z4480,Z970,Z970⟩,⟨Z1799,(R Z5289 u109 109),Z1799,Z1799⟩,⟨Z2677,(R Z5786 u106 106),Z2677,Z2677⟩,⟨Z3547,(R (R Z6991 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R Z7073 u80 80),(R u1 Z17 1)⟩,⟨(R u68 Z1016 68),Z4541,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z5325 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2710,(R Z5826 u109 109),Z2710,Z2710⟩⟩,⟨⟨(R u1 Z180 1),Z3827,(R Z7349 u46 46),(R u1 Z180 1)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z4693,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2033,(R Z5447 u91 91),Z2033,Z2033⟩,⟨(R u117 Z2844 117),Z6178,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z462,(R Z4029 u78 78),Z7661,Z462⟩,⟨Z1364,(R Z4842 u78 78),Z1364,Z1364⟩,⟨Z2225,Z5537,Z2225,Z2225⟩,⟨(R Z2998 u106 106),(R (R Z6489 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4330 u91 91) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5216 u91 91),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R Z5709 u106 106) u109 109),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3380,(R Z6783 u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R Z7124 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1104 86),(R Z4578 u106 106),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u117 Z1903 117),(R Z5365 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z5850,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u86 Z264 86),Z3866,(R Z7423 u80 80),(R u86 Z264 86)⟩,⟨(R u57 Z1242 57),(R Z4773 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2065,(R (R Z5466 u91 91) u106 106),Z2065,Z2065⟩,⟨Z2908,Z6250,Z2908,Z2908⟩⟩,⟨⟨(R u79 Z526 79),(R Z4214 u106 106),(R (R Z7740 u64 64) u128 128),(R u79 Z526 79)⟩,⟨(R u96 Z1438 96),(R (R Z4861 u78 78) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2259,Z5555,Z2259,Z2259⟩,⟨Z3062,(R (R Z6565 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u65 Z851 65),Z4373,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R Z5248 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z5735,Z2585,Z2585⟩,⟨Z3427,(R Z6844 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3719,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u86 Z1127 86),Z4606,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1964,Z5387,Z1964,Z1964⟩,⟨(R u117 Z2752 117),Z5994,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3930,(R Z7462 u80 80),(R u4 Z340 4)⟩,⟨Z1305,(R Z4792 u78 78),Z1305,Z1305⟩,⟨(R u57 Z2089 57),(R (R Z5485 u91 91) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),(R (R Z6334 u46 46) u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4242,(R (R Z7822 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1476,(R (R Z4879 u78 78) u109 109),Z1476,Z1476⟩,⟨(R Z2292 u106 106),Z5574,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z6650 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z935,Z4404,Z935,Z935⟩,⟨(R Z1763 u106 106),(R Z5273 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2649,(R Z5770 u106 106),Z2649,Z2649⟩,⟨Z3493,(R (R Z6931 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,(R (R Z7271 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1167,(R Z4643 u109 109),Z1167,Z1167⟩,⟨Z2000,Z5409,Z2000,Z2000⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z6100 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4001 u78 78),(R (R Z7538 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1331,(R (R Z4811 u78 78) u91 91),Z1331,Z1331⟩,⟨(R Z2161 u46 46),(R Z5506 u91 91),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2947 57),Z6402,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,Z4288,Z657,Z657⟩,⟨(R u96 Z1527 96),(R Z4899 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z5670 u106 106),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z6731,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u4 Z980 4),Z4493,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z5295,Z1808,Z1808⟩,⟨Z2684,(R Z5793 u109 109),Z2684,Z2684⟩,⟨Z3563,(R (R Z7015 u64 64) u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R (R Z7081 u64 64) u80 80) u128 128),(R u65 Z22 65)⟩,⟨(R u53 Z1041 53),(R Z4556 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),Z5331,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,(R Z5832 u109 109),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z206 65),Z3833,Z7377,(R u65 Z206 65)⟩,⟨Z1215,Z4701,Z1215,Z1215⟩,⟨Z2044,(R Z5452 u91 91),Z2044,Z2044⟩,⟨Z2859,Z6206,Z2859,Z2859⟩⟩,⟨⟨(R Z487 u78 78),(R Z4038 u78 78),Z7676,(R Z487 u78 78)⟩,⟨Z1398,(R Z4847 u78 78),Z1398,Z1398⟩,⟨(R Z2237 u111 111),(R Z5542 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3002 57),Z6508,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4338 u91 91) u109 109),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1634 96),(R Z5220 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5718,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,(R (R (R Z6792 u64 64) u80 80) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,Z7135,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1113 86),(R Z4583 u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1924,Z5371,Z1924,Z1924⟩,⟨(R u117 Z2739 117),Z5863,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3875,(R (R (R Z7433 u64 64) u80 80) u128 128),(R Z302 u15 15)⟩,⟨(R u121 Z1270 121),(R Z4777 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,(R (R Z5471 u91 91) u106 106),Z2071,Z2071⟩,⟨(R u57 Z2914 57),Z6270,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4220,(R (R Z7758 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1448,(R (R Z4865 u78 78) u106 106),Z1448,Z1448⟩,⟨Z2267,(R Z5560 u109 109),Z2267,Z2267⟩,⟨(R Z3075 u64 64),Z6578,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4380,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1712,Z5255,Z1712,Z1712⟩,⟨Z2606,(R (R Z5753 u106 106) u109 109),Z2606,Z2606⟩,⟨Z3445,(R Z6859 u46 46),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3729,(R Z7190 u80 80),(R u4 Z148 4)⟩,⟨Z1135,Z4612,Z1135,Z1135⟩,⟨Z1970,(R Z5392 u109 109),Z1970,Z1970⟩,⟨(R u53 Z2756 53),(R Z6014 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3967,(R (R Z7470 u46 46) u80 80),(R u4 Z347 4)⟩,⟨Z1312,(R Z4797 u78 78),Z1312,Z1312⟩,⟨(R u57 Z2102 57),(R Z5490 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2935 121),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4253 u91 91),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z595 u80 80)⟩,⟨Z1495,(R Z4884 u78 78),Z1495,Z1495⟩,⟨(R u47 Z2310 47),Z5579,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z6670 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z947,Z4409,Z947,Z947⟩,⟨Z1782,Z5278,Z1782,Z1782⟩,⟨Z2661,(R Z5775 u106 106),Z2661,Z2661⟩,⟨Z3500,(R (R (R Z6945 u64 64) u80 80) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3782,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1176,Z4652,Z1176,Z1176⟩,⟨Z2010,(R Z5419 u91 91),Z2010,Z2010⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6126,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4010 u78 78) u106 106),(R (R Z7560 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1337,(R Z4817 u78 78),Z1337,Z1337⟩,⟨(R u47 Z2194 47),(R Z5524 u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2951 57),Z6424,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z664,Z4293,Z664,Z664⟩,⟨Z1533,(R Z5198 u106 106),Z1533,Z1533⟩,⟨(R u63 (R u47 Z2415 47) 63),Z5677,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3323,Z6738,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z987 4),Z4506,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,Z5300,Z1816,Z1816⟩,⟨Z2695,Z5800,Z2695,Z2695⟩,⟨Z3574,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34413 ok34413)
