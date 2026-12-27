import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s18608 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 139646903238776) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 1022407286104293408) (lf 97318390292621) (lf 97318390292621)) (lf 8781650092016033906830) (lf 2007267)) (node (node (lf 10403045515) (lf 139653278580836) (lf 10403045515) (lf 10403045515)) (node (lf 16443023509) (lf 140753059471464) (lf 16443023509) (lf 16443023509)) (lf 5973401673) (lf 141304358887615)) (node (node (lf 10256777027746147745798) (lf 1135024762163740718) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228341807) (lf 8191327234213792120864) (lf 4228341807) (lf 4228341807)) (lf 1859779) (lf 3440943)) (node (node (lf 8338730055520019054755) (lf 1144031961552699476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5973352521) (lf 7584194661) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 14630469678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 140752723410980) (lf 26941189349391) (lf 26941189349391)) (lf 941365585509941392) (lf 8389566565)) (node (node (lf 7527046280383705464964) (lf 9371783753541599313964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091751) (lf 1153018271159943182) (lf 105015777091751) (lf 105015777091751)) (lf 1126021967331868874) (lf 3260675)) (node (node (lf 5972959257) (lf 9371972910223507357750) (lf 5972959257) (lf 5972959257)) (node (lf 4228325425) (lf 8191183127821809025072) (lf 4228325425) (lf 4228325425)) (lf 131407277777063) (lf 3260741)) (node (node (lf 88859811120682653817520134) (lf 131949449314388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 13893214411) (lf 15906480301) (lf 837764097616855084))) (node (node (node (lf 1368199) (lf 125356808634426) (lf 1368199) (lf 1368199)) (node (lf 62125695688721) (lf 1044959920468590648) (lf 62125695688721) (lf 62125695688721)) (lf 5973385237) (lf 17114783959)) (node (node (lf 5436088337) (lf 8855419034664868462636) (lf 5436088337) (lf 5436088337)) (node (lf 8120639543) (lf 1153012774138593302) (lf 8120639543) (lf 8120639543)) (lf 8523604059) (lf 3326221)) (node (node (lf 14698111123) (lf 9298194943326812946490) (lf 14698111123) (lf 14698111123)) (node (lf 14161600707) (lf 8191201146618365050936) (lf 14161600707) (lf 14161600707)) (lf 66527500738601) (lf 3457383)) (node (node (lf 7046832169) (lf 1135026961187274842) (lf 7046832169) (lf 7046832169)) (lf 5167947789) (lf 16040911055) (lf 1026932874287022156))) (node (node (node (lf 1384581) (lf 14362001492) (lf 1384581) (lf 1384581)) (node (lf 3959840787) (lf 1022439174357893188) (lf 3959840787) (lf 3959840787)) (lf 122609976631495) (lf 2056411)) (node (node (lf 10134659219) (lf 1135019264605519918) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 1153018272367902752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 778329) (lf 3195163)) (node (node (lf 12684796045) (lf 981896877006602316) (lf 12684796045) (lf 12684796045)) (node (lf 98530627489893313900199942) (lf 1153040264479834172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811051) (lf 3408249)) (node (node (lf 3959775243) (lf 1022424876948422668) (lf 3959775243) (lf 3959775243)) (lf 52232238784527) (lf 141303419117745) (lf 117655797940231)))) (node (node (node (node (lf 548875) (lf 102266124582956) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 1022420480244023328) (lf 97318390243469) (lf 97318390243469)) (lf 7583965263) (lf 2023635)) (node (node (lf 13624369291) (lf 16912449656) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476094877844) (lf 1153011673955860492) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 14564376776) (lf 9445881521099734106334)) (node (node (lf 963853893275631750) (lf 1135026961187029038) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341871) (lf 1153018272636338212) (lf 8523341871) (lf 8523341871)) (lf 107598678076773038304280644) (lf 3408183)) (node (node (lf 88255274378863047984037892) (lf 119854821228628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14027399367) (lf 8389501029) (lf 94566925828103))) (node (node (node (lf 303109) (lf 102266795671606) (lf 303109) (lf 303109)) (node (lf 91276186993368266130636814) (lf 1022435873809694758) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1728595) (lf 2007269)) (node (node (lf 79174434898054) (lf 9371864818334892130348) (lf 79174434898054) (lf 79174434898054)) (node (lf 135802102669479) (lf 1153030365788028942) (lf 135802102669479) (lf 135802102669479)) (lf 9224371956382669815962) (lf 3547567)) (node (node (lf 12416393367) (lf 9372080996614564446262) (lf 12416393367) (lf 12416393367)) (node (lf 4094107681) (lf 7674701315354766327856) (lf 4094107681) (lf 4094107681)) (lf 9076870068535266394310) (lf 3457359)) (node (node (lf 1035920284480454790) (lf 1144052852273938516) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 13893198019) (lf 7584211023) (lf 1144008872412823596))) (node (node (node (lf 204817) (lf 139650460008506) (lf 204817) (lf 204817)) (node (lf 7583703057) (lf 1022431477239513148) (lf 7583703057) (lf 7583703057)) (lf 52232775721031) (lf 16577650871)) (node (node (lf 11879456911) (lf 9298239971626505338924) (lf 11879456911) (lf 11879456911)) (node (lf 101717040758936) (lf 1153025968278323222) (lf 101717040758936) (lf 101717040758936)) (lf 69825364451415) (lf 3260687)) (node (node (lf 120409073868947) (lf 927853679062138956) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 1153025970560024632) (lf 55531042086981) (lf 55531042086981)) (lf 132506789404841) (lf 3457387)) (node (node (lf 12416524455) (lf 1144039658134372452) (lf 12416524455) (lf 12416524455)) (lf 114912724033677) (lf 13577312605488510992464) (lf 117656804573268))) (node (node (node (lf 1384601) (lf 16107044948) (lf 1384601) (lf 1384601)) (node (lf 1466515) (lf 1022435875957178438) (lf 1466515) (lf 1466515)) (lf 122609976533143) (lf 9445872513900345131196)) (node (node (lf 10403111059) (lf 1035941170838618158) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860077) (lf 7969840204539308245024) (lf 68723570860077) (lf 68723570860077)) (lf 6376071201) (lf 3195173)) (node (node (lf 103364831690892) (lf 963883575726997582) (lf 103364831690892) (lf 103364831690892)) (node (lf 7896134315035445444742) (lf 8191327250706466537534) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941731) (lf 3506553)) (node (node (lf 12550758563) (lf 140752723230734) (lf 12550758563) (lf 12550758563)) (lf 114912858300615) (lf 9445818464107209818288) (lf 1135026961925505114)))) (node (node (node (node (lf 1138823) (lf 131952938975276) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 1022435873407041568) (lf 130303739076749) (lf 130303739076749)) (lf 7583965201) (lf 1859795)) (node (node (lf 9887797105876965343236) (lf 927836086473179180) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638441930791) (lf 1153029266142167052) (lf 34638441930791) (lf 34638441930791)) (lf 119311374549144) (lf 9408965512754617893054)) (node (node (lf 1677910037) (lf 1135039055815114798) (lf 1677910037) (lf 1677910037)) (node (lf 69823216672815) (lf 1153018272770555942) (lf 69823216672815) (lf 69823216672815)) (lf 9003074085041039229092) (lf 3440955)) (node (node (lf 11611218085) (lf 1080989262411497556) (lf 11611218085) (lf 11611218085)) (lf 14564270277) (lf 16980517101) (lf 1106004))) (node (node (node (lf 1351813) (lf 126456051843126) (lf 1351813) (lf 1351813)) (node (lf 91277957943849737030778894) (lf 1022420481317765168) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 14698602707) (lf 8121147479)) (node (node (lf 1187857) (lf 981879282807242796) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 1153049057485979662) (lf 135801968320663) (lf 135801968320663)) (lf 8389353557) (lf 3260681)) (node (node (lf 14563877013) (lf 963872580610719802) (lf 14563877013) (lf 14563877013)) (node (lf 1441185969646010400) (lf 1153029268558086192) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 1908841) (lf 3318163)) (node (node (lf 1384489) (lf 1035945570093285462) (lf 1384489) (lf 1384489)) (lf 14698504331) (lf 7449927727) (lf 1144014369836744758))) (node (node (node (lf 598057) (lf 119860458373196) (lf 598057) (lf 598057)) (node (lf 97318323159184) (lf 1022424880303865918) (lf 97318323159184) (lf 97318323159184)) (lf 103367511432038939215151174) (lf 13872496543863466033208)) (node (node (lf 14026940557) (lf 963870381587218478) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665754) (lf 7969930273233320935450) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 140202699612375) (lf 3293461)) (node (node (lf 10805797005) (lf 112158239785036) (lf 10805797005) (lf 10805797005)) (node (lf 8412634141899923931268) (lf 1153049060304551992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8855486620552901755048) (lf 3441009)) (node (node (lf 15637749925) (lf 1144040757646000230) (lf 15637749925) (lf 15637749925)) (lf 8707800064226900869260) (lf 141303419363505) (lf 125353386082388))) (node (node (node (lf 1138699) (lf 126458199326806) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 1044959922079203408) (lf 12550824099) (lf 12550824099)) (lf 8191327264458147414166) (lf 2089087)) (node (node (lf 14161240211) (lf 119852807913518) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 7969849211738563002400) (lf 12685107373) (lf 12685107373)) (lf 663585) (lf 3162407)) (node (node (lf 270361) (lf 9371909873022863589454) (lf 270361) (lf 270361)) (node (lf 8486466157489704943750) (lf 1153035866970128452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056431) (lf 3375485)) (node (node (lf 33538393350181) (lf 1044959918052671508) (lf 33538393350181) (lf 33538393350181)) (lf 122609573945487) (lf 958563) (lf 1135032459349426276)))) (node (node (node (node (lf 1597579) (lf 12482723886) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 1022420480512458788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 132505178595473) (lf 2007157)) (node (node (lf 13758472331) (lf 1144008871808188460) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 1153003977508569102) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 104576584825607806998102042) (lf 141304291885296)) (node (node (lf 2214797333) (lf 8043699250522946633782) (lf 2214797333) (lf 2214797333)) (node (lf 17047216314) (lf 1153025969352065062) (lf 17047216314) (lf 17047216314)) (lf 1892455) (lf 3408193)) (node (node (lf 1368103) (lf 1080990361923141716) (lf 1368103) (lf 1368103)) (lf 15638143177) (lf 15906676941) (lf 16912449541))) (node (node (node (lf 319495) (lf 139650191573046) (lf 319495) (lf 319495)) (node (lf 3288719401) (lf 140752723509296) (lf 3288719401) (lf 3288719401)) (lf 14698569875) (lf 8523800631)) (node (node (lf 5435957263) (lf 8412679162496524402732) (lf 5435957263) (lf 5435957263)) (node (lf 9076626847213796245654) (lf 1153025968144105492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389304397) (lf 3195149)) (node (node (lf 1269787) (lf 1135009369000935482) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 8191327243009885143088) (lf 13356277955) (lf 13356277955)) (lf 62129454243913) (lf 3424613)) (node (node (lf 7046766631) (lf 8486529214475047567450) (lf 7046766631) (lf 7046766631)) (lf 5167996941) (lf 16175194343) (lf 1080966174076698682))) (node (node (node (lf 1384583) (lf 119860592590926) (lf 1384583) (lf 1384583)) (node (lf 1080961228892078224) (lf 140754334236734) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 122610110881991) (lf 1007707)) (node (node (lf 1204243) (lf 1144016568389681198) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 1153012774809681952) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 122610177982670) (lf 3227927)) (node (node (lf 12684845197) (lf 8855401037858544992332) (lf 12684845197) (lf 12684845197)) (node (lf 1630279) (lf 1153030368875036732) (lf 1630279) (lf 1630279)) (lf 909421) (lf 3391859)) (node (node (lf 1400875) (lf 1022405085738827788) (lf 1400875) (lf 1400875)) (lf 1695823) (lf 132507057660081) (lf 138547391594580))) (node (node (node (lf 9597722763) (lf 131956025983066) (lf 9597722763) (lf 9597722763)) (node (lf 12685090965) (lf 140751984681048) (lf 12685090965) (lf 12685090965)) (lf 9076798001593970114710) (lf 14093884496544365527102)) (node (node (lf 1220755) (lf 981902372551442478) (lf 1220755) (lf 1220755)) (node (lf 2072765) (lf 1153030366995988512) (lf 2072765) (lf 2072765)) (lf 827491) (lf 3391789)) (node (node (lf 2617548835) (lf 9298194954321929224270) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 1153043564356943952) (lf 7047028807) (lf 7047028807)) (lf 1859755) (lf 3473789)) (node (node (lf 90673421238059478307651620) (lf 1044959918186889238) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8191291231262545068174) (lf 811059) (lf 1144040757645852677))))) (node (node (node (node (node (lf 155655) (lf 139647037456504) (lf 155655) (lf 155655)) (node (lf 95119232770189) (lf 1022408385615937568) (lf 95119232770189) (lf 95119232770189)) (lf 1712209) (lf 2007251)) (node (node (lf 11476787339) (lf 138553901154406) (lf 11476787339) (lf 11476787339)) (node (lf 846777896962130068) (lf 6051198665889813790732) (lf 846777896962130068) (lf 846777896962130068)) (lf 8120901719) (lf 141304358756543)) (node (node (lf 84023517546404981246148614) (lf 1035947767908483118) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341883) (lf 1153040262600785952) (lf 8523341883) (lf 8523341883)) (lf 1859747) (lf 3457327)) (node (node (lf 1351717) (lf 1026940568519524436) (lf 1351717) (lf 1351717)) (lf 7047094345) (lf 8389533805) (lf 3408255))) (node (node (node (lf 1089541) (lf 16107044910) (lf 1089541) (lf 1089541)) (node (lf 34637904994343) (lf 1022420480646676518) (lf 34637904994343) (lf 34637904994343)) (lf 1080978823360118928) (lf 8389566549)) (node (node (lf 43433863553039) (lf 7896125292435443646508) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015777091735) (lf 1153022669206519822) (lf 105015777091735) (lf 105015777091735)) (lf 1126021967331868826) (lf 3416479)) (node (node (lf 5973155865) (lf 9371981917422762115126) (lf 5973155865) (lf 5973155865)) (node (lf 4228325409) (lf 1153022671488221232) (lf 4228325409) (lf 4228325409)) (lf 135805324288167) (lf 3342661)) (node (node (lf 88859811120685952419553286) (lf 1135039055815114836) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 13758980291) (lf 1957999) (lf 1026915281966759980))) (node (node (node (lf 1630343) (lf 131953878499386) (lf 1630343) (lf 1630343)) (node (lf 3288702993) (lf 140752723574840) (lf 3288702993) (lf 3288702993)) (lf 48933972254741) (lf 17114783927)) (node (node (lf 5436219409) (lf 9298140892434703007788) (lf 5436219409) (lf 5436219409)) (node (lf 8120639513) (lf 1153018271696814102) (lf 8120639513) (lf 8120639513)) (lf 6376054863) (lf 3162383)) (node (node (lf 12550627467) (lf 9372026955618059157562) (lf 12550627467) (lf 12550627467)) (node (lf 14161633475) (lf 1153024871048380472) (lf 14161633475) (lf 14161633475)) (lf 108807751488355205487591464) (lf 3309929)) (node (node (lf 7046897705) (lf 9372081016405773746266) (lf 7046897705) (lf 7046897705)) (lf 114912724082885) (lf 17114718415) (lf 1035940073541779532))) (node (node (node (lf 1253521) (lf 14630469716) (lf 1253521) (lf 1253521)) (node (lf 1499315) (lf 1044959921273897028) (lf 1499315) (lf 1499315)) (lf 122609976631447) (lf 2056379)) (node (node (lf 10403094675) (lf 113255335444526) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 7674674284960909033504) (lf 1548349) (lf 1548349)) (lf 778321) (lf 3244315)) (node (node (lf 846764701211852940) (lf 9298140910026889052236) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 98531217821732469624815622) (lf 1153043563014766652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 614443) (lf 3424633)) (node (node (lf 11611234467) (lf 1044959917515800588) (lf 11611234467) (lf 11611234467)) (lf 52232104534031) (lf 9445818464107210014928) (lf 1135024762768031830)))) (node (node (node (node (lf 286739) (lf 112161729380396) (lf 286739) (lf 286739)) (node (lf 130304007577765) (lf 1022424878290599968) (lf 130304007577765) (lf 130304007577765)) (lf 62127843434513) (lf 2023603)) (node (node (lf 7453250302387237781643) (lf 17046683768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675118133396) (lf 1153018271025725452) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 119311374549144) (lf 9445881521099734106302)) (node (node (lf 7896026202252887867526) (lf 1144039658134208558) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576148527) (lf 1153024869706203172) (lf 34638576148527) (lf 34638576148527)) (lf 107598678076773038304280612) (lf 3424567)) (node (node (lf 11342749859) (lf 1135026961187029076) (lf 11342749859) (lf 11342749859)) (lf 14564270279) (lf 7315693613) (lf 1089582))) (node (node (node (lf 565253) (lf 112162400469046) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169894) (lf 1044959919260631078) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5839167571) (lf 2023543)) (node (node (lf 927820697673220230) (lf 927836086876094508) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 135802102669463) (lf 1153035863346249742) (lf 135802102669463) (lf 135802102669463)) (lf 745557) (lf 3383707)) (node (node (lf 14563877015) (lf 918836584202731578) (lf 14563877015) (lf 14563877015)) (node (lf 4094042145) (lf 7969849220534656024624) (lf 4094042145) (lf 4094042145)) (lf 9076870068535266394278) (lf 3424599)) (node (node (lf 8486322021408760414342) (lf 9298140915524447191126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14698537163) (lf 7584210991) (lf 139647037456430))) (node (node (node (lf 335889) (lf 113263388508236) (lf 335889) (lf 335889)) (node (lf 91882494582086001678942224) (lf 1044959920737026108) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 52232775720983) (lf 66527500640313)) (node (node (lf 14026940559) (lf 9372026947921477763116) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 1153040261929697302) (lf 1531963) (lf 1531963)) (lf 69825364451407) (lf 3178773)) (node (node (lf 120409073868939) (lf 981896874993287244) (lf 120409073868939) (lf 120409073868939)) (node (lf 97926090784102505085681668) (lf 1153035866164822072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 132506789388457) (lf 3285391)) (node (node (lf 15637749927) (lf 9372081021903331885156) (lf 15637749927) (lf 15637749927)) (lf 130306155323533) (lf 13577312605488510992432) (lf 119855693643860))) (node (node (node (lf 1646745) (lf 983124) (lf 1646745) (lf 1646745)) (node (lf 12550856883) (lf 1044959921408114758) (lf 12550856883) (lf 12550856883)) (lf 135804653068439) (lf 1153060609606975676)) (node (node (lf 12013723795) (lf 113257751363630) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 8191201133424225517600) (lf 8389107757) (lf 8389107757)) (lf 6376005665) (lf 3227941)) (node (node (lf 103364428988556) (lf 981897974504915022) (lf 103364428988556) (lf 103364428988556)) (node (lf 8486430125394151096454) (lf 1153040264614051902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941707) (lf 3539321)) (node (node (lf 12550758539) (lf 140754333843470) (lf 12550758539) (lf 12550758539)) (lf 114912858300559) (lf 9445818464106941382832) (lf 1035953267681312868)))) (node (node (node (node (lf 1597575) (lf 138550008840236) (lf 1597575) (lf 1597575)) (node (lf 130304812884109) (lf 1044959918857977888) (lf 130304812884109) (lf 130304812884109)) (lf 114912858317001) (lf 1859763)) (node (node (lf 81000834017446539126980612) (lf 963864884029014060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638441930775) (lf 1153035863212032012) (lf 34638441930775) (lf 34638441930775)) (lf 14564262040) (lf 141304359002353)) (node (node (lf 2214797335) (lf 139646433427502) (lf 2214797335) (lf 2214797335)) (node (lf 140200551866551) (lf 1153022670817132582) (lf 140200551866551) (lf 140200551866551)) (lf 8707908163813707907236) (lf 3473723)) (node (node (lf 15369314469) (lf 125352379449428) (lf 15369314469) (lf 15369314469)) (lf 15638012101) (lf 16175177933) (lf 14630821978))) (node (node (node (lf 1613957) (lf 131953610063926) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 1022424879364341808) (lf 1450033) (lf 1450033)) (lf 14430134467) (lf 8121147447)) (node (node (lf 1140973581) (lf 94566053740588) (lf 1140973581) (lf 1140973581)) (node (lf 7010591510958326464662) (lf 1153018271562596372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 696397) (lf 3293449)) (node (node (lf 12416458905) (lf 981886979388637242) (lf 12416458905) (lf 12416458905)) (node (lf 1441185969645944864) (lf 1153030368069730352) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 62129454243941) (lf 3440993)) (node (node (lf 2751782949) (lf 9298239994716249522262) (lf 2751782949) (lf 2751782949)) (lf 8043708269824413548682) (lf 8523735119) (lf 1144014369970962486))) (node (node (node (lf 79791760605869320014184452) (lf 131955086458956) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131953275011240) (lf 972881979761164350) (lf 131953275011240) (lf 131953275011240)) (lf 103367511432038939215151126) (lf 13872496542763149099064)) (node (node (lf 11879587985) (lf 1035927976698888238) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550600218) (lf 1153035864151556122) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 140202699612367) (lf 3326229)) (node (node (lf 12684894363) (lf 1135019264605585484) (lf 12684894363) (lf 12684894363)) (node (lf 1026930679425286276) (lf 1153025970828460092) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1049465172316979368) (lf 3457393)) (node (node (lf 12416589993) (lf 9372081023002843512934) (lf 12416589993) (lf 12416589993)) (lf 1062963875027697804) (lf 132507191877809) (lf 126452897726548))) (node (node (node (lf 1006739467) (lf 14362280022) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 140752723771472) (lf 12550824083) (lf 12550824083)) (lf 9076798002144061571222) (lf 14093884496544902529118)) (node (node (lf 1220629) (lf 8053751854) (lf 1220629) (lf 1220629)) (node (lf 16980091067) (lf 8191210140623480274976) (lf 16980091067) (lf 16980091067)) (lf 5973352481) (lf 3211559)) (node (node (lf 270353) (lf 9298140911126400680014) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 1153040265150922822) (lf 1646665) (lf 1646665)) (lf 1958091) (lf 3391869)) (node (node (lf 26941055082509) (lf 140752723279892) (lf 26941055082509) (lf 26941055082509)) (lf 122609439695047) (lf 958515) (lf 1144039658604183652)))) (node (node (node (node (lf 1335443) (lf 13825065006) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 1022424878559035428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 132505178579145) (lf 8389599349)) (node (node (lf 11611021453) (lf 819749695819005996) (lf 11611021453) (lf 11611021453)) (node (lf 93696104730989123407855638) (lf 1153009475066789902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 122610245066955) (lf 17249059056)) (node (node (lf 3825410069) (lf 9371864823832450269238) (lf 3825410069) (lf 3825410069)) (node (lf 17047216310) (lf 1153040263003439142) (lf 17047216310) (lf 17047216310)) (lf 57731273252903) (lf 3522881)) (node (node (lf 56628540203047) (lf 126451891093588) (lf 56628540203047) (lf 56628540203047)) (lf 5302231115) (lf 15906676909) (lf 16912523388))) (node (node (node (lf 581639) (lf 112162668904506) (lf 581639) (lf 581639)) (node (lf 62125695688745) (lf 140754334122032) (lf 62125695688745) (lf 62125695688745)) (lf 981902380672499858) (lf 7986798679)) (node (node (lf 2214731789) (lf 8855401020266358947884) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 7969930269934786052116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1826911) (lf 3244301)) (node (node (lf 1270046982567772170) (lf 963872582892437562) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13624713411) (lf 1153040263674527792) (lf 13624713411) (lf 13624713411)) (lf 66528037642341) (lf 3457381)) (node (node (lf 3825541157) (lf 9298185953719744233562) (lf 3825541157) (lf 3825541157)) (lf 5436448837) (lf 17114734831) (lf 102263507845178))) (node (node (node (lf 1646727) (lf 131955220676686) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 1022425980218163268) (lf 1466419) (lf 1466419)) (lf 135804653084887) (lf 1007675)) (node (node (lf 1543675923) (lf 927853678659469358) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 7674638256163890004000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 139652943790294) (lf 3277079)) (node (node (lf 10805747853) (lf 8412697194487219961932) (lf 10805747853) (lf 10805747853)) (node (lf 47834058006599) (lf 7969930291925018607676) (lf 47834058006599) (lf 47834058006599)) (lf 892971) (lf 3424627)) (node (node (lf 3154485291) (lf 1022413881831981068) (lf 3154485291) (lf 3154485291)) (lf 44535523139599) (lf 141303419314385) (lf 138546787287047))) (node (node (node (lf 10403029131) (lf 138553095848026) (lf 10403029131) (lf 10403029131)) (node (lf 12416491669) (lf 140752723837016) (lf 12416491669) (lf 12416491669)) (lf 1777753) (lf 115457101795695841518534718)) (node (node (lf 1253525) (lf 1035945568885194798) (lf 1253525) (lf 1253525)) (node (lf 16980091053) (lf 7969930276531855818784) (lf 16980091053) (lf 16980091053)) (lf 843875) (lf 3457325)) (node (node (lf 11208532131) (lf 9298239990318203011150) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1153043564893814872) (lf 5436416069) (lf 5436416069)) (lf 1663147) (lf 3506557)) (node (node (lf 90673421238059478307651596) (lf 140752723296278) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 8781587041621250719886) (lf 111830139851395718072385586) (lf 1144040758115811430))))) (node (node (node (node (node (lf 548871) (lf 1144052852877934716) (lf 548871) (lf 548871)) (node (lf 103915460059277) (lf 1022413883174158368) (lf 103915460059277) (lf 103915460059277)) (lf 5436465229) (lf 2007219)) (node (node (lf 13624270987) (lf 16107110512) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675520901284) (lf 7969714092754625363980) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 5973385289) (lf 140204310388927)) (node (node (lf 118209782145171) (lf 1080983764853276718) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 1153043561135718432) (lf 4228309039) (lf 4228309039)) (lf 1876069) (lf 3309873)) (node (node (lf 55528357404707) (lf 1035947767908483156) (lf 55528357404707) (lf 55528357404707)) (lf 7047159881) (lf 7584194637) (lf 3441023))) (node (node (node (lf 106501) (lf 16912449582) (lf 106501) (lf 106501)) (node (lf 26941189316623) (lf 1022421580158320678) (lf 26941189316623) (lf 26941189316623)) (lf 1080978823360086160) (lf 16980549861)) (node (node (lf 9961448974183116652550) (lf 8412634126500250615852) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802505339063) (lf 1153024868229808142) (lf 135802505339063) (lf 135802505339063)) (lf 1126021967331803290) (lf 3482023)) (node (node (lf 10268893333) (lf 9372026953419035902006) (lf 10268893333) (lf 10268893333)) (node (lf 4228259873) (lf 8191201142220318539824) (lf 4228259873) (lf 4228259873)) (lf 128108608413863) (lf 3260743)) (node (node (lf 127005875298467) (lf 138546787582036) (lf 127005875298467) (lf 127005875298467)) (lf 14698520779) (lf 7584211047) (lf 94566926450732))) (node (node (node (lf 204807) (lf 12483231802) (lf 204807) (lf 204807)) (node (lf 7583703085) (lf 1022421581634715708) (lf 7583703085) (lf 7583703085)) (lf 5704818709) (lf 16577781975)) (node (node (lf 9731956877) (lf 9371927868729675431980) (lf 9731956877) (lf 9731956877)) (node (lf 12416639145) (lf 1153022669743390742) (lf 12416639145) (lf 12416639145)) (lf 8523604055) (lf 3211535)) (node (node (lf 14698111115) (lf 1144016568390189114) (lf 14698111115) (lf 14698111115)) (node (lf 8338874188302428700867) (lf 7674701319752812838968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132506789404901) (lf 3359083)) (node (node (lf 11342766245) (lf 9371981942711529554020) (lf 11342766245) (lf 11342766245)) (lf 114912724082829) (lf 1974385) (lf 112159246712908))) (node (node (node (lf 1384593) (lf 15301640276) (lf 1384593) (lf 1384593)) (node (lf 1532083) (lf 140752723673156) (lf 1532083) (lf 1532083)) (lf 118211661586583) (lf 14020088513050675347516)) (node (node (lf 12013707411) (lf 963883575726948398) (lf 12013707411) (lf 12013707411)) (node (lf 4094124077) (lf 8191183119025716002848) (lf 4094124077) (lf 4094124077)) (lf 778273) (lf 3277083)) (node (node (lf 87971266199692) (lf 9371927886321861476428) (lf 87971266199692) (lf 87971266199692)) (node (lf 118211393151171) (lf 1153049060572987452) (lf 118211393151171) (lf 118211393151171)) (lf 109412288176133264657432618) (lf 3449251)) (node (node (lf 12550774955) (lf 140752723214348) (lf 12550774955) (lf 12550774955)) (lf 52232104501263) (lf 9445818464107210014896) (lf 1135024762902249558)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543412780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 1022425977802244128) (lf 103915728511117) (lf 103915728511117)) (lf 7583965261) (lf 2056419)) (node (node (lf 1155085) (lf 139654889193596) (lf 1155085) (lf 1155085)) (node (lf 1098981675520786580) (lf 1153022669072302092) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 14564376728) (lf 9445881521099733975230)) (node (node (lf 963870386017198214) (lf 1135033558256893998) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 69823216705591) (lf 1153040262869221412) (lf 69823216705591) (lf 69823216705591)) (lf 128108474179749) (lf 3359035)) (node (node (lf 11611185315) (lf 1144034160575987796) (lf 11611185315) (lf 11611185315)) (lf 15638012103) (lf 8389500973) (lf 12483338298))) (node (node (node (lf 1155205) (lf 12214501430) (lf 1155205) (lf 1155205)) (node (lf 91277957880799342247591950) (lf 140752723427366) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 6107603027) (lf 8523817079)) (node (node (lf 113259362508934) (lf 7896134299634698403884) (lf 113259362508934) (lf 113259362508934)) (node (lf 100617327796375) (lf 1153040261392826382) (lf 100617327796375) (lf 100617327796375)) (lf 745549) (lf 3211529)) (node (node (lf 10805780629) (lf 8486421110491804434490) (lf 10805780629) (lf 10805780629)) (node (lf 3825606689) (lf 8191210149419573297200) (lf 3825606689) (lf 3825606689)) (lf 9076843046387410583718) (lf 3473751)) (node (node (lf 1035927981128999046) (lf 9371927891819419615318) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 13893197963) (lf 8523735143) (lf 837769595174993974))) (node (node (node (lf 598033) (lf 13690896460) (lf 598033) (lf 598033)) (node (lf 132503030833321) (lf 140752723607612) (lf 132503030833321) (lf 132503030833321)) (lf 48934106488855) (lf 13872496543863466164312)) (node (node (lf 10805715085) (lf 1144008871808794668) (lf 10805715085) (lf 10805715085)) (node (lf 34638710399003) (lf 1153018271965249562) (lf 34638710399003) (lf 34638710399003)) (lf 69825364418639) (lf 3195157)) (node (node (lf 981886983751221386) (lf 1026932871938080844) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840311491) (lf 1153040264211398712) (lf 125907840311491) (lf 125907840311491)) (lf 1080992019110461640) (lf 3375473)) (node (node (lf 11879653541) (lf 9298240003512342544486) (lf 11879653541) (lf 11879653541)) (lf 1062963875027697860) (lf 13577312605488510795824) (lf 119855827861588))) (node (node (node (lf 1646761) (lf 16912449620) (lf 1646761) (lf 1646761)) (node (lf 12282388643) (lf 140752723689542) (lf 12282388643) (lf 12282388643)) (lf 135804116066455) (lf 1153060609606910140)) (node (node (lf 14161207443) (lf 1135020364117164078) (lf 14161207443) (lf 14161207443)) (node (lf 12685107373) (lf 1153024869437767712) (lf 12685107373) (lf 12685107373)) (lf 729169) (lf 3260709)) (node (node (lf 103364831641740) (lf 8043744299713359953998) (lf 103364831641740) (lf 103364831641740)) (node (lf 8486466154191170060422) (lf 1153043563148984382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941675) (lf 3187075)) (node (node (lf 837764100167843978) (lf 1022424877485293588) (lf 837764100167843978) (lf 837764100167843978)) (lf 122609573945543) (lf 9445818463007429755056) (lf 125353252028516)))) (node (node (node (node (lf 1204363) (lf 139649520484396) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 140752723378208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 132505178595533) (lf 1728691)) (node (node (lf 9887797121270329483268) (lf 981879282806931500) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339772698647) (lf 1153043559793541132) (lf 31339772698647) (lf 31339772698647)) (lf 1794139) (lf 141304291885296)) (node (node (lf 3825410071) (lf 1144052852273938478) (lf 3825410071) (lf 3825410071)) (node (lf 12819316918) (lf 1153024869840420902) (lf 12819316918) (lf 12819316918)) (lf 9003056068993060733092) (lf 3350935)) (node (node (lf 15369347237) (lf 1135032458745249876) (lf 15369347237) (lf 15369347237)) (lf 14564335817) (lf 16175177901) (lf 14630838362))) (node (node (node (lf 122887) (lf 12214796342) (lf 122887) (lf 122887)) (node (lf 3288719405) (lf 1022431476434206768) (lf 3288719405) (lf 3288719405)) (lf 14430134419) (lf 8523800679)) (node (node (lf 2214731791) (lf 1135001672419541036) (lf 2214731791) (lf 2214731791)) (node (lf 9076653869361651925158) (lf 7969840197942238478356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1024085) (lf 3326217)) (node (node (lf 14563942553) (lf 1035930175722389562) (lf 14563942553) (lf 14563942553)) (node (lf 1597507) (lf 7969930285327948841008) (lf 1597507) (lf 1597507)) (lf 66527500755045) (lf 3490145)) (node (node (lf 3288670247) (lf 1144031961552978006) (lf 3288670247) (lf 3288670247)) (lf 1679437) (lf 8523735087) (lf 918836587491065914))) (node (node (node (lf 1187975) (lf 138552156323916) (lf 1187975) (lf 1187975)) (node (lf 131953275011216) (lf 1044959920871243838) (lf 131953275011216) (lf 131953275011216)) (lf 122610110882003) (lf 1024123)) (node (node (lf 14027071633) (lf 100063611633710) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124557991190806554) (lf 1153040262198132762) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 140202699579599) (lf 3162391)) (node (node (lf 10403094669) (lf 1144026463994544204) (lf 10403094669) (lf 10403094669)) (node (lf 1026932878448541828) (lf 7969876248729490063420) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1080992019110232232) (lf 3482023)) (node (node (lf 15637815465) (lf 9372081028500401651824) (lf 15637815465) (lf 15637815465)) (lf 1062962225558880396) (lf 132507057856721) (lf 8053751815))) (node (node (node (lf 1812045835) (lf 138552827412566) (lf 1812045835) (lf 1812045835)) (node (lf 12416606357) (lf 999917871176597592) (lf 12416606357) (lf 12416606357)) (lf 9076770979996205891734) (lf 14093884496544902529086)) (node (node (lf 1243006692703223812) (lf 138546787287086) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1548461) (lf 1153025968949411872) (lf 1548461) (lf 1548461)) (lf 1585318751787155488) (lf 3309863)) (node (node (lf 10805772432) (lf 9371927887421373104206) (lf 10805772432) (lf 10805772432)) (node (lf 4899528773) (lf 8191327260602071187536) (lf 4899528773) (lf 4899528773)) (lf 1958059) (lf 3416479)) (node (node (lf 33538393350157) (lf 1022420479572934678) (lf 33538393350157) (lf 33538393350157)) (lf 122609439662223) (lf 974947) (lf 1144039658738401380)))) (node (node (node (node (lf 1597587) (lf 688174) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 1022435873675477028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 132505178579089) (lf 8121131109)) (node (node (lf 13758505101) (lf 9297978762848117375020) (lf 13758505101) (lf 13758505101)) (node (lf 105015777091763) (lf 1153011674090078222) (lf 105015777091763) (lf 105015777091763)) (lf 122610245066907) (lf 17249042672)) (node (node (lf 5972893717) (lf 100063611879478) (lf 5972893717) (lf 5972893717)) (node (lf 4228358193) (lf 1153043561538371622) (lf 4228358193) (lf 4228358193)) (lf 108203214782563847118798918) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 1135033558256894036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6107537483) (lf 16980484301) (lf 16912449543))) (node (node (node (lf 1171591) (lf 12482936890) (lf 1171591) (lf 1171591)) (node (lf 3288719377) (lf 1022420481854636088) (lf 3288719377) (lf 3288719377)) (lf 5704933445) (lf 7986798647)) (node (node (lf 3288473613) (lf 963864886311043116) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 1153035863748902932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6376087639) (lf 3260685)) (node (node (lf 1270064574753816586) (lf 9298140900131284402234) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 14161584323) (lf 1153043562209460272) (lf 14161584323) (lf 14161584323)) (lf 62129454227529) (lf 3359079)) (node (node (lf 7046766629) (lf 9298194960918998990938) (lf 7046766629) (lf 7046766629)) (lf 44535388872717) (lf 16175194319) (lf 112159246417996))) (node (node (node (lf 1187973) (lf 138552290541646) (lf 1187973) (lf 1187973)) (node (lf 3959873587) (lf 1022431477776384068) (lf 3959873587) (lf 3959873587)) (lf 122610110881943) (lf 2072827)) (node (node (lf 1812111379) (lf 981896874993221678) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 7969786161343779700768) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 139652943790286) (lf 3326231)) (node (node (lf 12684894357) (lf 8486484170782192386124) (lf 12684894357) (lf 12684894357)) (node (lf 47834057990211) (lf 1153035866433257532) (lf 47834057990211) (lf 47834057990211)) (lf 909411) (lf 3252619)) (node (node (lf 3959791659) (lf 1022418279878557708) (lf 3959791659) (lf 3959791659)) (lf 52232238784583) (lf 141303419314353) (lf 138547525812308))) (node (node (node (lf 11476770955) (lf 139652607492186) (lf 11476770955) (lf 11476770955)) (node (lf 16443187365) (lf 140752723886174) (lf 16443187365) (lf 16443187365)) (lf 5973401685) (lf 141304358953183)) (node (node (lf 1237015) (lf 1080981565829988398) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 8191291205416773091360) (lf 1564735) (lf 1564735)) (lf 1876195) (lf 3522861)) (node (node (lf 11476967587) (lf 981902372551442516) (lf 11476967587) (lf 11476967587)) (node (lf 5973286981) (lf 1153049062452035672) (lf 5973286981) (lf 5973286981)) (lf 9224444023323630321834) (lf 3539325)) (node (node (lf 97318390292645) (lf 1022424877887946778) (lf 97318390292645) (lf 97318390292645)) (lf 8781650092566125297806) (lf 2023669) (lf 1144040757645852679))))) (node (node (node (node (node (lf 155659) (lf 11543101484) (lf 155659) (lf 155659)) (node (lf 103915728511141) (lf 1022418281220735008) (lf 103915728511141) (lf 103915728511141)) (lf 62127843434573) (lf 2023651)) (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675520901268) (lf 1153009474932572172) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 8120901717) (lf 140204310257855)) (node (node (lf 819738705199775878) (lf 119854821228590) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341879) (lf 1153049058693939232) (lf 8523341879) (lf 8523341879)) (lf 57731139018789) (lf 3359031)) (node (node (lf 10773096719422698307588) (lf 1080983764853276756) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 13490512069) (lf 7584194605) (lf 3473791))) (node (node (node (lf 172037) (lf 17046683694) (lf 172037) (lf 172037)) (node (lf 34637770711055) (lf 1022424878693253158) (lf 34637770711055) (lf 34637770711055)) (lf 1080978823225868432) (lf 2072821)) (node (node (lf 9961593089371192508422) (lf 8855355984270085161004) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101717107859607) (lf 1153029266276384782) (lf 101717107859607) (lf 101717107859607)) (lf 1126020317460381850) (lf 3514795)) (node (node (lf 10805780631) (lf 1144014369366933558) (lf 10805780631) (lf 10805780631)) (node (lf 4094107697) (lf 1153024870511509552) (lf 4094107697) (lf 4094107697)) (lf 135805189808295) (lf 3342663)) (node (node (lf 819747502366670982) (lf 139646433427540) (lf 819747502366670982) (lf 819747502366670982)) (lf 13758980235) (lf 8523751535) (lf 1144008872278605868))) (node (node (node (lf 598023) (lf 138550948364346) (lf 598023) (lf 598023)) (node (lf 7583703081) (lf 1022424880169648188) (lf 7583703081) (lf 7583703081)) (lf 1761367) (lf 16577781943)) (node (node (lf 10805715087) (lf 9371981911925203976236) (lf 10805715087) (lf 10805715087)) (node (lf 12416639129) (lf 1153024868766679062) (lf 12416639129) (lf 12416639129)) (lf 8523604047) (lf 3244303)) (node (node (lf 14698373275) (lf 9372080998813587701818) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 8191210153817619808312) (lf 1613893) (lf 1613893)) (lf 132506789404873) (lf 3391851)) (node (node (lf 11879653543) (lf 9372026978707803340900) (lf 11879653543) (lf 11879653543)) (lf 130306155323589) (lf 62129454063665) (lf 1135019265344110668))) (node (node (node (lf 1646737) (lf 15435874388) (lf 1646737) (lf 1646737)) (node (lf 1466531) (lf 972886377807675462) (lf 1466531) (lf 1466531)) (lf 135804653068487) (lf 1153060609606975724)) (node (node (lf 14161191059) (lf 981897974504865838) (lf 14161191059) (lf 14161191059)) (node (lf 8389107771) (lf 1153022670414479392) (lf 8389107771) (lf 8389107771)) (lf 6376071249) (lf 3178789)) (node (node (lf 103364831690900) (lf 9372081008709192351820) (lf 103364831690900) (lf 103364831690900)) (node (lf 127008023109831) (lf 7969930293024530235454) (lf 127008023109831) (lf 127008023109831)) (lf 1958125) (lf 3473785)) (node (node (lf 11611234443) (lf 1022424877082640398) (lf 11611234443) (lf 11611234443)) (lf 100949364644900102929465358) (lf 8892402629997261095088) (lf 1135026961791287386)))) (node (node (node (node (lf 1138821) (lf 119858310889516) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 1022431475360464928) (lf 130304812916909) (lf 130304812916909)) (lf 7583965257) (lf 2056403)) (node (node (lf 9887652990688889487364) (lf 918828887084220460) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1499191) (lf 1153024868095590412) (lf 1499191) (lf 1499191)) (lf 119311374549144) (lf 9445881521099197104318)) (node (node (lf 963870385950048390) (lf 1144040757645852718) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 69823216705583) (lf 1153043561404153892) (lf 69823216705583) (lf 69823216705583)) (lf 9003074085041039229124) (lf 3391803)) (node (node (lf 15369281699) (lf 1035953265466703956) (lf 15369281699) (lf 15369281699)) (lf 14027399365) (lf 16175177957) (lf 13691314252))) (node (node (node (lf 1220741) (lf 125356540198966) (lf 1220741) (lf 1220741)) (node (lf 91277957943850287122137102) (lf 1022418282294476848) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6107619411) (lf 8121147495)) (node (node (lf 113259295359110) (lf 963864884029325356) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642742935) (lf 1153043559927758862) (lf 105015642742935) (lf 105015642742935)) (lf 1024091) (lf 3227913)) (node (node (lf 12416393365) (lf 9371864826031473524794) (lf 12416393365) (lf 12416393365)) (node (lf 1441185969646010416) (lf 1153025970023153712) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 9076870067985174806694) (lf 3391835)) (node (node (lf 1035927981061849222) (lf 9298185951520720978006) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14698504387) (lf 7449927759) (lf 1080963975053443126))) (node (node (node (lf 598041) (lf 117661435084876) (lf 598041) (lf 598041)) (node (lf 132503030833297) (lf 140754334220348) (lf 132503030833297) (lf 132503030833297)) (lf 52232641372183) (lf 13872496543863466164280)) (node (node (lf 11879456909) (lf 9372080991117006307372) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665770) (lf 1153024869035114522) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 122610245099727) (lf 3277077)) (node (node (lf 10805797013) (lf 1035940071327039564) (lf 10805797013) (lf 10805797013)) (node (lf 918844288368394372) (lf 1153043562746331192) (lf 918844288368394372) (lf 918844288368394372)) (lf 1080992019110461608) (lf 3408241)) (node (node (lf 12416524453) (lf 9372026979807314968678) (lf 12416524453) (lf 12416524453)) (lf 936861435992506508) (lf 132507192074449) (lf 125351037140999))) (node (node (node (lf 7379454317793767374980) (lf 17046683732) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282388627) (lf 1022435876628267088) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061571270) (lf 1139548161054703804)) (node (node (lf 12013756563) (lf 117653516222510) (lf 12013756563) (lf 12013756563)) (node (lf 1548475) (lf 7674701306558673305632) (lf 1548475) (lf 1548475)) (lf 729121) (lf 3309861)) (node (node (lf 1318945) (lf 9298122896727891165262) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093574) (lf 7969930296323065118788) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1958115) (lf 3219847)) (node (node (lf 1417261) (lf 1022435872601735188) (lf 1417261) (lf 1417261)) (lf 114912858267791) (lf 974965) (lf 125352379449351)))) (node (node (node (node (lf 1335435) (lf 12214255662) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 1022418281489170468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 132505178595529) (lf 9224480056518695862450)) (node (node (lf 11610988683) (lf 1135001672419229740) (lf 11610988683) (lf 11610988683)) (node (lf 34638307581975) (lf 1153002877996924942) (lf 34638307581975) (lf 34638307581975)) (lf 6376087579) (lf 17249059068)) (node (node (lf 5972893719) (lf 9371783759039157452854) (lf 5972893719) (lf 5972893719)) (node (lf 139650796044470) (lf 8191210143922015158310) (lf 139650796044470) (lf 139650796044470)) (lf 9003074083391570215076) (lf 3375425)) (node (node (lf 8412490009117514285188) (lf 1144039658134208596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15638077641) (lf 16980484325) (lf 15436144742))) (node (node (node (lf 188423) (lf 138550679928886) (lf 188423) (lf 188423)) (node (lf 62125695688749) (lf 1044959919931719728) (lf 62125695688749) (lf 62125695688749)) (lf 14698569923) (lf 8523800663)) (node (node (lf 3288473615) (lf 1144008871808499756) (lf 3288473615) (lf 3288473615)) (node (lf 9076653869361651925142) (lf 1153024868632461332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1024077) (lf 3178765)) (node (node (lf 14564139161) (lf 102262635135034) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 1153035865627951152) (lf 4765294659) (lf 4765294659)) (lf 66528037642343) (lf 3391845)) (node (node (lf 3825541159) (lf 9372081014206750490710) (lf 3825541159) (lf 3825541159)) (lf 44535388921869) (lf 7449731119) (lf 1026922978548154426))) (node (node (node (lf 1253511) (lf 13825114190) (lf 1253511) (lf 1253511)) (node (lf 131953274978448) (lf 140752723623998) (lf 131953274978448) (lf 131953274978448)) (lf 119311441748119) (lf 1040507)) (node (node (lf 14027202705) (lf 102260219002926) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 1153011675298037792) (lf 105015911211163) (lf 105015911211163)) (lf 1144036915530088654) (lf 3211543)) (node (node (lf 12684845205) (lf 8412679180088710447180) (lf 12684845205) (lf 12684845205)) (node (lf 1026932878649892996) (lf 1153029269363392572) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1080992018976014504) (lf 3359091)) (node (node (lf 15637881001) (lf 1144052852273938552) (lf 15637881001) (lf 15637881001)) (lf 1062963875027648652) (lf 141303419347153) (lf 9060679764))) (node (node (node (lf 1812062219) (lf 126458467762266) (lf 1812062219) (lf 1812062219)) (node (lf 12685090981) (lf 1044959922616074328) (lf 12685090981) (lf 12685090981)) (lf 9076798002144061472918) (lf 14093884496544902398014)) (node (node (lf 10182981044251920580612) (lf 139646433132590) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091053) (lf 7969876233336327274528) (lf 16980091053) (lf 16980091053)) (lf 1859683) (lf 3375405)) (node (node (lf 1335331) (lf 9298185947122674466894) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 1153040265822011472) (lf 5436416071) (lf 5436416071)) (lf 1859787) (lf 3441021)) (node (node (lf 33538124849165) (lf 1022424877619511318) (lf 33538124849165) (lf 33538124849165)) (lf 8781650092566125297862) (lf 974899) (lf 1135033558995271782)))) (node (node (node (node (lf 1597603) (lf 14362001454) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488437388) (lf 1044959919126413348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1080978823360118984) (lf 8121131093)) (node (node (lf 13758734477) (lf 9371765739143089799212) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957911) (lf 1153012773601722382) (lf 101717107957911) (lf 101717107957911)) (lf 120410684874907) (lf 3195139)) (node (node (lf 3825475609) (lf 1144014369366638646) (lf 3825475609) (lf 3825475609)) (node (lf 4228358177) (lf 7674674293757002055728) (lf 4228358177) (lf 4228358177)) (lf 108203214782563847118798886) (lf 3227973)) (node (node (lf 88859811084653856798556166) (lf 1144040757645852756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6107553867) (lf 16980484269) (lf 16912539772))) (node (node (node (lf 1237127) (lf 119859250413626) (lf 1237127) (lf 1237127)) (node (lf 7583703087) (lf 1022424879901212728) (lf 7583703087) (lf 7583703087)) (lf 5973385285) (lf 17114783975)) (node (node (lf 5435957261) (lf 9298122878036193493036) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 1153009475603660822) (lf 1515577) (lf 1515577)) (lf 6376087631) (lf 3293453)) (node (node (lf 12550627475) (lf 9371972912422530613306) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 1153049059767681072) (lf 13624729795) (lf 13624729795)) (lf 66527500738633) (lf 3424615)) (node (node (lf 3825606697) (lf 9298239996915272777818) (lf 3825606697) (lf 3825606697)) (lf 5436448781) (lf 17114718439) (lf 963882479503720524))) (node (node (node (lf 1253509) (lf 139651802185806) (lf 1253509) (lf 1253509)) (node (lf 3959840803) (lf 1022435875822960708) (lf 3959840803) (lf 3959840803)) (lf 119311441649815) (lf 2089211)) (node (node (lf 1812127763) (lf 1080976068271767598) (lf 1812127763) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 8191147090228696973344) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 139652943757518) (lf 3162395)) (node (node (lf 12684894349) (lf 8855419052257054507084) (lf 12684894349) (lf 12684894349)) (node (lf 56630687948871) (lf 8191327249606954909756) (lf 56630687948871) (lf 56630687948871)) (lf 909355) (lf 3375481)) (node (node (lf 3959808043) (lf 1022420478901846028) (lf 3959808043) (lf 3959808043)) (lf 44535523106831) (lf 132506789224625) (lf 1026938371845161046))) (node (node (node (lf 13624254603) (lf 138553766936676) (lf 13624254603) (lf 13624254603)) (node (lf 16443187349) (lf 140754334498910) (lf 16443187349) (lf 16443187349)) (lf 66526426882133) (lf 141304358953151)) (node (node (lf 10256632912558071889926) (lf 117655797940270) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228341815) (lf 1153035864554209312) (lf 4228341815) (lf 4228341815)) (lf 1892579) (lf 3359023)) (node (node (lf 11476983971) (lf 1135024762163740756) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 1153049062854688862) (lf 7047028805) (lf 7047028805)) (lf 1941613) (lf 3359103)) (node (node (lf 103915728511147) (lf 1044959918455324698) (lf 103915728511147) (lf 103915728511147)) (lf 8781650092566125265038) (lf 2056437) (lf 1144040758250029158))))))
set_option maxRecDepth 524288 in
private def p18608 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197c346468b8cbe1a2a347c65f0d1d1a2632f86888cd7197c34841ad808206b20cbc031032d129633084a48947198425142e18cc60b82254c6610951128633084a0894f1984253465d8cba19aa0c0c50303010d162808344815f00f4057452f89fe14ba084c03f0211042e01f810a821f00fc087410d807e0432056c03d015902a601e80a8815700f405540a1805a0282083c03f020d144627e85108a2b13f428a452d89fe14b2295c4ff0a5514a627f852886a300cc1a8434f80660d3a1aac03306a90d4e019835286af00cc1ab42d98cc60b6216dc66305b50b7633182dc85bf198c16f451389fa144a28bc4fd0a2d19be32e866e8cdb197433646698cba19a2333c65d0ccd304e3308c1297e701045f94a8983ea07c454440858152020c042857c96a314dc1608b5098c72cfc59d864b16452326464823f048a225a464c911046a2322630c36d0a020d0430b4c5f8af207ac0f4861718bb10cc21a802098b715e42bb808b17c931665768b43065a2c9a62bc16d02ce01ec05044cd90ba133443a4c4f849e313a62acb4f065a2c12629c5bd07420ff2628c5bd082a17a2627c5bd083217a2626c4fb0b6218f40cd851e8e1b19543864c4b8c421624332c6550cc91bee3aa86fa979b16e42f2470d8cca2f3438647298eaa1ca2624c77d0d520cba623c02f00620994177828a988b077417283e68eb71d94214875a92eb25d40294c4380a625d404a4c4180ba01841284c3f8b761a2a61ec5b90a5530de178821c8e771d5439d45ad8b5a1472357c75d0d5e014a617c053185e061a53fc6210b1213e4144828703060b8c28586650e721d943bb46d58eda1b524d6c133186d1d663ba87590bf51ac635880528d9b1dbc36649758d721ab24b8c0db020125b653f865f12da12f425f84c112e125b6330865f12da26b4261897492db1314263896c92c7258c25584ad12a5258e4b184b3131530ee09581068e171d94385475b8eb617ea361c76d0d85132e61d84cb135530ee26484cd12e51ae63b786b8987304d461bc0d300dd30d606a806e986712bc4c14c3180a60624617c6e90d591ac635880f70e961b3a616c24f00dd30ae0e982508dd71d743754c298fe61fd40374c27819601ba4b7c13700dd132e265896e824704540918452984b19842e183ab0d2218242504c2381aa05d40358424984309cc1388bec983f197c31f85bf0d15123632d830d09191dfe06981748e931d24345472b8eca1caa3a0c7550e811c363bf870d0ceb195c33a85f7059d30765ca877087cf196c17f83e69837035c213806d04b1306617986630cd9305e5f2857c982b18d42d68672982715dc30884a698230d7c28e4c0f8a66172a606c3a10799302e1c9806e97e3198c5c182df170a09c41398bf09813164434d46df8eda1b7a5e4cbc900a52e0e331857b03d207ac5c145258a4a154a603c5930bc51d2630582d88acb1d242b24c058b761a22601c6410d11300632a86370ced2fbe331861504e209cc5f784a88ee7198c251861505c11a8e35187728e6b168439a4bff83ca0bc439ac09f04351a9e2dd868e891b18e433b44898d4e1cd223bc0e9021d0956244806b0919094e12a806504a511c623b860908e12ff62de857c97f70eb41d4802097f3195c31a85ad0ce92fde27f85c106ce19142974bf587422f723a2c1cb038a1442355c6ab0e8a15925f9c4ff0a0606a2397c7750e5d2fc61d88bef875e00825f6c3a7074600825f5c089068603c40104be9848a172a5f3c73f0f092f96280850300412f8e31b84cd0ce52f863b987750e9d2f7e5c3874c8dff1bfc3c0874c97bb16845dc4bdb8cae19d25ecc2450b992f5e04f821897ab2f343bf467b8cae19ea3a3c7010e7f1d9439f470383be08aa352c7470ac919ee0ed83090cf61e1c3528703046a08aa2b1c09f04390f9e12e82ce8443156c2b185cd04420f9a5e9c1df04ba0b525e8c391092519ce32b8672979f077c11f822a979b1e043b84bcb8eaa1c0a0d3c041034d2f263a586b08a4309bc30b80ed056d0a36020852103510a0e141860505192f1e02081c7034d039607380e50c2d2f1613282d89787041c324810888b7098c15b445588aa116c30b4bc1805e04bc0374bb38a4a0e345d94bbf82f6065a5dec1d10aa50fce1f9833f06d1153e2a78bbb06de0db41f6833907992eee1c383890799153e1f9854e9773198c0f2857c976701045d94bb7808207240374bb5874a15f25d9c1ab003e0db2230c46708c2185a5d8c38907da10925d7c043071a01ba5d6cb070b8e2bfa5d5c4ff0cbe18fc30b4ba9829e054c1454ba782b6057c1454ba58bba0b24035855497470e5c2ed85548dd31dbc3744b9f838a2e7a5d0c13302e92e7e020817b03552e7602081c703592e6e1cb806e9733018c2454b97885611f42284b958f021c32211c65704ba18e416a8b910ce9107e20f806708452e065c084a89727197417d866e8a1f13f42874b8d8c92185a38dc661074a129a354c6a90e352e2e3308431099e0eac250470f8cc210c426783ab095119e632b8b8d0d561dc45c5870f0d461e0c33b86790bde15643324b8b85a217cc5c54b918f062e3e3ba870e971b195c386877f05a217dc33b4b8b85a6156c3324b89890e19423a3c7750e8d2e1e3c0877e970b129c30a82de9707129c5c0c437087200822a7c33f06e115362a6806d0a9d) (ReplayFast.packedGroup 6 0x139c58183990aa92d2e31a84e509e22de2483c32d169613ac62a4635841a0914124823f0c821a3453f85c5083e0ed46898d030c6a109406580d115362a1c03980930d6e1b0c0524635960a0e5c1c48395160e11bc5818471086218d4573864b120e12fc4754d1380da01942124d03841a0cb453f85c5083e0914124823f0c821a34207842507120e54238863518aa33ce2748b4c881f03446818cf300e6103a681c0cb09ca2aba679c0d1076a029436286b9012a103e2728a94841b29fc2e2820d083e1acc1da8b3d19e62cec1ca84250162032c0688aa1151601cc04886b70d86344c052420d8b8a103c1068d03160a138c57f4d0381a6095c5a7c06902e9103e59e84e3166d08361068b3d09d62cda106c1730b8a094c0f78d0304ae06c40e981c709ca07bc0b9817116f22d3c58e840d081e0ca401c875d16c6083454a4d03819e03242728b79152a2abc204840d00e6340c0534d13847e17143598cf316760e5421280d509ca2b82679c4e918462b82359c0d7084a01b412b43cb8b3e0f16313866e85770f141e5857c85670aec30582b2833f1acc0cf46bf818a33ca077c0ef0c2d014606d80f6809f013c0268051030e1b8436886bf000f03d4003808e9a23111c2454d0f85560a7c30b4cd599aa03da686c50d06a5342e06e80f69a07340c0494d0987da11a41b44d0781b6341607b86cb0daa1cf2680c0731a01340e35c86c48d1703d434581009a03029c68086c48dc7037c09e81010db21b8a680c6b9012133fe03a808f19fb04f436f86b699f701e406280aa8ceb2e1c5ca86748e27184c30382b88beb196c2fa85650e261e1c33a45f58bea17e467ccbdb19ef2e441674cf5839e065a605c033181533ce03c80a099e312d4257898499df1c9c3274ced885e10ac4c54ceb8bf61d7a674c0df01fd339e03b80a697cf04bc1454a6994d228a428d8a768c6b0a8c09482c88b5b18d45fc8be70b59339603582c899c71c9c3c24ce182f2061a104c209032d337e1a983cc971b198c1358b8c99bb10ac2fd4cdb824e043266cc5c1034a14ba66bc0f50d171b3436b41bd837a2f2216ec2db05ba182c2ba868a99ab1af43674cd380c6095a668c0e90211333e0f282f105b1333632183130d15332e13586169993170432283670a51331e05d8094998b06541454cc385de2efa660c2ef195932fe1328c5f177d32f6160865097a718a45e94cbb98be0b7a65cc3a1190f17046434cb78c52143a65ac6450a5d114e23f8452996704940834cb1832a1442657c19b045532b613282da8c47186c31189a0995701b40348492995315ec10d42d184ba0b42653c3a109b1305e0e481ac8297052c0a482d7182d32960338174994704cc1644ca185da086a64fc063084d3276132828698cb0bc46324c9b824e041a63bc42b18ed32660ca859b0a2d325e0a38bf0992b0e946414c93828e1c6a648c2e503ba0b4a647c7270e2132360f282d89917099430b4c8983ca2efa643c36707ed321631f85bf0d11320e2d0809f07a532062c682eb0cc931fe29883590a5131f623d864c97ab2f543324c7b86720da263cc1cb034d014e1a5871500a531de23f845098eb165c31286668ea71d4c3268c738e4a1d7a638c2bf050931be04080a898db1a8c3b04c6b826e1242634c1d70aa1319e30e85350c9d31960f282de9887075c2aa4c1185de0b7a057c081015d2f4e0ca8284974b09545bd4b85810202aa5c0c0cb015929fe2e18c02935b1164248497181d2041a3c0c61f090e19323bac47108de10d4083476f890619323b6c1d50aa91d962e1868887f315cc1fc476388fe19323aec02518851d5e32a8a7e844316dc1104085807a02123aac66117011d4e31d8c108e93197c3a4467b8b6a19ea2a7c0430a9d1d2e0e98ba48e87198c5c24423861a108a39ec03712e116b627d85ac8e73074c4d645638b42158a185c30b17a50b4e32d82d28a1313e428440f5804e03d228ec4fb0a3906260148188830f00a40c3434b80560d2a049c0250125023e012808e812300940484095804a0252081c0370205040601b810081ff00dc07f40a5806a0292053c035014d067e01c819e834300e40d0419d807206720d1c039034503de01380f686c700ec1b1436180760d8233bc6570ced147e27d851e8df31dd437c47378eea1cda2fdc7810bf51c963c0873c8e0f1e04383400d8e960032390c74b0e411bb63a586ec8d7b1d2c35e46c98e961b2238fc74b0e491c763ae871e8db31d7436c46fd8e3a1bf22b2c7550ac91cc63aa87528e4f1d943b147238eca1ce238ac7150e451c1638a87268deb1cc43a146f18e621c12377c7310de91b8639886ee8d3f1dbc34f46b58ede1b82359c76d0de117ee3ab85fa80a71ad402946ad8d66014a350c6ad00a50036350800c8d3f1a7c00642cf8cb60b3a16ac65b05a90b4632d82d08933196424c450b89f2142a627c595189d30ee01f8c3a987f197c61f4c3d89fe30f2629c41518a531462c98c5097ff16845ff46a78cbe1a9a602c65f180930962698c249807197c6014bc3807e2f0a146c1c705192f8e0e281a68e8b13f43a24477807e11da5e2c5b317c52efe3318bc487e7010c1f94bb3838a2efa5d1c1cb17651a460eb8ba2835301040d441ab808206aa0d7c041035d0db6021836c86e3010c1b8436b80860daa1b4c04306d10dbe021836e8d1b)) (q (ReplayFast.packedGroup 6 0x2a6c0938039153e00ec55489eb13d20abc15882ad054e1484232810888db2afc556446588ca11b430b4acb839206aa55fc039153e00ec55489eb13d213cc2748aab155e0e241f68d0908d20dbc00e801f0682149c30b82ad021601a40d346f58a5e31e429446d18b320d3428b46c18c3a1b022ecc0cf01ae0f422e9c5d90ba615f22a1c5430dea1b42479c61511e512662bd81e903d61d52217c42f09312af61d08415190d2a561d284a08bdb1b2437245eb8bda159c2f54a8d8c2a12745c182e094fb32045f0881a936331b4326490789a219aa47fcadb15de0c8457147538b5213ec29b875291f704a408648f389520ec45f748eb86ce191423748e9893a2fc246dc53b0c9923563318cca91a71a4c33448bd839a0942459c6b30c9914763268c730a3922465ed855f059d207e393875085b309ac16c481b8b0e2fa23b6c53b0b951d762dd8c0287730ee40fd47378cbe190c38ac2630c2d1c162d38585081a1722378c6470c2d0fe62d3862d0a760fe45ed46eb8f0e1e1439d87270a16193c36ec18318e114e629c87868da71cdc3a746c599de1e12360c53b0a111ace39b87608d1f04d42e7c0d502e9155610f821b031a079c01045398e62172a208c4310e35103e2cd8cb087ff198c65f43f997be17221f5c3eb116212bc45a43eb895612d446143d7844e06721e7c0ed01d6185a138c3d70ad60f3a125c27103d20b7a124c375066e091e07b86d30695083e2b6857b07a508361cb84270baa173c2be42018732154c28b85550b1e154a0ffc6290a2d067e38286dc82e70fe41ff41718d5a1bc412540938492024c5828171167a08fc122832b16c60bd4403417182e201b403385c504ad05c61248093160a083464285c502e22de42798b7b04021244618806900c622f20b8c24901262c140b98171041a32142e2819f167a14f406b876d076a10945bf87650c862e7458e825700d212445bd8385041e06e401c8a7d0b8a1d740ff8a94833f09240498b0502e605c411f8247048a315419585c5190a310c5bf8b6307d6190c60b8b1d04ee00e45878179030e14e40cf86e687cb0d2c38a86c0840310442aa4093841a024c11f83e509ca08041248c850b8a103c2488069026e04ac0d6855515ce2afc56c8b07052a235429b88d2881f138458143e58c861d941f243eb8b8a1d94212840f083d08060498249041a08041f584eb09d209545bb43e587ca206a1f5caff175a139c1cc8b0284030fac1c48397072a01b40358093047e092410682010d1e190c16486b3065a33ca359cb0308922be2347c397072a32143b288e90d1e23aa31ac06d19c9080664288e504021d921f5c093047e08341f2c4c3103d0806036806b0c860b2444840938492171404984090c6a024c1ec820d190a17141b78201084a035c0658b3307ca2a82100c093081209242728afe8127092410685c501260ed4206863504022bfc59b84e916ee0fac24542018a7a080231ac06700da095c5708b3709d20e5459d453d81ae109a100cae1166e13a42138b991675024e124820d0b8a024c2728ae1019e080457f84e71606095c036841180d2122a100ca1503ff033c32f825304ae1acc100806d0b860aec21340938492083464285c5012602c40b9841115c22a1c57f80b31536095c359806d00d207540e381d307de12445838ad915ce2be431a8b02812709242e288b303fe1394543809315350fae0348cd2812701cc05386c50d72024c107c1ef04a507fe124865f0b8a0324129825703a614f45468a8713ca0ca42758a8f1526083c0ff86b307d6170c2be453d8192171412b81c7039a06c412981ef0492025435d853d15ae2b643758ce08a7b03242e2825700d201b4106817109d613a429e86b309162dda29ec025019232142e287650c862e74129825703de01b403481b103aa073404a8491161a1aec58d8b7d02f21bac01c81890a7a1aba459c249041a2b842748255167518d6224864b0a3626c2124c24911b618d445948db841a0952459c249041a1714459866d00ce01b41cc8c31117b095c59e48b3849222ca31ac4e30c6922ce5bc84ed16f522be1c6836e8d1f120c29b8b7c8c6b13845bb4249841a321431a85c30eca1a3c30386430491104e2098487090622ba209c8b308fa22f2124c5c5049208fc20980d511b619b40ba80690266049c0d68b4d15962c6c14a881691b70354468c06b02e9104e06a85c50826109c035806d072e0b24468441381aa171420988db169e155246dc0d5169e328c468c891090611f4479489191a223ec5a888fe849303544488249084d2246035806d072e0e241ca82c9035a095c59f8b331676318c5888b3d0a3611244d8424988260e84124825317ba0c52124c66d04922cf2369c7150da519b609a84908c6b1714611424989c22cea106c5c514fe18d46118635041a0914124823f0466300c2b985750ace29fc448880716f2236c25f866d04362a4c0a9815d15a62af406e8cfe8cdb057c04f81510cda129448484b711b9236e483821b013e236c33684b711d9241e17d88ed190612dc46d4891841a091411f8c030ae629fc204840d1122320c46d4635841a300c2ba856714fe18d45a58bd7120e075c2728c3196f2171c5bf4539805214e42998c3097af091411f823315fe2eb4204840d03a222445eb88da969718d41068c850b8a2d2c57f8b05175a) (ReplayFast.packedGroup 6 0x8fc29c4d1b81c204222cbc53b0b2d052e1d28593029534662c486210a15345e29d8cfa8b2f16ac2cb4d159a26050425184a508720ec40104d13886e0ebc2504cfb8c6633ea02fc03100c200bc02f82c9050534360c681809a17099463246c58a7218b4193853b0d8a042a29cc5a70b02042c29d853887cf0b9c0ef8c4b183a0f9a684c5351899341e17386650ee22e54181863907ce157c5ea4d05871a0da2607c23f181d1bf637e877c97ab2f545ed4d038a6631323e9c53b0fa52eb61358bac9977198c65d414b8cc6052a62fc66318bd31860218c608da30bd436845978b06165a33ac2e50ce9068e0dc81a280372fcc00d4bef81722fba100c1d7040130d601f8c349a03046c57c4b07822e2c1a67fc0b31a01319e3178c66970b07445c24b8187e22e021e2c2f90789338609a849099b306cc67046c18b021b0239ec64719b108260e68208870f044439e430b8cb60c2a022c03500890ac61c382b099970e441a94c998c52326263dc38718f52f8e0bd8be2976700c45d942d986260b62134c269199530865f68c21027e0b7a67dc2c10c9d1b4631481950ac61b440f381e3004209a407c828a99e70e9425245598ab2156c67c4cb78c8e14ba4b7c1d312dd0d461a8801901411c263ac870905312eb6632825086df0e241f6836e970b0e4c5d6471d996e065a0c4c1790311179e06583f117090d2e2ca85e6800b00ac38e86af000a0d2a677c0c918dd334e11280a4957f075455f4cd18112021c2be4ccb84ce008265fc5bd0742164c2be41498292008261ac127186932c63208c3e9917198c6454ca598ca2ee463cc143027e2f92639c0c90109165e11f85ca828b165c0a24c71894a129c21884de8ea710c426884a08c7718ec23f87528117079c0454c638b7214a2028c11100a131562348108988704a4151810698770d3c19c833b07ed30c6034806502e903be07880ee985f0efc113c073185d068e11381a2985f02cc0484c2380da124a101c2030af9300e1ca806e97e30e2c0374bef877e34025f4c38907de0da25f3c3f519f52f862208d048347146c0d14bdf88ba09524d6c38b026a26b25eec075017e25d45cc4bd78baa155a10fc1350925085610a856d043d1bc61cc849284df111c12a401b8036069c0d4826f0de12eb6286855297470e241f6836886730ce41c3834e973b0f242104b9b8722122a5ccc0bf077a02425c9c07501212dfe09a80c702e92df61e7810896a304dc16442a587160da214ec2a5053a185a248c39509210046007801100dd001e35c8006969f0f040484b4d80c6019c2494b4b86760d4213fc1d70aa509d613a827f0c2d01fe08c8d0a80fb01f403f857c961f11745874b1d872a04ac22e848a96370e4c6864b0f8256334253fc5c30cd5258e30d86648ceb0c0c0ee86748797135453f42f785ee0f2a1aac33d06a9252e5878963096a12dc4a54b0f895e258a586c0dd088a0922583c44d02012be606e80f4837b04ac22e8108805300a408b8037070a06f2231c46301da0422571c0e9187519b609a8ca50cd9005e00b80a895b7075c0e7851095b30fd45c24ad78222341a569c06300ce123a212c4250842164c1ea4abf81ae2e6a052c07701492ac622689f8955f2abc518832d14792abe194832b145d263e0408be48faf00fc02087128b3f167c3008b928fa714dc4c747d189fa13fc3eb87d10a6a1f4a556c11b01e92aae08880db01fd2aa609b8aa7872a124a1c1c38314c60dec5384aa38bba153254fc0c5153b01e40544a99806200b410e4a97817629be03a808e942304c4249499b97ce0b221c1c38306fe29724c9c179185d001e36680068e430e2c39043f98b020fe24a7c9930a66266a4a6c951129e14d44a64a0f81662f224f5c507141527a609487ef8c0e184427f850108ea11cc1f6836a8fc329ec3258a428fb71f54292c52514211f5627884ef14dd1f3e532844314f50d4e27e850106a51c8627f850108b20db2312c2bf065d149e53d8a7309e62852292c4ed141d0ab601782ac8a430e3c06883c9084d11b6520832d146d119650a8a43065a28e2207c1c703510ab6071807b17c90a063498c0484fb0e5c2ef80d708490516312866e828305140a080208217169c3168bda808f18a42074045806e2a6401c8a9f00762aa41568045054e2a8c3148465155a042c1c683871562011c553410b8c5200e454f803b15520ac455385211562011e325846d0faa2a742218281152d0116156803b155209f40228aa70c520ac2022c525152e00ec554810b08be2ab41568443000a000c02280470c4e03dc3ed86cf0e4212dc1a5452584fa00ec554810b08be2ab41568039153e0a0413f8629153a2a8c1588aa708da2ac4290c1cb0a4911b632585070fdd0ac619c835284fb00ec554810b08be2ab42348aaf0712139c555410b80722a7c01d8aa917462ac41588aad04fa01ac036838702162a9c0708a9708861f5432582c9154509f61588aad00762aa401c8a9f17462ac413e810b02522a8c32587d508fa1f8213ec2ad003a038454b862906a62a9c22187d50f9e192c2838aa304fa2a72158c03b155204ac15842ad80762aa415684658256117c158c38b091d0ab62368a9b024e00e454f803b155227ac4f482ad0562149c1e78106856300e454f803b155227ac4f48c9b003a006c07581ab08ca01b41b642ad88da))) (q (q (ReplayFast.packedGroup 6 0x26bc5c4401f8f0a1c9c33882cb051e0c5c00f86710d2e0c3412a8b6b1a12361200fc7850e4e007c684898a803f0c343388697051e0b2c18b8a5914ae1e0c5c788910c660974218801f069e0e9438d8dcd02720fe40ec81df0616244439a85d319290d3e30e87850e4e1c2c3c387410c6623841608d090a7233ec14c875b1afa268a00fc25d061a1e143c18b8f0e4e2e2462287850e4e1c2c3c387310c660a3c68488f5116a1f643ee82c10da2011c14c834f0a62066c00f87050a2626726c2c48312fd2e2631989950582187c5c44d09890e187c65e4cf9898e21724a9cd4717411c164a987051345238647a84b311c10fe608587850e4e0fe427688da935f1b444a948e797b60c442d988e68eb7267468488f48cbb189c32e4423861a097432d82d508463734388855d0eb5236e30e88da912f06644d7430b84ba0b5418581dd112d224617c889105c618cc12e8cf911ea1566319861b0ab11d1e26284c112fa26144b587471991224630f82e3061a18cc12e84871b0a224265ac36708f126be1b38cb491db16d4476455984ba0c342ac420b808e26ba0fec1fd041615f2476c5b311d90e9e04c83a707a537560f282509a87134c1d58d431b25374e2ca85e48d5716e43554c7f8b7231fa289c6450a251bd61b283448a2715142dc858f0dea30f45f185129afb14c43228d7c86230c446d24dd1874a371c30184a09b9b0c3412e84a1094e12ec09c8dcd0ced373e09586f08d57163c355439b83be0e6a459c53b11661b026e6cb9105a9372e322836711d62b8c23c41ad839606b26e4c4ff0a9a2a026bdc6471af5371e2ce866e9b8b16e43238c7e99f30c3c2da81df19f12e362188b8c9b8705441e94dc18c4e199a639c9070ae61d4a1fdcc7307f51aae2a285e4873716dc1cd86aa9b7f15d410d450f8b1e143a1a6c34d068936f62ca821a98ff18c423f842b0e561c9c2288c7f0ec536ee06380aa9b73051c6324cd3816e334a1d8cb6116ca192c5a143af8af60ebc1d88a99004136de32086169b2b0c546ca4db58cea1bda6d9c5910d26199a6d4c69d0d111a363468da90cd532be0ed8235195d0b6e0a3826505b536c62bd84a69b5f00c4017828a9b5b19bc2b587529b57189c60449078c82241a6d4c5bb0d39346e0928d1a9b4f0c246d24c098cba30243374d9b8a8a33226adc1e70af9341e0e98ca28caf10b4160862d0cae187c32c87090ec206646ad8cfa8ab3156468345f9885617e25ecc58717b117e66cd865b171e17e26d2c5b517b5368e0a38cf29b4307140d448918e221e144484d9f96c22d5c2218ab69b3b071c1284d9b8ec234da6ccc1471981365e1d287529b2b1904268868c9b27134c3b24d91894218243354d8f85de325a6adc53118792e0e0a38b828bf317e43ac409d9a4a134c04e8c529a4b164c20a8d5a99d710541d08c8298430bd413281e5194a158c0c68c2099af0e3c1ab476b85820bfc65e876b0d520cc2647c0db0222335a168c2d1191e32f2285c69d1ace142a4afc6f11991246669283d491bb04d40ba450b8966142c255895e8dbb196c12e863319d632f2285c69d0a16194e17c81448a171a74255895b1b1e24644ad85810a76121c30f862705f2098c285875111b9142e39187270a161b743294d8f8b0214ec243861f197a1d9c39888dd9b1223726c6c26301f60b1c1434d8b8b7e14a2529c65b05fe09743198cbd14a633aa6c4c23f1a71361e1c883569037169429b862f1035360e11f8d829b0b1c9c65e4d838b5617326c0c0330062145a65ec633197935fe02a802088a710ac22941fb8b1a320411a81db03f61de2326c64d087e14226bec199187925962a280468973192462f44b1897212c44b24d7b8b8214a25e9c2f517a517e62b085f9059d35e618088269aef09946084d7586363222482cc1d1901208e02080430a5d204641188109183230411a8904904708d44114d73828e342a6b8c17b057135be0bd81a89adb0c4c6444cd799ae03fa6b5c30103be0b4a168c2ff05a1348e218861681370bd43148c99008e06546628bd315b60e4c10a809b17811d8e30f87629037348c40d452d8c8e14b269bc61f1a6d35a609c84a49acf16741e247638c621d8a6b2c06b1ac701a42ab41fb8df607ea203c5a90a7616041a484070da71b0436985c88e8f14c467d451f84561d1c28f4d0d84ce34326b0c5bf0c7e14aa6afc56105a934360f18d0c9a4b15ac2bd821c829b34940a64d5d829a038c0b6409d813a026405443b7876e1732229c63108a50d3e64c804707260d3a6adc3a107a51db62c0876c9ab3211c18088249aaf00740a64d55908e354e1728812998b18a46624bb58b262ed2289c3390a2535463228c3c9a9f01a403182509a9b033c0504d4b82aa0872621c0e918853526443823f104932261768c889a8f019403182c89a8b128c25286150af60b7a6a1c6090951350644188370336209269fc7070ebd34f62c0853b0d821b4c2e54d3b83a60b2269cc5ab0b950cee19d834e85b70c6c16d4d378c6211fc3284d35839206a2699c06d091d34c629989d28e4b1c943a6410982560422697c1d504b134b629b89c49a570d0c21d47738ee615ec2524d29906e0c144124d278b0e07ea692c0190875196632c842d0eb1348e40f864c8c77187c31d48f3893223cc1704d218b2a17a268fc1290211347629885ca8a73) (ReplayFast.packedGroup 6 0x1dc45c38da7098223c219fc2eb05ce1b7400f862d0d02207421e8da70f0e1e1439d87270e86130419f45ad8b5a2fe41ac878508de1c9c63e4743895e24ca3a0c4b712911c2e18488208c9b1e1c3c2873b0e4e1932302c1471b6235da265c1990e050cfe17786dd0c5a19c434086190c0a261c4588d0b03ca165409f814309960cfc3278d19057e060c6a58282867f16543e687cb0dba1a0430085fd0a6214d44c285b9187a2ee429481a5067e008200fc70b003e18643a087830d4612d4640883d095e20346b988628e831b743168da7096a2072385c6dd0c5a189c38587851b4e2092385c6dd0c4e21b4243801f108e18b434085fd0e4e1e0446d85310a6a221c4418c3d104a066433d88130956342c0a3887a803f1b7431686710d02189c30c85fd0596007c38587850f061c9c35186970e7a21b441b84870606194415f831916d6116c5ef8b6c8e7b0b9c625470b8dba18b418186768d4b076c352470988460d9c643873d020a2fea254c4d30756051c254470780ce2342382cab90dd7323c56446dd8dba12d443544d189a22a5236ec62711111ace1738d6b183a258a340c6290d0221922abc38d03a2155a358c6030b651a2e302860305de051c16f857b09511a0625a86290c4e21fa32cc0c70151195e2c0853b0b9634f43a8843f0e4e236a319c991134214d44cc45fb8fa6253a2fcc5c307ed17361c5836c8b670eac26984a08b53034c12c45a38b4612cc49a45a3925a359c4a084b5126915860e3855d82fe069a2acc1b3132514e61928b488a27047406e86b089f71a5c2f244f7874210541e642d597060b52265c31b199d132620a85bd180d128e4ba8a96891b2414622447989fa3722239c661176910f6184853885ab0bcc0a382df0c0a0b543a144078c3a1baa1fcc6b318cd0d3e1ca8420867318fc6c543118c4e0be46d642d58ad619ba14dc73104b90a662c0853b11b6207c12ec5a9081217220f0c0770dc505164418537110d03f60f082e7090e051430f840704aa03f453c83f90db903f6203865b04ba18cc30f80fd028a12ac684876103c20b9c172834f04aa0b0417f875f0e0e0a640cc829b090e0c442dd865f06720b5434183f914a50ce60a281e105ce354a16ac595171e196c686843d08561d6427c856109ee29d416a84c3089e04e45338cf300860ce464c89770fe20eac6ad8754887b1f943f18d14885b0444168434f9356230c676834f0eb1101e18880fd051e101c2dd890705960c52203c1e105ce12ac0a2887a869f13e427d89bb12ca26f2188c01f03c20b9c0a2888c85a3036c345414581fa16441e240fd8c3e18cc12e865b051e0b4407e81450d3a121c68484ab03c21d9c3af876905ce1cc42448311069e134412a8a790bf60fe62158874869f196c1658093190a27346ca84fb19ba26ca188c2e505ce1a744b989bf0fd21f9c46185a90812024c25d84f50656252c2e686d10b0226ea186cb8f0417077c167414581fa007c0f082e7111903f60f082e30cba078417181451a12142c1728dab0ec2121c30f863304ba196c07e8447085609543ac8a5309f21a0c2598dd105ee229207ec1e105c6051416082ff05a234243b3850b05ca36ac12e86330ebe1c1c14c8199053603f439d84870c3e0c3434184d104aa294c259843d04161b046b38956861b05146e8830d05ee22b445d88b9080e228a186cd1308621904639847308f21a041c5836b0926358c29542d18c3e18cc12e865b05a21a742438d09095607843b082e7061a0f2c12a8a790eb210ac4d589b309a6024a186c1e105ce0b4400f888c85a30bfc319825d1a121d840f082e306210786255825d0c660bfc1608d090ebe1c1c14d8761171e121c30f830d0ed60b44167811303c21b8a188c65d171e187c32d869b0a160eac26984a1094a10a409c8d5f0eb10c3630f85f88417359c4ac401f869e187c105801f091a12ec186863317b615741888bf904ba12ac24384c507f20b0468486dd0ebe10a4383829b01fa240c47c84238c8a32d21fcc01f069e12ac105830d0c66239a1a7c34f04160c34319801f17b616cc2d18bf9091a042c12e82c107f218cc26084c5130a25f46cd864506ce260c297861d03321d1c69f829887f313044c3420b8416187c00f848d09760c343198bdb0aba157c12e8d09090e1d8436e8b8f08520b5409c84a284170d3c1d5820b003e123425d830d0c662f6c2af88910ce2302430c83f8869f007c186863317b616cc42b420b8416108c1a7861f061a18cc00f8bdb0b66168c2ae8bf9091a042c12e82c10996144c186825d0cb626fc4e6842d09921c2444b89b28a270974186801f091a2fe43198bdb0aba0d3c2118311121a242426486570c8a2402265c973099625e44bd86450cad108e105834f0c3e007c24684bb061a18cc5ed855d0abe097468484870ec21b745c7842905aa04e425483ab11d90fe66b48422869f082c319801f062223d2185c4c11315007e00f8891061619c4604430b8c4e007e00f820b85ce156200fc783171e1e14393825d003e0d3c1608c45041634dc45a87850e4e0b0469b8483061632f2105c7850e4e1e0c31988bf12fe187c32c8cfb09f214c4105434f803e1e0c5c787850e4e1c2c3c38741061a18cc12e84ab0582311414c88b503320c2c67d8531008e2e2468b875b1aa2268a185c7dd0fb21e14393861d095a)) (q (ReplayFast.packedGroup 6 0x74c27e84ff0a0627143b08a6d0a3606a4516476189fa1fd43f980d703a6181c309860d09fe18041c48c2912de27a4630475f89fa1fd43f9856f0aee184c2b482e7194a24fa3adc4fd11011d663ff853510051d564cf8535134d1d4e6248c4a8e8f31e416f474389fa13fc4e589d30a6a275a389c4ff0a06103c389474193d6280239ecd311395155e2bb85690aad05062818501028111e634d84788e2315a4300815f0cdd11e627e84ff0a9a11e43888a808e6713f427f806700ca1542391c5a514f91c4627f87108283050460947118e2214ec29989d08e2313f427f8d2d13911c36309860105111c2e65283188dbb086c0ad86d3955e282450383271409081e27e8503040e1b060e6819688f31b044a184fd138e13fc4e78569110a14d423c869b18311b0636986dd0d820be434c46c189fa271c27f86c1139d1b7627e84ff0a99128e50589e113fa02ec08c84a288f31a5423c46d38da613f44e384ff139e221429a854d14951b4e17282e71196167c4ea40e981d2263a360c8850a6a2a02358c5c106ce32da352c3970a391a262b685750bc90ffe00f8daf07fd1a060698c2a8cc30e54613465d8b1a258a314c4f109de2dda313c3931875123e02b805b091d18662c686a48bdf00741b445df822e1b8a2e4c32b064a2d4a2d7c0e11965157e0218bf0845f10c46e54229845e157c11444f585d2077418785b509e9165e2f986648acb182424e86888ab30be432e455781320f5228ec4ff09fa154a27cc01f05f2302227ac70d09ea17cc67b44f597b617bc38644d18b061992244c5911b8110f60e8819687c70a141edc1c913350c2e00f828b050e073c65142b183e6276214dc07b00410a663308d2284bb121c23e89b48463007c018802f0511083e5d9852f0aae14aa04dc59b013503f607e8836803f097410782990462007c31386030b660a6a14cc2310c4e12d443d420f846212d41ec86dd04620c2c23f8447003e1a0431486270c32180c30085fd0a3a0a642dd8255098621ec4418c7f0e2212cc21e847307c60f6c38d8139108e0e94278820f083610742448425056214a42ed85df104a2cec1958d6a89130f2404f815902aa355455a844516a9083e1078c9502b235545ad43db8c4e007c36e82310b76180430c8681061611fc28e85fd0986220c63f8733096610f4239860309ea100c38d820f07b632540ac8d5515d10f8e313879f0f36363a1edc30b09861b74118847f0c0612cc27a843d0806164c1d28dc30e350a6634086dd04620c2c23f86310c4e0a64443439b895621ea19fc0390ab10c2e12e8627061621ec43a8627003e08c42598753074a2152185c4b504610a6e25a885c84bb12ac118c74704620a6c19f830b0d02162427c884d10ae1cf43b8839b103908c63018681003e0cfc36e829b10c6134430c82e718961ddc39388610906196c00f825d10c621a418588570dba0cfc340829b05ce312c3b88b950eee1c9c30085bb08e6076430c82310ca217dc40e8301059d08c634086dd0a6a14c419f829b05ce312c3bd84890ef22f2c43185890caa007c27c86010bfa16ec23981d910ce14ac40e81990b6e0c04118822b0aca0cb41ed83e309e90c2e358886285370c2c41e425d86160cfc14d87430c4e0a6c4a585970c4e1a0436e830b067e0a6c12e85ae8b2f0a6c19f86810c4e165c62582e907d5165e30c86270d021b74185833f0536097429d85c5003e17f43bc87770e4e196c2cb88e30e16170c6d445978e62165a2d7c5a1013e14ec2c484af12d623c41d085ab07a60f5420183470da5097629d858904ba1d443a787230d461b0468c8c4b068e060c4a584af0e860b8c17488b1013e168448c429b867e1b74340853b0b1216bc2e4874105361de23a0c33f0e7a1a022e4c33f0b920ed43a085c5003e189c2fe87548b93171400f86270bfa17244a487558d3a364a2e4c6dd0d0214ec00f8619074a1ac42e487510e4e196c3a989688d631ac400f45c98dba1a0429d833f0b12007c3aa84d311c616ac2e585c9046e100c64a88aa8eab180c54a45af867e1b74340830b003e186446b85970a761d44393865b096e24c46cb892a8a3b18c41af85af0a39126616b849886170c2c4318747895e0cfa385c8ef09aa238a00fc01f0e1621ba32dc6310edd0e6e32d839a82fb05f40f6470b803e189c25a888c89ef164c27b46c58d2e17a2345c1c704ad19363188c768b5b03246ce443d909a12d431388548617180c302410b8a620d6419c401f8216007c25d8627087a0c2c3458846861710f400f862719f20c0c362843d0dba0c2c00f86810c4e220c2d6864c8d8b007c25d86030c4e10f432b84c510e9195e66488eb1b9e108a326c62d0c9a14d45fc87850e4e1e02326c4c510e116b600f84bb0dba1a0429a85ac8217007c260810a8b5b18b430c86030bfa16b2085c62710f6186434086dd0616042c43b85350b1218b4410864d1b4d042e30c86810dba0c2c08588790cae203c2ca87930f2a162431685b910421c2c2da8bd505ce20fc25b8c2110a1195e36e862d0c3232043b88b871b4e208228ec5350a39042e2c4862d0b4e14ec0858c4b0cae0c74362410b8b4e18b43bc87770ee21cc43938b870b96193c190810a887b12d4185c30b003e131c26288571716218219fc62710d90c2e00f8627061610f4340833f189510f636e801f0c5a) (q (ReplayFast.packedGroup 6 0x27ba10bc37f070a297a0abc21d04f2085c0ab8696848713fc2818aca842f085c1648464842f0f4410b421d842e11e410e805d0ade15a412185130885149e609894a8a271a5c2b486010cdd110e2f28d3b025e11941e8c4fd09fe1d544cb4243826e017412142c9826e11e410e805d0ade15a469d85e4842f017410b81370487308c16442178a4e087402e85790ad213fc0e781d30392287c51b8a2b0486292c10b81f1113e231c0cd8898848708740e48a2b0072074c51b81cf143e06c45318a7706fa00ac1e8827913e2110c45b824303e6144c4f1815913fd0f4610e8a7714c615e42b481d3039e086410e83d102c227c21e8c21d039228ac02e84ff08860f4447b4527843a29dc02e8ca309de284a27dc7b30ffe066c3d544798a0613f423c81cf032e167c10e84fb0d2a2a0227dc50309fa11e40e781970b3e09dc01884ff09f61a642938a4d05ce1d7c29987ff07f2168a293c4fd09fe1cf227dc4fd09fe273c4e38535110911e634d847909fe017428181d30356087427e8a8114ca28845168507138a24840cd890a88f3087427e8a8114ca288451c8507138e08fc48543f98af2184c3a343d1933e066c48f421d89fe01740eb84fd19ca154a10dc1d70d4908062b486010ccd061627e85030d81017602e81578ad2180417c866e80c327841df8a5c80bb1a5c02e81851501017602e806108f213f427f850303ae154c352839902ae082455186130c022e9c293415783ae1a942b785690d890176030857909fa15a427f8503058a080413d819704ee086c02e8b8502ad017610e850309fa018402e82c50402065c13b8183057e061427f8a4b05ce1d7c2d183f91289055e27e84ff02ae154a10ec06100ba080413d818509fe251c48a830107a22e1410e43d1851e27c452a82a3191e27e210ec50309fa01841628201032e11e413b85690af2086c163880508be09ec27f81578d4a2a8c1cc81568403018402e82c5030a15dc27e856909fe0874100827909f6154c352839307a214fc467894712ce0b944ef8a47077a292229fc5770ad20f4427e84ff0a7e28644ef8a4714920ef445481f314622a8c526453f85ce0bac45044fb93c6287c52581f7119e0b9c450420180c2061427d869709fe180429f8201150114fe27e84ff072209fc54044fb80c20b140c284fd09fe13ec34b8a810726154a27dc69700c20b140c281570d4a2a020abc5770ad20f4453989e514ca11940ab421d8af215a417a821c88cb1f3c4f9405d80c2061423c805d00ce15e427e856909fe09fc4f184fb08ca093c65044658af211946bb44fb80ca13f428181ef032e287c0fb82ef1495017603082bf030a11e427e84ff00ba07bc615853f046a13ec485453f8ade13f42b484ff146e075c2a983970d8913ee2c58915121e244c17584fa80bb205402e816f00c215e42b482ed043a09ec0b643f987f2346227dc96318da319a0abc3bd12a901760ab81ef00c215e430982ef05be04fc0a1805d09f630ac4ec8a0903ea281227dc13f028601745d0806080bb140c280805d1afd055e0ab82f11029055e0ab80610266184c2bc82df0ad211943bf821a82af184c2bc82df00c206142b48a1302ae0874232c7a90f4e31e20abc4fd09fe00c463c805b04fd018603081570d2e1192158c6d30af215a4017816102820864158853f119d0ac623285770ad215041588a3713b6176c1e98a35077e259c258895485630cb41588a0082af01840c2847902ae13ec50985dd142913ee385832914821774521415782ae0bc427d45ad8732147227dc4790f26055e27d87d70c0e184c30082ef04620a240ab80f902c2316c2d6877a80c313fc281864b081e0182385ca4b0bba2932030c64b01a61f5c303856f0aee15e43098569056a0184385831904a22a64652470b81a6054c5d6831880c315e4030831918f235da377c1cb0351192e34b84790c0e15bc30985690bd2035432582b90dbb049c0ba464b8ade13f42b484ff0bd217941cb81cb0aa515065178a1703e6277227dc0310fae181c2b785770c2613f42b4850309f607340cb8bf30e160ad227dc6130c0213ec14381850af213f42b485030a821b7421e4541948228dc1938a4a89f711e42b784fd0ad2140c10382f5087a13ea29fc4af118907ee17581fa88bf13f42818031039a30b40cb42c389fe140422f836c84bb13fc281840e830b1d6c12e87d70e8611e414786070c2613fc2c486210ec208cc3b787f90ffa274429f85410f961f4c17189630ef21df437d86a90e1a09340e38759121e0ad40fd81db05fa07e43a983330a0e061432582c301761ab437781a1144e332c514470d89fe1dbc4e884790a6209743b587610e861f5c38987cb0ade15a434b85e30e1a1f8406b812518051f4e309860105091f2e27f876b0ade15dc30984fd0ad2140c10381cd032e1f2c1738ca50b451f2e34b8a4c8f27181c309824d17e61dee18c82b48edf14d444547618ec211e23b5c7fb0a6a20023b0c5310ad215bc27d4759919a14d4463425d8a6215a423c856f09f61d0c34b876109fe1d6423c85310ad215bc2f180d703a615e43b58a4d05ce09741518cc30b4614d44a2476b840e28842838a650ed30e3c1a9425d93f611e429885690ade178c30386110c26180417182c71b5e01bc1ca838914f611d4536844d04ba26023b0c4790a6215a42b786970bc6) (ReplayFast.packedGroup 6 0x124c52f405d94ba017400886af0d8e05c419581ef0192291c4f085770ad20f340ac86bf13fa02944f34095877e02520abc0ad1466003c37480a9144e068435c85770ad2055c4f081510e220f342934157811a03240308094819313f428181ef03e633d450d40ad801e1ba40548a2703421ae405689e70192278403981c91416023c0f7818502ae286a0e4c0ad13ce03244f08073001e1ba40548a27034200e40088a5d0d72009c08c82191436089c0d986af0d8e101405340c98a0613f41048a1b0152289c00786e90d9a33640f780c900f627f406e80f502321a0450540c98aee15a41e68d4c815b003c37480a9144e0684366803d034602b45058119019200b403c8be501b203d2064c0a9144e003c37481a1034602b450586b913c203240f78061198d03260648c2a834700f40e9800f0d7213f42818031032e08240f789e1000e29bc08889fd01d227da056c00f0dd202a45138a1b015a27840abc1a302ae291a0d1c9e1001e1ba40548a2703421ae40a989fd00c22e4a056c0ad06fd068652e84fd0a06030c05c80bf1466279c4f0820906fe286c056c1ef19b102a60e48bf280230dcc054400f8dae003c1538242801f1b5c0138a270072003c00889f702220f4405686a10342085c52e41a1802227dc06d81a10dae0e541c481a314bd085e06180c11466341c50541a1802227dc36b80db0c0e184c30684ff0c02068452f87ef18c2068e5838a5a834300444fb86d7026e34441c340ad93ee13fc28083730152086c531837914b60db42238386815313f427f80ac802302a40088a32815302a405880bd016e06764f08a9d13cd02a651381b5015229440078a270072009c27e84ff033a1a841b98508833b15e408e8a5f15c635dc18a40ad84fe0e0a054c00f002228cc19289531415017627e84ff0b8a171c2a68a62802329940e9800f144e00e401384ff0e960b245318b510372297c08e86a10162004452e85e104ad004630984fd0a06180406080bf141627841048ba6801f289c37986070ade13f4281828f09f60a8c007866b14ca004453181b900ba06740bc8a1b039e065c2cf869680bb2944303856f0cd60c2402e401194c22944303856f14ca289c2bb861109fa13fc348827f154629741c683991466296c1fb846f14be088c22483dd11c9003e1518a51051e1bcc27e84ff001e046408e8a0b14be26b40de8a5b002a0044531839904fd00460d1865913cd003e1518a51051e1bcc01384fd0a06117c1e8800f14c6085c258801102f2286c01881cf032e09dc6448a470152279c05b80b30a2502a601f84ff0a0203a44fe82cd0b46146c52d83f508d20dc2008c3d70342279c28d80ad07ea296a007c45f05462944094803f051e00e437981d70a66286c0bc83d7033a279c11180a91466003c03c801113c20dcc23c86a08a67075c27e8503006201bc352837314ba1a8405f80c30a2727841048a3287a306d40dc8a3307a2298a22fc129007e13f427f80670a2606cc0da81b9143628cc531845f18d1144e0588067007213f427f86a10a13085c13f8a6289f70a3c36b84fa889f111c27f85010896113c52f85cd14b50a9e153828f09f72aac4fb44b1807206e43504479817e02cc52e89e7007a2afa164c4fd09fe0dcc10b82c914c5085e1b9821706f211961618a5a87f3184c3008207050d0f4627e84ff154629921bfc5770ad20f3435f42c983aa17742a842b1823203d210cc18503de023a0abc1f719b1017602e8157060a209a02ec05d1071055e10c815700ba0b243d887b30ad21804171866907a224a210cc157149a055c02e8a5705de0c5a0abc05d09fe0b2449184fd12420dfc29883f905c613ec494858918961de4398815704661774232892482af15e42b4805d09fa0b2449084fb12520dfc29883f905c6312c3bc873b1a32060c0ab82190aee184404f8159094e12c448f415780ba13f4164892109f624a41bf853107f20b8c62587790e7634640c1862109fe248c3d981570c26180444f84790e462494144815d056113ee17c83f888f3177423c43f980ba0b243d887b30ad21804337892907f213ea1bfc05d09fe0b2449184fd12420dfc29a892689f7245c173831714890dfe02e82c909f624a42cf82f902ae2904309860114960c9c1bf828489f7017416484fd1242162431084fb05c6312c3bc873b0a12144c02e84fd1242055c30986010ead144e1a3805d0aee15a40b089e307aa0f0448d44fb80ba0b243d887b314960f4617383f9122d06ae27f8503038e06aa164c3d105de0b2427d891509fa242c31083d111b2123417a889889f70be41e844798e6634ba221c4ff0a06072c0d543d18886055c02e8613147a13fc3008285050e2e7c1e844658b4a172a221c2c90f56184c164857908860b7c23282e711b1119630085690cde0b2448a44438c0215a4221866f1229110e0ab861304620b9c63c88d887a316bc1e842c980ba13fc28181af08860c5c512819b0592119452282e705ca274c2cf88c688cb13fc281805d035e110c18b8a250336119417c89d288cb13fc02e8503035e110c18b8a2509fa066c4e283e70591110e3098579182213fc281805d035e110c18d8a248887017427f84fb03361fec63c43d193ea0a54511437f830a28da164c5a30336236213cc2791419055e0ab805d0c6a0d4a13cca030a36284a10ec43f088a))))) (q (q (q (ReplayFast.packedGroup 6 0x7de2768afc8293008c0f4814883eb132462881d5082a164c2de83a11a4a0f34067834700062fd412841f1803e0a220e4c1c9090e11f443941c990c2120c43541b5907612dc42341ab8252118c6878107021a11ac1e741a18a922f320cec4c7097e21f20c3c6c90e3e029c004836082f30fbc055417182622e6a079c13117a101761ca805c806b18c424188da806700cc57a832115cd00ce19685388063121c23e893a805f045c080402d80560ef41bd805280471e2c011817902e206743d04023833a05c43d2802d02e21e24011402d806a00c4019857f03fe03ca011c0350c360c0417381df02e200bc01680230062258c35987770ee21df40d08727172a1aa411e8239059e096c2fb825f04c208c415f83310c9e19441c2812117921ab435086cf0dc21ae407a8187152e2a0a0b8c17902e20c043c6417182e208d401a82eb02f206ac3db8753057e08c413187ad05821eea0d5c17103b608d401a82eb0b1a06844b18c4b0fd906863b8877d172a1aa4167832f04b60afc118417182e20c040d54171806200cc00f85150a6207fc2c7817103b608d401a82eb0b1a05e432a87b90f6a16ac0d08a7d0e9e17c437c83b90c3106ae018803303fe163c11a803505d616340d581b5091a19943d7877d04c61aa43128230836b00c401981ff0b1e188c01a41ab806200cc00f85150a6208d401a82eb0b56068453e874f0be60c3201ac0350f35068e5938a8b03ee2c220d0c0310066360428a857f1a3900d617c8034830b18dc0c2419d85ea00d20c2c4c50ce505e600f8c4682e300c401985990a2d017e2c78516806b00d402f415786be2dca081c62f0a6e1e02079c5890b1a1e8a074c649003e098c14c4035803e098c6d74025804a00d4507403989fa13fc01c408f86f22f22001c0031996023a06cc1d71815023e00187690faa023a064ca77156229aa056c5e10d39023e04780030ed2332c29240a983ae2f02047c0030e0e0d4a008c68309b9000e0018010801f181c308803f008611d2001c00f09fe1c8452d80030082289c0478a630a361e5a047c00300c3016402d851c8007000c4f6806101f2023a005c5770ad21804005408f805e15a45f28557078a252a040ccf1133a12ac4de4011800627b452f80111826053c2778a0a8023000c4f685770ad21804008800b1415018600189ed005e0502005c15b02ba0f54005405d8bc214f2028c1310921013e07081bc8073176c2a6400f94c2000c4f685690c0200e4337815d001d00e62bb856900720f5430880808073298400189ed02b6003e2728a0a801719bc4a5400782622a9a001c003000e28fc07981bf037628cc1fc8a1a8007003c52e8007147e046c00189f701b603d4367800b0dda030c0d08a33144e1c4c0d5400b81b600dc52e8007147e046c01384ff0a021b2c36786d517920dcc1c1837714b60db42238103051e0a542218a268007003c52e8007147e046c013803f009e00e436780510006279c01a86a10d72340407a89fd01b2002c2818501005a0a6a005c9e100c2089a001c0390d9e00fc0038a3f0236000c50d803101d22be44fe400380721b3c02e8a33001e2974028804f007e001c51f811b004e340407a89fd0006002c07486a1005a1ba44f081f3030d01760038a3f1a0233bc4fe4051816202e405f819c8073003c52e86ed0072030c0d08a3304ba289a01cc00f14ba013c0038a3f0236009c5e48039144e01440368bf280a3009c0078a5d009e001c51f811b179200d44f3803b14b613fc280836b05860fd452f84e714c1013e1b9838106ee119452f400f800e28fc08d80f30c26180400789fd01ba0a2414380f507f21b2c51986c3009e279c27e82f519a62ecc513404f800e03cc309860105120fe45198287147e13f428180cb065a282c0ba82f500d2065a007c0070c2603cc3008287015a001c51f811b001e02ec05a89e113ce00b401e85e701d229844fb844f05a1003e0038a3f0236009c27f850306520cb45328a47146617841038159081e286c4f08a2702f2094c0f7804f067d001e0038a0b001e00462778a5e801f004400789f702522a9a007c011001e1b3402884411552297a003c00714660174008800f0d7215dc30885690c02054c0a88a4713c20f5433781f5017a023c03989e70bce0206250894a800f017400786cd000e2784016807b02a2282c08c80f501b2036c5f2803f13ed001e008800f0d72032400389e700e602a404740078192017400786cd007a068c04081571416046400380f503de03646208be482af184c3008ba8819302ec50581330efd02b60a98a0a815307bc054405d815a282c00786b913fa01744f080c91466037436680f5009229bc0f78680819302f40648a6e815b27f402e89e10022003c35c8a9703de032451980a983a6035c12c85e114c901764fe80dd001e1b3402e82b11415017602e8a330152037400786cd01e902a6099801101a200b400786e9023a044452f89f7072a2edc61a8a27039e286c0af8a4703e2336202ec011005a037400786cd03a603d408e811114be27dc1ca8c348023003c37480270152289c01c81a1015a28cc0da81571416046402e822513ce2a7c0b881570152289c0568a33036a00e4008802713c203242514171815a28cc0548a27004e00e400786e9034206d40ab8a0b0232297402e822513ce31bc033806309e6) (ReplayFast.packedGroup 6 0x14fc0da82e71ab114fe5b584ef15e914de277831f16d514363148b0309da2bfa192c32519d6137a192c697081d07de19281f71601135e42a84b310d9103e29b840e88cb138427284e315f50c9627784f116e907d60688084806b14cc01a81f5064a14dc20784b5095e0bac4a5850d02d2027c4584325929607d41758699096a12bc01a88b117fe17441bf41f583ea00d44a583250d32103c2868169013e23241298ae109de2cea0fac697064a00d420784d703ea252a207cb0509de2dea192c40f064a26da01ac465006a24f425589388a7b13842728ae8806b00d4299453995d613bc5af4325897a0c9201ac4650a721a5c29b80348a7326ac255897e8a6f13842728b02806b1a5c01a89c10906136c5bd40358d2e12ac4d484ab05ca0c0c31b86770f0a1c9c01a89a512960fac2418ceb09ae2dea01ac2e5134a252c1f589a3006a0de44ca45338d2e14a2232c4af096a24cc25a84af131a12d4257897d05ce1314232452996c2149e2778aec88cb0c0c60086790f0604e45c786a302d211944a5809f07d514962ca8bfc8a4715ac2b985e887f716f420a83fb18a10aee15d85e88a3b14744c484ad12a1147625584b312c1146e0018347013e134228ac5bb1a410936126824f00dd0c261818309103110c64ae8349137110165ca820b8602082a1f7c3ef114d0ea6429840510b50dd61ba8aff09ca2de21bac4e309e22c121b1c33706ea0d8a0a2c1451111061e1c381870db5099e1008266833b0674218885e84cf05044a54001817e0002076c61501d9025605f8094846f305c133420d8b0e08da0d9c585041906260d98188869b0e8c1a64275875209d21bfc5a106fd0e6e1cd8863095e21b2289c305060220a2251c51311ea12bc47840338066128a1fcc07707f1144e25584b51211143e54d8cff150d0c9620789c2842308445908b47064a2b92122c23f048a224a286c14709b5099e5f181af04ce0922284c0cb18dd13ee06688dc818702e40618aa0893b02f405f8b36829b12740a644f5874a329a258c297052a2d22148cac915820a445624233846612c2279cab3088a2cc21cdc4b507350286122880c80f701ec05043cd8ad215dc1e644d18ad215dc1ea43b7847a0edc14144cf84d208f2263c1371a662d42191c56b19510c862b38dbe84230844190832d15e50846596832315bd080e1088202818b23fc062832d064a2d121b6c36d0bf1130600c8d5682e7170c1fe817307520db225cc0c70db912c65708b2706522c8a206c40d0812212a062cb1f06462ca201ec03d018a01ba251cb2315c20c8c597449989e22cda248c245047e2252193c23f111d08ce1198c5906560c9c5734487848a08fc40341f18a0615a4309871d03e1023e01d808e80a700ac0294479826a2e6a1bdc37b17b90ef603a8337077911d6341869688df2b9456f832715d511ae1c48528870309ac1c043df87be0efc1dd8a9087bf2dc41e08a9283e72a841ef8b3280030dec00041a383462a240f9446585d207742c68597059d118e00f84ff0c8e1c5222fc4ad044d0e4e2c684f4854703441c78b9c851b05ec1468041072614345d981fd05462d2a1ffcbe303960ffa227c041039601ba218c4c7098221621dbc267032d0b4e218829883bf077c18782d2841b169c0ee824506060b9433a820d0bea1d341db444980d6327a203cbb3080e2e7a221c2bf03e1103e26284c11355101e2a2850e87ff0eb41248267034d0f9606d8aac845f031c56c402388621c3c2678023045d0ef65cc83bd07c90fe606f813c8767051c1d943ef848a08d446f43ad84c609221c1c1cd049108360ee85a7048a36d469341c598a62a7c69241a58be61342082c1c51add021603e80a08107191c2e088230d620d9c66481a50396008c30782d1075a321c20083970196020c042820d0b322f5a011ccc90d62072c0d283670c8e1704411838308de108c082812b054e008c20043dd85da342c0f28265198a166c0ca8d4a87af148c5cf4237846e34e21e8c295191d001666c86ed0d9e0012011c0230cc1050601181408773008c2af43b3804623ca1d7c02309310e0e011870885ab008c16a4381804612e21bfc0231841052e011814a86f3008c3684269804609a21bbc02312dd0dc60118c9686c3008c55f435380462a3219fc0230aa90c3601188e885b7008c65d42d180463172164c02318bd0b0e0118c568583008c5f542b5804630e2158c0230e710a9e0118bfa8547008c5f6429b80462eba010c023004101be011806e83e72a3c0f98b0a811302241d942998cbe36da145c2ef04910a2608a80fe850f09941ff42238b02088a0a4c087029108be267822e850b007c5d44005822200120bcc0cb02f109de175865c814b02d4052427588661bd2130c01f1b19097e00f8c9c84bb007c6454259803e1cda124c01f0509090e00f828a847b007c14342398bfe180430185fd04e908c600f8406844b0bbc16d42238b4a303a10dc01f174d03d630e88b2805b15ac1d7400980460e640ea8c38800b036c07a4001877a001435d80910002002401642199aaa0b9c175880881db0af415a80ed1a3d08260118147151a23ca009c0130f1e12cc3c840138412004c10bc2170f3d07fe22280db02220922009c1ff0026016c1d2859d19bd08261048217896a1e42104c6530f3d081e3ca84af0f3d07fe3ca84ab0f21)) (q (ReplayFast.packedGroup 6 0x1aac2a586ef1622062437386c30006302c01e803f15422b0c0028ab302b605545708acd016a339a001ca3b01a20f241c780850006080c094812d02660a0a094ca3b04062c2400181ef025e2acc0028ac3025208ca097ca3b000604bc1194085810a163c1a8429b83ae0a6a1f7c4dd081d0f562dd825684e709cc09f8c64879f17045fb80610e8a15720cdc5b10336147a1e6c4b510190f1e43f84b510c90f0e2e18d430aca16ca1dec0db088a03da0fcc58d077a1bf40fc43498aaa09da105c67109f1043e08780eb069106965c786a3034a082a1dec58d0cc90ca66a38328864b079c19243b9878e0f0c030437b87361c6c26b4373822e036c5f0434f8b7a0ff21a4c5af11f608f2193c59501010b4e6a786c11a76092215ec5530bc50aee24888c0840b0c9c1f740fd908e222407e886c8007000c10242ad80060fea0fac00303e90a7600185248533000c2a0428d8006101a13cc0030575099e0018b7c8407000c101425d80060b4a12cc0030519021600180848357000c0d541fd800607f210ec0031a1d086e001829881d3000c074421980062fd2109c0031719081e0018cd08403000c23941f1800632fa0eac00304b901f6001807c81df000c07741a180060a720cbc0030ba5058600183ce8283000c46a411d80060962072c00301c903b600184608193000c22a408180062ee2030c0030af9017e001861680bb007c0c7805e80b72f1c0d0405980ca075202bc47b0a25010e25387728083158415e400b8b56002a01cc60901d9003e013837a80170c045e740038016016c02b8493001600e400183470aee15a430080410cde1c440ae815307aa0874609800f095a1f32020c00b0072000c1a3850f040e13440a88c12801700e400183470aee15a4300800b026a0104021866f0e2205740a983d5169a32ac249816107722a9c1b989f114e2278c53589ff088a0ef2021c039001604d4553814100060d1c1e6894a801715a41e280430016010410e81410072000c1a3857709fa15a427f8501129602041da84d109ee0544109805908620d2202cc00314ee27c44ff8a6b023a2c32021c00b043a00e400183470aee15a4243805900861c441ea814c80871a740214059808229dc2768a708087002c020821d0a71002e0a0803900060d1c00540418ad20f140a0803900060d1c30984fd0a06252c23284d1087a086a01cc003068e13f427f850300720164020804300c2017413c8a130fd61d040cb859f0fee12dc28d87c280bb00e4030805700b2016c00183470ad2140c02e84ef0192146c38e849300c2010c020800309fa13fc50e8a690a0e1faa064c03900ba032425987d080bb00e4030805700b6124c213403980060d1c01c805d079a0e5428d8a111956124c2d6813703e1017602e816189fa13fc10c405d807209545a68cab0b5a284c2788a71072a0d3c2498b8b026e252c100805d08d900e600183470ad2180401c826709a211fc25a84ab043a0ab4609851d02c219ba28ec4fd09fe27040408535137511fe2b483c509fe13f401c834902820204218c535186626521a4c9a5095e05044c4426789fe13f401c821984ce12cc25682190282260c29a898484cf000c27e84ff0af212ac10c8141086108660a0851c807300e42138a128073000c1a38267079a00e410c42678fb600e413340c989fa13fc3e287c30a6a1f02007c043007e018400783490192010427f87c50f8615e423f8a68886310c429a895a8af313f427f894c8a73121c540437781ae0e541bb448789fa13fc2fd84fd09fe18ca10ec21d0005109e2778a768693000c27e87bf0f920d243ef405580b601542134407840614e2159c59111a509a600f8041080e09a4124429388b60eb415986471b410a462438810835f0a4414981ae857b15b40bf81a0856f0af415b456f81aa2ec2258cb1909622b222afcb6109da2d722abc5e90bd616e42a9436b89b232c426e42978c920ae2109cbbb06d506e60dc808e835f0a5c58941a18342069a0d6c5e90bd616e40d641a1834206ba102c205042615f2041c4ff0105042e085865a8aab186c4d8453f846a22ea237c3050b6232ba0edc23503b607e20eac68b03aa3582187c7511b11077e18781de857b34d415e434b96c22b1c2258b62865b16e4323854706960e246314329865211ba0efcda51722077a194c32916820cb4592451389c214fa17fc51310320bfc40b44a786a6129a0a6c4490b9d03c6078814c881b24dc2418930875310341d444c184be1304267455184f60852287c50f0fba143c25987c68a9b098c11e450f896a12dc3de44d78a1e135a0bcc17900322fa2194c32b06522c82190c32106950c7e2e48b27063e2cba2a4cb6306562cf229dc3f90bda339a118c53b046114fe59c84ef15bd06d629f81b48a6f14dc27684ef15dd150600f87148a7f13842728af080f7034403d453d871e0e241a245398afa01f40be453796ce13c4578450f896a12dc42644658a36252a10cca7b09de28520dacaf309de2da204fc83d10820d2441d40359b5600d41b881b50d3214a410c81b50d32103c26f84650a520b9c207850d07e20f6425a84b71256027c18c85370a1d119634c83191ab214fa0dac03506e206d20fbc46503ed14ce29e85388837107420d806e836b1a5c0da82190a5106d601a837103690c960f18020836b14cc19283190d2e) (q (ReplayFast.packedGroup 6 0xad202ec0130561016e0098bc08043004c0104051802601ba020c0130b26197c00f804100a21a0c33e81d506a6016c66084d901de105421d833d1819016e00982ef050d01462dd80510cd6016c02086930735016e00983af04010146020867f19860104320825500a219fc2c9857b07a607dc0a88cc080a3004c020867f0c1210740288cc30af607ac2508cc102a6053c5d084c080a3010434980ad0cfe190412a82ef0a6606d418e805680830bbc00982650082016c65885bb0c82007c16d865f06fe353c3ae80ed199a025469d852f07fe0ce2020c0130b763334132801f0b26197c2f285e9072e1074020875d0c820b2410d82db01da018413c83b90866081c160832300ba014413482490a5e2ef2028c01303ae328c054816c8083004c2dd8c510b2617942f4839700821a9c61f8c1f05ba1d2430488af00fe09fc1a6814906d501062dd85930bca17a41328ccd003e197c020805f0d0e014403f81d71946103a03fc01304ca08f412481d101f6106a028c4c700a208f2020c0130b7633343048c05061a010202dc01304ca16ec66685930122092c68582df00b6353c169857b1a7601fc12481cd04a2106c2ec8b850bc50246009809104ca007c2c985bb0cbe0b5c0a580610746025431f8bab01de10ea04ac0130cbe16ec2c982d700c20e8c1038265199a0dfc00985931a9e34ec11e824901c6073401082510836063c03382bc812316ec66686a71b3201062c9865f09b213d415682ef0cbe07c40f4804109920e342dd821918a2164c048863f0a9d0246132801f0cbe318403f82d2811b20b404684b3105502360468d67106d023625a882c810b16ec03040138026085a02ac5491609004e00985591ace0f142eb805481072c5414a8b428047008c211812b12bd008e66486f1086a180c6648bf70c8a170441180830046018c09b8135010a0fdc65c86270ad60a9c0bd85171aca02342ee80910502252a048c3f70ad61a5c33782f3062e084427180c4811b06b44a58d9d05f619a2042c6031992008c0428abd0bb61754333894a810b183c3018cc91aca11241d08599079d01fe2a28d6080e714fc47e40318062103202bc0571672139456e405980b2095a038c63d047e31340cd873f0ab60c3a022cd030e4a088a006c253000100160b3816b019a05d2001cc9b19b619040b0400180062b8408f8ac300022cec08b8119000a2acc0068b3d00e61134599844100e22b340a8822f1516011455080d1166d01c60018ae1023e2b0c0008b3b022e04640028ab3088203dc36586df0d8601cc2268b33088e003459e807f09b2125409e83f900e236ec550407f87ea030a039c0051566000c57080011676047c1b98ac2801b001455980011676000c570811f1586112c1b9400580062b840968005001901160018ae101aa047c5618447089a2ccc1c483ed007a0fcc2124005800213b459d400180062b8409a85cf0002000c5708005166e138c59e83bf008a11640398aa103e633fa039c00316fe2b82022c00315c200045698ba080032c8c039800315c204d408f8ac300022acc1f28c8f07a21b3c1478b110d7a011459b807f09f62a2a03fc08d012a2f8c0d140458006173c570400180062b8408c8b230002047c5618115026a056c0a78a8b159a01d40228497095a2cf4245844702021b5c35c845f01222a845c0849c808b000c570815b1516053c56680750232047c5618115026a1b8c09e84470dca05c435e8b3117320032000c00315c2047c5618115072a0e441cc838b02322cdc5988b3f16660eec0e181ff1566056c0a78a8b159a0114000407380062b8408f8ac3164604540018ae1026a05740af85cf16fe2acc545811902a62cdc55080d1159a01162558084801b173c59b4005951603345d04003893213bc59d839509ca2cf45c08aa1001a2acc0018a8b00e600145668b0f158602ec02280910d761b641378386808b000c54584ef16760ed41e084d7166231d46c3400d89de284459d4003824200145668155156613bc59d815902de12641ca800309e6029c6358232800b038403f813909de2cec0b78a3b000a2a2c0b280dd1586037c0528075169e1adc36f84ab027900162ac8a9f154201dc02280e100fe04e42778b3b000a0e6c26b837b092a104404c8439086e04242478021158605dc06f81e10a760fe41ec86e5054a2ccc1ae84b50f32003203fc07f01c302ec05a8a8b153e2a8203fc4ef167601fc09884ef025e2cea06ec1311a3616bc0708bc308ae0a62052c0f3166101fe55980dd00fe1b2c36186d50dbe0292053c4ef1676111c22e8ad7158502962778b3b0932139459e8b81154201dc05380a5027604f41ec830105961254597831509b20a3c22e8113158504be55384988227044c67440c395420f641f68ce701862cda094c177035104862728b3c80070a8c29085bd0005046608f8ac301be036c08c8acc823f049c25c86dd00ce173c59b811f019a2a2c5f78aa0823f2a841ec83e103e62cf462a84690bdd023e1cb844e80db070c047405380da06c41b4833500a504660a78ab281a333546174085893a01d41df8cfd012100fe24b80750bbd00f61f68c7a800b28ec090811f0226046459d8b2315862acc2d78d1b05560a7c11c845700bd000e1e4838f06760f241c78357147603441e4838f010a0a740f1820316120f646e981ef0a0a) (ReplayFast.packedGroup 6 0x24406681e50af601d4031806900d632b40328133133630ac3448b85003a04fc0108275068a119c0ce805480d7018400f80cd0635018603a806300d6099400f8663177e0b7c03b80610636013c324816904be05040828155032e36f43558bb280c30994035806300ee0184038407784ca0b7c5df8c43024a097a039c5d700e501d62eb801f00e719bc34b407186362efa032c0fb04bd001e1328007155208f2030c04f052d01760e9838280a7035c45e404f858a0b1c028404d808e036464c40118d0631c4008404b9af22122024cc6f015e1424033836c807f197c042403d82a2043a01dc23b04822f2201bc52f1a0a14aa017c06700ca035406985568057105466b4029803e06842a64027848a01ca012c30500e10076074822480370bd404b40038cbe000a00bccc917ee072c1b3802308e20abc2e08401034e19143ba8063002d00560d784b0801f041c086843501d6086a004c01b001200745764009802a2d840048ac7004a0d2c2268b59001e2a945f38026801f00545b08009158e00942268b590696111c00d804d0096003c55b8111017202dc5ae8b27007a0e241f6856f06de2d5c02e827d0b8a14641de8b650762150a013c01b151e02fc5c08b5c803700542af801516c2149c00d802700522d641c4801516c20024563800f156e036c08880d508420ed40128447090231ec1b48b57066a091a014c01516c20024563844d004b0094013c01516c2003c2208ab68037006c552801516c20024563800f156e0f64013802916b211340c34029802a2d841f680b0804f00545b0800f156e00240158ac6803700545b0802916c6139c5ae80cb09d22bb4004834b158e003c55b80db0222009c01b802f0dae1b6c366803b1792006c6cf80f680370e3c00d403b802a2d840048ac7001e2adc06d8111090a03da015c481090a2b5a014c0151702157a00dc1b1003604cc028402580122b1c0078ad7156d00560078ab700122b1c12a84470859003e007807900122b1c06f8025005200545ab4029809e2d7401f8009158e05c45b0802f160e0d2c01e8b58802b003c0ad8a8f00ea00940048ac701be013c5ae803f00561adc36f813d092e2d8c014804f16ba003c0ad8a8f0782035401f812d00122b1c01b8117160e0df421f8b5907120fb4028801500a500ae1e0804f16ba00fc0048ac7169e089c02480bd154a03fc593802b16c22c1c0bc8b588057013c5ae800f00122b1c1ca811300c2020a012c04f16ba00fc0078025005333845b040258dae1ad40128aa500122b1c06f804f16ba003c0ad8a8f00ea04f424b8b8116c500960078025016600ea012c07700122b1c08b86db0dae037c007804f16ba03540968037004a2c9c0538b6500522c2c0e68051071e0e245ab8b5900560cdc0bd81b90d3e14640948b14804b002456381170d92003c0278b5d01aa04b46698b15011e2d941c281c1004a00ea027c04f00122b1c0558acf01be100c01f800f02b605c45478b5704e20f7c03a8b990d6e1b7c09e84ab1099013e201855e807f003c0a7804f16c200fc058c4e116c500fe0048ac7159e037c027803f16ae111c007815b151e01d45b08009158e00bc36b86b9002a2d3a027c04f00ce003c0968174809f087c007403f81e6003c01d8009009e2d8c5b08447001e2b1c0a7803f159d013e0278a8f16c2111c007855f00f20024563811701be00bc36b86b917022a9422f81e08157053c0074079829e2b3a027c15b001f14a40988aed09e2013a004c00916c6003c57680790256003c576800916c613ac027caa716b9007605d801d151d003e0048b63001e13845b0403b82b62a3a007c00916c6138c3478b5c801302ac0588b4301822b3c05a845d009e06f455b811b135a2d6401d8b1d16ba002400784fb151d00265a181b7037e070c0dd801b162a2c9c5b28b0b00122d5a007c00f08f22d5a05ac0b5015503060558b0f016b049c2af40b1949e007c0d540ab95da02ac2778b608157013c587816680372d0c0dd801b161501e62748b60803b02d4552807901822d7405880ab09ca0fc45b1401b9686293c0db81bf03862c54593818916c9005605f80b316ba2e045524009803e0d1c52780d300122d8400d8ab71b3e00545a1813305362d6400e8161158e113456b401d85520f5a00dc01f039a293c073801a802b0afc00a801d0201062658d801d04b105ee583819f089a0d8a016c1fd005a34aa030c1c700c105de2c0823082db1a4c28540978032005404b80a482d30a841d64165889207da0afcd5d02d10566096877e81df03940778162829312ac0a44153859a027a0a0c26b02820ae40bd806e82a3098c00f8d1b04ce0aac11e414b86320a4a0a4c4ad109904ee3248298824f049c2e7413785de02b209ac4af10c504be17481dd03f104862c182e7060208fc09087190e9e0ccc2788d8282430b9c0d2411f898a196c6718c1480470d9c0114119847e000208ac25503ed004e00983248227004c1bb40438026010a01ac01300690426009824c8203004c26740e380260eca06cc01301b10386009814881bb004c104400980260022054c0130151034600982d4805b004c01640cd80260e02062c01306fd026e009809a8187004c1bc40ad80260dc2053c01306c10296009833e8133004c186409580260b6a048c01305a101fe00982c880df004c16040618026)))) (q (q (ReplayFast.packedGroup 6 0x2472007c64300be190c31f862b0bfa01ac41a88310b1a186c175834904ee206c29885350ef220cc41786fb0b1e14440c181db102d000e0018609096e12bc25a884d1926218a001c0610cfa1a1c32186410c1617f404280150006003c23b806900c60b846ea8032802b0214030867d0d0e190c31f860b002a2e7c145408580c219f434386431a8e2e8464482ef003a0032030c0270c82018433f8085174a120c0334085804e182426184bd00e612a402a406181c6009c321863f00aa12f4177823700c2021458b40278c8201d401380a58c1636e40528070804f19040138041096e213a013c077004d029664486850189028664082eb046a312204fc055097e01ca03fc0790011003603f800c806300c4266409980620f1a04bc03101f902560188144812300c4251408f80620e6a045c03109ad02260188d48810b00c4694408380623562040c03107d501fe01888c880fb00c43ce407b80621e6203cc0310d2d01de018869c80eb00c443a407380622172037c031104901ae018883680cf00c44444055806221ea027c03110d900be0188846805b00c4441402b80622152014c0311025001e018887e800b00c40ca8595000a0bd40038571005a1534163869702a200a40178ba0805300c434b828f00520c640158704805b063400380050aea0bd413d8d1b0526007c18c802980621a5c00e401f825a056c3bf8dbc800f00c417a8005031a1654131801f0cc60794646800705be020434b806f0a4600740ac8028803f0bd4002818d003e153468d814a803f00c401680050d2e0634147827b063200ac00f8ab905561baa00fc263003e0c640158d35056e296401c821c805b00c4002869705ea1654323801b058e09ec01681090a8e11ac2f1402d8062006c16386470d2e007c147832d009e313c26f896d063200ac13387048037191c2a68d1b0632116a002c2f50062047400d86430d1a35b432f818d003e0984133845b04f60014078816a803700c46b685bb023a190c0c6819503220bd413080050036173c3bf8175018e1454190806b0646019c23a854d0aa60d3c02a401b8cbe007c08e85bb1ada0bd4321818d04c200140778595005a006c052843702bd00162dd865f0b2a01f4146834300de0084073800480d7190c32f806b003e0392038c031129501ae01886431a36056c0ae82150aa201ac191812d029e197c2e781751906031c0458299004210dc4a5406b84da35c2032c031110d01860188d4080bf226c01884b5113901760a18c6480a70abc083405180622232013c253004d00c66b381490061012e24186310e5a1d9c08584508063359c0258053006201444b084b310c5014634d803100a1014e34984f88097122401882f7009501460b688628093118c32385b918fe10dc01b8701099500c617b84f9009200c400f8559078a359c32983111b6615ac20f83a900a230c4383866d0b5207241ab8b67166a2dbc341805d088a12940a78aba80a3045434182550a6d012617c801f1b8e012401880d1078a13e432983110b22014408e80f106aa095420f83a903922d6c568815316dd014606882fe8093034401582fd078a159c2b58d9080632e2c068804900a20f0c01889311ace12cc42740318d2600c442288431ace194c318809f01ea2102028c04901a2359c02f84b310790126068806100920f142c88d6705ee205440584b300a501265c583ab09a60f0c2d98d13094a1a4c304861505ee104c12a8d670ca60be41aa804903ee01ec60d8057040a14cc195805115ed01266b385c305ee1c1c142814d041e01240b9406185ee2e2c1d582e509f2134c6128255094a0bf409c8c91172a1c5c32982f90a6605bc618814f06620afc1db405f841624ba02ec0a110d1016e1298291000101561508037068214ba029c869107a06cc406405187822a12025c2530576000201ac2530231009e013800080570c24025401d803a001c132801f0cc600ac06483748057095400ec50d000f0144015801d000e00d2028c0d50b9e2e84032402b80a200ac02a867f028e014a02acd990055014e028864300a609942dd80410cc6342c16f856d00ba1a240fa83970466351c054816280a701443218265061603ec2e740518cc6007c132805f0056026421b8c051a8a03842eb849f007d00ae00f80410566252a00ec00704ca007c00e80410b76086c12e8641086601fc04a82d90056014402a825f0b5e014c01f808907d21354238405384ca007c00e821b0082190404a85bb00fe0b64015805100aa097c0a780530bae08ca02acd47039e18d4651805b05850146132801f04920f6c035402b84ca007c193806f031a0f8c686401d803e01cc003802b003a035420c826505be051c1f7401d80ea0154132802b05be0074003801f0cc604ec109807100a2062c030405180a2173c20b83ee80e3198c09d826505be2efc0b4806b830201860a1809080ab01c4015c05d003e033418d8cad03d607a4048857b003a099409f80210a7a00ac06a806100a100ae0f581e9195a04fc0108147003a007c066897104ca02442bd856d000e198c01584151ace067426e8697063e2c12015c53d003e01ac07684dd068a1064028805500562b6c124406b88e20d940ce8329084101860a78285039e08f202ec26501ae01746ea405580a210840c9802b04e90076132801f00c201fc32281eb03d2) (ReplayFast.packedGroup 5 0x641358663008a1e143938075001e019c31682ef04c200f4023800d07ba001c02781770069011e00c806f001e191c13580670c5a19ec0cc82b9057e34dc0274045801e019c3168043008219ca021c00f098a01d2020c5b500dd00860bb80068033013c035802100321e12010c00f060e18e46d2806e80131714004401f803e0082002c005004100fe01f8020807301040104037838a008201acdc5004100ce2e28094804b132401040178b2a0082008c24f0041002600483a5002e02b46d182f10d06016a004c09100ee008401a82ed00220022011c01d00fd008643484b500c9005e0a38042802319c400e800f80020142006c3cd0051002e2c6801d025e076c2f984050ded000e1af864d009d0006008808900061cc4032806f0b56019c000876d000d0006008808900ee000400680031796019403785ab0b36003c29880951ac216fc60f805903320bf4067800b045600bc0ec8ccd17c630da007c01100ee0034001873100de01946c48585018600aa001c767002201940018409004e00cc0278097023a10a403380770206187c04983cb005a12ec0258074800700440108037001e000c00b813700a9005e03584bb0022019403785ab097a12fc03a8027002e00b40228025000e14c4023802917b21bfc23740178cae0d9c5fb8023002e10d423880530742326c0b24003800612ec0718a7f013d00de010803700aa12f403a84bf004e190425d8765002201da01bc011012e190c07480750986009c03b8d92806700440478605011618546dc8da301ba1a0c0064021811e0044010802700ee0f0a010c06700220194010802b1b2e01d4027861f0c7610ac025802c80430ed404540118022023a00cc7271a12019a008c1370022013c019807508fa16ec04582010b2600bc32f806f0106019c12a80970042190c00c81e71b263014014802709760e9c11a85b71746012401c40218022013c019807508fa16ec04582010b26095404b8643023a364c60284370872009c010817f006e153c01cc15700590046027803300ea11f42dd808b0402095404b811d04c610dc21c8013005201bc0418235002205f40f6817f00721a0c679828503ee178402b40118b76080404383a50b260e9c04e8cf30bc2004459540339b2e022a013c073096a215a00ec01d006601c200ec02705c6099402f81e50b4209cc062856300ba1cd42b98191031a008400e800307aa075419e85d8803b07942b18191018a15cc39a80791aea09843bf801d04ae035c641405f80660bac0404033804e0b8c0564027896a0b9c41e40158c3a14d408f400f80ee0c4c1358ccf00b5000e00180a5001e190c013848308fa)) (q (ReplayFast.packedGroup 4 0x48440e400b811a0004001800d096a022c061809907ce2072001c0030002001c43783931039000e000800710d6186c13b848d0ef220b45e5864304c62074180823503f6028400182bf001603a409a400b8002346c15c81990e0608a42db84b719fd001e25a80008007077400e82350016060c3be86a90ee22e54167832f04b6110a000c001003203a40474001801e01040038075001e019c3168019051e01f403d8001004e00c45e287870f0a2f2c39487310e561c9c001802d009e10ac229864d1a6e1d8c01a80df06b20d6c09182890a6214b436d806f033200ec03680a3081608841164003801e01d40008027178a1e1439580310006019a000c08b00ea003c033862d0032000402784c5030a1e143958727172e1d8c1ac85311af600cc03c8024800f008401780450f0a1c9c03a800f00ce18b400c8001000e013c69b82bf00de077c171801a800f1e143938067005a001c0198763009d001e3c18b8f001e00bc0338015000e003c00c83031922003417a826317a6026c13080110099008603a8067000200840a380790906095456a402180ea011401e802100861e0c397800100aa10bc1ce839f005600dc01340218f0e011c0108028806f136c01b4021803209ac00780670c5a0f741768020808f1cc4019820d00dd00f603a800f098a) (q (ReplayFast.packedGroup 1 0x8c0004005801200e2001c08f0016000c0068001003a003c00b826301d20bd4002824300fe095407c811d086e004c01f801f093614ca007c001096a) (ReplayFast.packedGroup 0 0x18001000e20f2000c13700020014038400185de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18608 : (runProg 6 (evenMask 217) (s18608,get4 s18608 0) p18608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h48 h64 h78 h79 h87 h90 h96 h106 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s18608 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4726 u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1105,Z6294,Z1105,Z1105⟩,Z2029,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z212 65),(R (R Z5046 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u90 Z1334 90),(R Z6710 u64 64),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u48 Z2247 48),Z3246⟩,⟨⟨(R Z515 u15 15),(R Z5283 u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1555 32),Z7480,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3539⟩,⟨⟨Z859,(R Z5760 u106 106),Z859,Z859⟩,(R u4 Z1836 4),(R u53 Z2754 53),Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4929 u15 15) u79 79) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1132,(R Z6398 u64 64),Z1132,Z1132⟩,(R Z2078 u112 112),(R u57 Z2951 57)⟩,⟨⟨Z277,Z5114,Z277,Z277⟩,⟨Z1372,(R Z6981 u64 64),Z1372,Z1372⟩,(R Z2342 u110 110),Z3323⟩,⟨⟨(R u4 Z564 4),Z5498,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1611 32),Z7640,(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2646,Z3637⟩,⟨⟨Z941,(R (R Z5783 u106 106) u124 124),Z941,Z941⟩,(R u117 Z1900 117),(R u117 Z2789 117),Z4134⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4973 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1192,Z6526,Z1192,Z1192⟩,(R u46 Z2149 46),(R u121 Z3037 121)⟩,⟨⟨(R u4 Z352 4),Z5168,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1401 32),(R Z7226 u64 64),(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u48 Z2404 48),Z3380⟩,⟨⟨(R u78 Z632 78),Z5579,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1700 65),Z7694,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2681,Z3789⟩,⟨⟨(R u4 Z989 4),(R Z5835 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u46 Z1942 46),(R u117 Z2844 117),Z4492⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1254 57),Z6618,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2226,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z415 65),(R Z5256 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1499,(R Z7433 u64 64),Z1499,Z1499⟩,(R u48 (R u46 Z2455 46) 48),Z3443⟩,⟨⟨(R u78 Z695 78),(R Z5684 u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1787,(R Z7762 u64 64),Z1787,Z1787⟩,(R u53 Z2732 53),Z3859⟩,⟨⟨(R u53 Z1043 53),Z5998,(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z1986,Z2905,(R Z4611 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4907 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,Z6310,Z1114,Z1114⟩,(R u48 Z2038 48),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u90 Z1338 90),(R Z6805 u64 64),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),Z3258⟩,⟨⟨(R Z541 u79 79),(R Z5290 u87 87),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1562 32),(R Z7511 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2581,Z3574⟩,⟨⟨Z887,(R (R Z5765 u106 106) u124 124),Z887,Z887⟩,(R u68 Z1851 68),(R u53 Z2758 53),Z3903⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4952 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1150,Z6430,Z1150,Z1150⟩,Z2083,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z5137,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1376,(R Z7021 u64 64),Z1376,Z1376⟩,Z2347,Z3339⟩,⟨⟨(R u68 Z580 68),Z5508,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1618 32),Z7654,(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2660,Z3684⟩,⟨⟨(R Z966 u87 87),(R Z5788 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,(R u117 Z1909 117),(R u53 Z2809 53),Z4188⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4978 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1202 32),Z6546,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2194,(R u121 Z3041 121)⟩,⟨⟨(R u68 Z366 68),Z5188,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z7264 u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2413,Z3386⟩,⟨⟨Z644,(R Z5653 u106 106),Z644,Z644⟩,⟨Z1729,(R Z7704 u64 64),Z1729,Z1729⟩,Z2699,Z3806⟩,⟨⟨(R u68 Z1004 68),(R Z5861 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z1963,(R Z2880 u64 64),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6634,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2233,Z3206⟩,⟨⟨(R u65 Z424 65),(R Z5263 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1509,Z7448,Z1509,Z1509⟩,(R u48 Z2461 48),Z3489⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5708 u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1813,Z7788,Z1813,Z1813⟩,(R u117 Z2738 117),Z3863⟩,⟨⟨(R u117 Z1067 117),(R Z6098 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2004,Z2909,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4917 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,Z6330,Z1121,Z1121⟩,(R u48 Z2050 48),(R u121 Z2942 121)⟩,⟨⟨(R Z250 u14 14),(R Z5062 u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1346,(R Z6862 u64 64),Z1346,Z1346⟩,(R (R Z2293 u112 112) u124 124),Z3263⟩,⟨⟨(R u4 Z548 4),(R Z5308 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1571,(R Z7577 u64 64),Z1571,Z1571⟩,Z2608,Z3593⟩,⟨⟨(R u90 Z901 90),(R Z5775 u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,(R u68 Z1859 68),(R u117 Z2781 117),(R (R (R Z4084 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4961 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1155,Z6454,Z1155,Z1155⟩,(R u121 Z2121 121),(R u57 Z3002 57)⟩,⟨⟨Z334,(R Z5149 u106 106),Z334,Z334⟩,⟨Z1387,(R Z7036 u64 64),Z1387,Z1387⟩,(R u46 Z2354 46),Z3355⟩,⟨⟨(R u68 Z587 68),(R Z5542 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z7666 u64 64),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,Z2666,Z3756⟩,⟨⟨Z970,(R Z5808 u124 124),Z970,Z970⟩,(R u117 Z1917 117),(R u53 Z2819 53),Z4366⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4994 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1229 u87 87) u96 96),Z6570,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2210,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z373 68),(R Z5213 u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1470,Z7383,Z1470,Z1470⟩,Z2439,Z3418⟩,⟨⟨(R u78 Z680 78),(R (R Z5669 u106 106) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1761,(R Z7732 u64 64),Z1761,Z1761⟩,Z2715,Z3828⟩,⟨⟨(R u68 Z1012 68),(R Z5867 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1973,Z2894,(R Z4568 u106 106)⟩⟩,⟨⟨⟨Z175,(R (R Z5024 u15 15) u79 79),Z175,Z175⟩,⟨(R u121 Z1279 121),Z6666,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2237,Z3211⟩,⟨⟨(R u65 Z431 65),(R (R Z5269 u87 87) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u78 Z1534 78),Z7456,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u48 (R u46 Z2469 46) 48),Z3498⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z5724,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1817,(R Z7807 u64 64),Z1817,Z1817⟩,(R u117 Z2743 117),Z3873⟩,⟨⟨Z1087,Z6162,Z1087,Z1087⟩,Z2012,(R u57 Z2916 57),Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4923 u15 15) u79 79) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,Z6362,Z1125,Z1125⟩,Z2066,Z2946⟩,⟨⟨(R u78 Z263 78),(R Z5072 u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1363,(R Z6916 u64 64),Z1363,Z1363⟩,Z2321,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u4 Z557 4),Z5446,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z7604 u64 64),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,Z2613,Z3615⟩,⟨⟨Z917,(R Z5779 u106 106),Z917,Z917⟩,(R u68 Z1864 68),(R u117 Z2785 117),(R (R Z4113 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4965 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1187 32),(R Z6490 u64 64),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u121 Z2128 121),(R u57 Z3012 57)⟩,⟨⟨(R u4 Z341 4),Z5159,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1391,(R Z7144 u64 64),Z1391,Z1391⟩,(R u46 Z2365 46),Z3373⟩,⟨⟨Z599,(R Z5549 u106 106),Z599,Z599⟩,⟨(R u65 Z1689 65),Z7679,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2672,Z3778⟩,⟨⟨(R u4 Z980 4),Z5823,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u46 Z1933 46),(R u117 Z2833 117),Z4406⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5004 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1234 u96 96),(R Z6600 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2220,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z387,(R Z5234 u87 87),Z387,Z387⟩,⟨Z1495,(R Z7422 u64 64),Z1495,Z1495⟩,(R (R Z2449 u79 79) u112 112),Z3425⟩,⟨⟨(R u78 Z686 78),Z5676,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1765,(R Z7753 u64 64),Z1765,Z1765⟩,(R u53 Z2721 53),Z3835⟩,⟨⟨Z1023,Z5970,Z1023,Z1023⟩,Z1977,Z2901,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5032 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u90 Z1326 90),(R Z6685 u64 64),(R u90 Z1326 90),(R u90 Z1326 90)⟩,Z2241,(R Z3235 u64 64)⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R Z5277 u87 87),(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨(R u90 (R u78 Z1545 78) 90),(R Z7473 u64 64),(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,(R u57 (R u53 Z2512 53) 57),Z3528⟩,⟨⟨(R u1 Z814 1),Z5745,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z7841 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2748 117),Z3877⟩,⟨⟨Z1098,Z6226,Z1098,Z1098⟩,Z2025,(R u57 Z2927 57),Z4705⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4728 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1108,Z6298,Z1108,Z1108⟩,Z2030,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z213 65),(R (R Z5049 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u90 Z1335 90),Z6734,(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u48 Z2248 48),Z3247⟩,⟨⟨Z517,(R Z5287 u87 87),Z517,Z517⟩,⟨(R u32 Z1557 32),(R Z7482 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3540⟩,⟨⟨Z864,(R Z5762 u106 106),Z864,Z864⟩,(R u4 Z1837 4),(R u53 Z2755 53),Z3882⟩⟩,⟨⟨⟨Z35,(R (R (R Z4933 u15 15) u79 79) u87 87),Z35,Z35⟩,⟨Z1134,Z6410,Z1134,Z1134⟩,(R Z2080 u112 112),(R u57 Z2952 57)⟩,⟨⟨Z291,Z5129,Z291,Z291⟩,⟨Z1373,(R Z6991 u64 64),Z1373,Z1373⟩,(R Z2344 u110 110),Z3331⟩,⟨⟨(R u4 Z566 4),Z5502,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1612 32),(R Z7642 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2648,Z3641⟩,⟨⟨Z942,(R Z5784 u106 106),Z942,Z942⟩,(R u117 Z1903 117),Z2806,Z4166⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4975 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1196 32),(R Z6530 u64 64),(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2151,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z353 4),Z5170,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1413 32),(R Z7237 u64 64),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u48 Z2406 48),Z3382⟩,⟨⟨(R u78 Z633 78),Z5583,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1703 65),(R Z7696 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2691,Z3799⟩,⟨⟨(R u4 Z990 4),Z5837,(R u4 Z990 4),(R u4 Z990 4)⟩,Z1951,(R u117 Z2846 117),Z4496⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6622,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2228,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5258 u87 87) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1500,Z7438,Z1500,Z1500⟩,(R u48 (R u46 Z2456 46) 48),Z3445⟩,⟨⟨(R u78 Z699 78),Z5685,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1789,(R Z7767 u64 64),Z1789,Z1789⟩,(R u53 Z2735 53),Z3860⟩,⟨⟨(R u117 Z1056 117),Z6022,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1992,Z2906,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4909 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1115,Z6318,Z1115,Z1115⟩,Z2040,(R u121 Z2938 121)⟩,⟨⟨Z225,(R (R (R Z5055 u15 15) u79 79) u124 124),Z225,Z225⟩,⟨(R u90 Z1339 90),(R Z6828 u64 64),(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R (R Z2290 u106 106) u112 112),Z3259⟩,⟨⟨Z543,(R Z5302 u87 87),Z543,Z543⟩,⟨Z1564,(R Z7530 u64 64),Z1564,Z1564⟩,Z2582,Z3575⟩,⟨⟨(R u90 Z892 90),(R Z5766 u106 106),(R u90 Z892 90),(R u90 Z892 90)⟩,(R u68 Z1853 68),(R u53 Z2760 53),(R (R (R Z4054 u15 15) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4954 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1151,Z6442,Z1151,Z1151⟩,(R u57 Z2086 57),Z2999⟩,⟨⟨(R Z329 u79 79),(R Z5138 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1377,(R Z7026 u64 64),Z1377,Z1377⟩,(R u48 (R u46 Z2349 46) 48),Z3341⟩,⟨⟨(R u68 Z581 68),(R Z5522 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1620 32),Z7655,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2661,Z3719⟩,⟨⟨Z967,Z5794,Z967,Z967⟩,(R u117 Z1911 117),(R u53 Z2810 53),(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4991 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1205,Z6562,Z1205,Z1205⟩,Z2196,Z3072⟩,⟨⟨(R u68 Z367 68),Z5189,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,(R Z7286 u64 64),Z1447,Z1447⟩,Z2415,Z3412⟩,⟨⟨Z645,(R Z5664 u106 106),Z645,Z645⟩,⟨Z1734,(R Z7722 u64 64),Z1734,Z1734⟩,Z2705,Z3823⟩,⟨⟨(R u68 Z1006 68),Z5862,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z1966,(R Z2881 u64 64),(R Z4558 u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1274 121),Z6646,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2234,(R Z3207 u110 110)⟩,⟨⟨(R u65 Z427 65),(R (R Z5265 u87 87) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1515 32),Z7450,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u48 Z2463 48),Z3491⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5709 u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1814,(R Z7790 u64 64),Z1814,Z1814⟩,(R u117 Z2740 117),Z3864⟩,⟨⟨(R u117 Z1069 117),(R Z6100 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2007,Z2910,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4919 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1122,Z6342,Z1122,Z1122⟩,Z2057,(R u121 Z2943 121)⟩,⟨⟨Z251,(R Z5064 u87 87),Z251,Z251⟩,⟨Z1347,(R Z6873 u64 64),Z1347,Z1347⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3292⟩,⟨⟨(R u4 Z551 4),(R (R Z5311 u87 87) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1592,(R Z7587 u64 64),Z1592,Z1592⟩,Z2609,Z3594⟩,⟨⟨(R u90 Z905 90),(R (R Z5776 u106 106) u124 124),(R u90 Z905 90),(R u90 Z905 90)⟩,(R u68 Z1860 68),(R u117 Z2782 117),(R (R Z4090 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4962 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,Z6462,Z1182,Z1182⟩,(R u121 Z2123 121),(R u57 Z3003 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z5154 u106 106) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1388,(R Z7117 u64 64),Z1388,Z1388⟩,(R u48 (R u46 Z2359 46) 48),Z3357⟩,⟨⟨(R u68 Z589 68),(R Z5543 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z7672 u64 64),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2667,Z3760⟩,⟨⟨(R u4 Z973 4),Z5812,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1919,(R u53 Z2820 53),Z4368⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4998 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1230 u87 87) u96 96),Z6581,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,Z2212,(R Z3078 u64 64)⟩,⟨⟨(R u68 Z377 68),(R Z5217 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1471,(R Z7387 u64 64),Z1471,Z1471⟩,Z2441,Z3420⟩,⟨⟨(R u78 Z681 78),(R Z5670 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1762 u106 106),(R Z7740 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2716 u124 124),Z3829⟩,⟨⟨(R u68 Z1013 68),Z5868,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z1974 u110 110),Z2895,(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z6670 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2238,(R Z3232 u64 64)⟩,⟨⟨Z440,(R (R (R Z5274 u87 87) u106 106) u124 124),Z440,Z440⟩,⟨(R u78 Z1536 78),Z7458,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u48 Z2472 48),Z3500⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z5730,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1818,(R Z7826 u64 64),Z1818,Z1818⟩,(R u117 Z2744 117),Z3874⟩,⟨⟨Z1088,(R Z6166 u64 64),Z1088,Z1088⟩,Z2014,(R u57 Z2918 57),Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4926 u15 15) u79 79) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1126,Z6370,Z1126,Z1126⟩,Z2068,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z268 78),(R Z5092 u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1364,(R Z6945 u64 64),Z1364,Z1364⟩,Z2332,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u4 Z560 4),Z5453,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z7626 u64 64),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,Z2623,Z3619⟩,⟨⟨Z935,(R (R Z5780 u106 106) u124 124),Z935,Z935⟩,(R u53 Z1874 53),(R u117 Z2786 117),(R (R Z4114 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4967 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1189,(R Z6492 u64 64),Z1189,Z1189⟩,(R Z2131 u106 106),(R u57 Z3013 57)⟩,⟨⟨(R u4 Z345 4),Z5161,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1392,Z7158,Z1392,Z1392⟩,Z2401,Z3375⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5556 u124 124),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),(R Z7681 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2677,Z3780⟩,⟨⟨(R u4 Z984 4),Z5826,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u46 Z1935 46),(R u117 Z2834 117),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5008 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1235,Z6602,Z1235,Z1235⟩,Z2221,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u1 Z389 1),(R Z5247 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1496,Z7428,Z1496,Z1496⟩,(R (R Z2450 u79 79) u112 112),Z3427⟩,⟨⟨(R u78 Z689 78),Z5681,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1770,Z7754,Z1770,Z1770⟩,(R u53 Z2725 53),Z3837⟩,⟨⟨(R u53 Z1027 53),Z5982,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z1981,Z2902,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5034 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u90 Z1328 90),(R Z6686 u64 64),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2242,Z3237⟩,⟨⟨(R u90 (R u78 Z478 78) 90),(R Z5280 u87 87),(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨(R u78 Z1546 78),Z7474,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u57 (R u53 Z2518 53) 57),Z3531⟩,⟨⟨(R u65 Z840 65),Z5748,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z7847 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2751 117),Z3878⟩,⟨⟨Z1100,(R Z6230 u64 64),Z1100,Z1100⟩,Z2026,(R u57 Z2929 57),Z4706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4732,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1110,Z6302,Z1110,Z1110⟩,(R u48 Z2032 48),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u90 Z1336 90),Z6788,(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u48 Z2253 48),Z3255⟩,⟨⟨Z535,(R Z5288 u87 87),Z535,Z535⟩,⟨(R u32 Z1558 32),(R Z7487 u64 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2560,Z3550⟩,⟨⟨Z871,(R Z5763 u106 106),Z871,Z871⟩,(R u4 Z1838 4),(R u53 Z2756 53),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4935 u15 15) u79 79) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,Z6414,Z1135,Z1135⟩,(R Z2081 u112 112),(R u121 Z2977 121)⟩,⟨⟨(R Z302 u15 15),Z5132,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1374,(R Z7000 u64 64),Z1374,Z1374⟩,(R Z2345 u110 110),Z3335⟩,⟨⟨(R u68 Z574 68),Z5505,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1614 32),Z7649,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2649,Z3647⟩,⟨⟨Z958,(R (R Z5786 u106 106) u124 124),Z958,Z958⟩,(R u117 Z1905 117),(R u53 Z2807 53),(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u32 Z1197 32),Z6534,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u46 Z2154 46),(R u121 Z3039 121)⟩,⟨⟨(R u68 Z361 68),Z5171,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u90 Z1422 90),(R Z7247 u64 64),(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R u48 Z2407 48),Z3384⟩,⟨⟨(R u78 Z634 78),(R Z5585 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1706,Z7699,Z1706,Z1706⟩,Z2693,Z3801⟩,⟨⟨(R u68 Z999 68),Z5856,(R u68 Z999 68),(R u68 Z999 68)⟩,Z1954,Z2859,(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z6626 u64 64),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2230,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z5259 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1502 32),Z7441,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u48 (R u46 Z2458 46) 48),Z3446⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5686,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1802,(R Z7768 u64 64),Z1802,Z1802⟩,(R u53 Z2736 53),Z3861⟩,⟨⟨(R u117 Z1058 117),(R Z6026 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1995,Z2907,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1116,Z6322,Z1116,Z1116⟩,(R u48 Z2044 48),(R u121 Z2939 121)⟩,⟨⟨Z228,(R (R Z5056 u15 15) u79 79),Z228,Z228⟩,⟨(R u90 Z1340 90),(R Z6838 u64 64),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3260⟩,⟨⟨(R Z544 u79 79),(R Z5305 u87 87),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1566,(R Z7560 u64 64),Z1566,Z1566⟩,Z2602,Z3589⟩,⟨⟨(R u90 Z895 90),(R Z5767 u106 106),(R u90 Z895 90),(R u90 Z895 90)⟩,(R u68 Z1854 68),(R u53 Z2762 53),(R (R Z4066 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1152,(R Z6446 u64 64),Z1152,Z1152⟩,(R u57 Z2089 57),(R u57 Z3000 57)⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z5139,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1381,(R Z7030 u64 64),Z1381,Z1381⟩,(R u48 (R u46 Z2350 46) 48),Z3352⟩,⟨⟨(R u68 Z583 68),Z5527,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1623 32),Z7657,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2663,Z3721⟩,⟨⟨(R Z968 u87 87),Z5795,(R Z968 u87 87),(R Z968 u87 87)⟩,(R u117 Z1913 117),(R u53 Z2817 53),Z4314⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1221,(R Z6566 u64 64),Z1221,Z1221⟩,Z2198,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z371 68),(R Z5191 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1450,(R Z7342 u64 64),Z1450,Z1450⟩,Z2418,Z3413⟩,⟨⟨(R Z651 u79 79),(R Z5666 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1744,(R Z7726 u64 64),Z1744,Z1744⟩,(R Z2713 u124 124),Z3826⟩,⟨⟨(R u68 Z1008 68),Z5864,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z1971 u110 110),(R Z2883 u64 64),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1276 121),(R Z6650 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2235,(R Z3208 u110 110)⟩,⟨⟨(R u65 Z428 65),(R Z5266 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1531 90),(R Z7452 u64 64),(R u90 Z1531 90),(R u90 Z1531 90)⟩,(R u48 (R u46 Z2465 46) 48),Z3493⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5717,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1815,(R Z7795 u64 64),Z1815,Z1815⟩,(R u117 Z2741 117),Z3866⟩,⟨⟨(R Z1070 u87 87),Z6138,(R Z1070 u87 87),(R Z1070 u87 87)⟩,Z2008,Z2911,(R Z4682 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4920 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1123,(R Z6346 u64 64),Z1123,Z1123⟩,Z2059,(R u121 Z2944 121)⟩,⟨⟨(R Z254 u14 14),(R Z5065 u87 87),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1349,(R Z6882 u64 64),Z1349,Z1349⟩,Z2295,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u4 Z554 4),(R Z5312 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z7596 u64 64),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,Z2610,Z3613⟩,⟨⟨(R u90 Z908 90),(R Z5777 u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u68 Z1862 68),(R u117 Z2783 117),(R (R Z4092 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1184 32),Z6470,(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u121 Z2125 121),(R u57 Z3010 57)⟩,⟨⟨(R u4 Z339 4),(R Z5155 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1389,Z7132,Z1389,Z1389⟩,(R u48 (R u46 Z2360 46) 48),Z3359⟩,⟨⟨(R u68 Z590 68),(R Z5546 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1659,Z7673,Z1659,Z1659⟩,Z2668,Z3762⟩,⟨⟨(R u4 Z976 4),(R Z5815 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,Z1924,(R u53 Z2821 53),Z4374⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5000 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1232 u87 87) u96 96),Z6594,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,Z2216,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z5219 u87 87) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1473,(R Z7391 u64 64),Z1473,Z1473⟩,Z2444,Z3422⟩,⟨⟨(R u78 Z683 78),(R Z5671 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1763 u106 106),Z7743,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2717 u124 124),Z3830⟩,⟨⟨(R u68 Z1015 68),Z5871,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z1975 u110 110),Z2897,(R (R Z4579 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5027 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u90 Z1317 90),Z6677,(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2239,(R Z3233 u64 64)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5275 u87 87) u106 106),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u90 (R u78 Z1543 78) 90),(R Z7460 u64 64),(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,(R (R u48 Z2479 48) u64 64),Z3505⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5731,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u4 Z1822 4),Z7834,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2745 117),Z3875⟩,⟨⟨Z1090,Z6194,Z1090,Z1090⟩,Z2021,(R u57 Z2920 57),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,Z6382,Z1127,Z1127⟩,Z2072,(R u57 Z2948 57)⟩,⟨⟨(R u78 Z269 78),Z5100,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1368,(R Z6958 u64 64),Z1368,Z1368⟩,Z2334,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u4 Z561 4),(R (R Z5470 u106 106) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1608 32),(R Z7631 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2634,Z3620⟩,⟨⟨Z938,(R Z5781 u106 106),Z938,Z938⟩,(R u53 Z1879 53),(R u117 Z2787 117),(R (R Z4115 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1190 32),Z6494,(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u46 Z2141 46),(R u57 Z3014 57)⟩,⟨⟨(R u4 Z346 4),(R Z5162 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1393,(R Z7162 u64 64),Z1393,Z1393⟩,(R u48 Z2402 48),Z3376⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5564,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),(R Z7686 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2678,Z3784⟩,⟨⟨(R u4 Z986 4),Z5830,(R u4 Z986 4),(R u4 Z986 4)⟩,Z1937,(R u117 Z2835 117),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5010 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),Z6606,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2222,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u1 Z392 1),(R Z5250 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,Z7429,Z1497,Z1497⟩,(R (R Z2451 u79 79) u112 112),Z3430⟩,⟨⟨(R u78 Z690 78),Z5682,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1776,(R Z7758 u64 64),Z1776,Z1776⟩,(R u53 Z2726 53),Z3854⟩,⟨⟨(R u53 Z1032 53),Z5986,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1982,Z2903,(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5035 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u90 Z1329 90),(R Z6706 u64 64),(R u90 Z1329 90),(R u90 Z1329 90)⟩,(R u48 Z2243 48),Z3243⟩,⟨⟨Z493,(R Z5281 u87 87),Z493,Z493⟩,⟨Z1553,Z7476,Z1553,Z1553⟩,(R u121 (R u117 Z2538 117) 121),Z3534⟩,⟨⟨(R u65 Z843 65),(R Z5753 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1833 4),(R Z7848 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2752 117),Z3879⟩,⟨⟨Z1103,Z6262,Z1103,Z1103⟩,Z2027,(R u121 Z2930 121),Z4707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4904 u15 15) u79 79) u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1113,Z6306,Z1113,Z1113⟩,Z2033,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z218 65),(R (R Z5052 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u90 Z1337 90),(R Z6792 u64 64),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u48 Z2254 48),Z3256⟩,⟨⟨(R Z540 u79 79),(R (R Z5289 u87 87) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1560 32),(R Z7488 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2576,Z3572⟩,⟨⟨(R Z885 u26 26),(R Z5764 u106 106),(R Z885 u26 26),(R Z885 u26 26)⟩,(R u68 Z1848 68),(R u53 Z2757 53),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4936 u15 15) u79 79) u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1146,Z6418,Z1146,Z1146⟩,(R Z2082 u112 112),(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R Z303 u15 15),Z5134,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1375,(R Z7015 u64 64),Z1375,Z1375⟩,(R Z2346 u110 110),Z3337⟩,⟨⟨(R u68 Z577 68),(R Z5507 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1617 32),(R Z7651 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2659,Z3651⟩,⟨⟨(R Z964 u87 87),(R (R Z5787 u106 106) u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,(R u117 Z1907 117),(R u53 Z2808 53),Z4186⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4977 u15 15) u79 79),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u32 Z1200 32),Z6538,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2189,(R u121 Z3040 121)⟩,⟨⟨(R u68 Z365 68),Z5186,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u90 Z1423 90),(R Z7256 u64 64),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u48 Z2409 48),Z3385⟩,⟨⟨(R u78 Z635 78),Z5586,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1712,Z7702,Z1712,Z1712⟩,Z2698,Z3803⟩,⟨⟨(R u68 Z1002 68),Z5859,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z1962,Z2878,Z4508⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6633,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2232,(R Z3205 u110 110)⟩,⟨⟨(R u65 Z422 65),(R Z5260 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1504 32),(R Z7443 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u48 Z2459 48),Z3488⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5707,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1808,Z7782,Z1808,Z1808⟩,(R u117 Z2737 117),Z3862⟩,⟨⟨(R u117 Z1059 117),Z6070,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2001,Z2908,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4913 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1117,Z6326,Z1117,Z1117⟩,(R u48 Z2047 48),(R u121 Z2940 121)⟩,⟨⟨(R Z249 u14 14),(R Z5061 u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1341,(R Z6847 u64 64),Z1341,Z1341⟩,(R (R Z2292 u106 106) u124 124),Z3261⟩,⟨⟨(R Z545 u79 79),(R Z5306 u87 87),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1568,(R Z7565 u64 64),Z1568,Z1568⟩,Z2607,Z3591⟩,⟨⟨(R u90 Z899 90),(R Z5774 u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u68 Z1857 68),(R u117 Z2780 117),(R (R Z4076 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4960 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1154,Z6450,Z1154,Z1154⟩,(R u57 Z2095 57),(R u57 Z3001 57)⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z5148 u106 106),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1384,(R Z7035 u64 64),Z1384,Z1384⟩,(R u48 (R u46 Z2351 46) 48),Z3353⟩,⟨⟨(R u68 Z586 68),Z5531,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z7659 u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,Z2665,Z3735⟩,⟨⟨(R Z969 u87 87),Z5805,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u117 Z1914 117),(R u53 Z2818 53),Z4354⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4993 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1224,(R Z6568 u64 64),Z1224,Z1224⟩,Z2207,(R Z3074 u64 64)⟩,⟨⟨(R u68 Z372 68),Z5192,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1469,(R Z7361 u64 64),Z1469,Z1469⟩,Z2438,Z3417⟩,⟨⟨(R u78 Z679 78),(R Z5667 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1760 u106 106),(R Z7731 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2714 u124 124),Z3827⟩,⟨⟨(R u68 Z1010 68),Z5865,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z1972 u110 110),Z2891,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1277 121),Z6654,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2236,(R Z3209 u110 110)⟩,⟨⟨(R u65 Z430 65),(R (R Z5268 u87 87) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z7455,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,(R u48 (R u46 Z2467 46) 48),Z3495⟩,⟨⟨Z758,Z5723,Z758,Z758⟩,⟨Z1816,Z7803,Z1816,Z1816⟩,(R u117 Z2742 117),Z3868⟩,⟨⟨Z1076,Z6150,Z1076,Z1076⟩,Z2010,(R u57 Z2914 57),(R Z4683 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4922 u15 15) u79 79) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,Z6358,Z1124,Z1124⟩,Z2062,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z262 78),(R Z5071 u87 87),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1358,(R Z6900 u64 64),Z1358,Z1358⟩,(R u46 Z2299 46),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u4 Z555 4),Z5430,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1601 u87 87) u96 96),Z7602,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,Z2611,Z3614⟩,⟨⟨Z913,(R Z5778 u106 106),Z913,Z913⟩,(R u68 Z1863 68),(R u117 Z2784 117),(R (R Z4104 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4964 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1186,Z6486,Z1186,Z1186⟩,(R u121 Z2126 121),(R u57 Z3011 57)⟩,⟨⟨(R u4 Z340 4),(R Z5156 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1390,(R Z7136 u64 64),Z1390,Z1390⟩,(R u48 (R u46 Z2362 46) 48),Z3372⟩,⟨⟨(R u68 Z592 68),(R (R Z5548 u106 106) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),(R Z7677 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2671,Z3776⟩,⟨⟨(R u4 Z978 4),Z5816,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1928,(R u53 Z2822 53),Z4398⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z6598 u64 64),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,Z2219,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z5225 u87 87) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1487,(R Z7410 u64 64),Z1487,Z1487⟩,(R Z2448 u112 112),Z3424⟩,⟨⟨(R u78 Z684 78),Z5674,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1764 u106 106),(R Z7747 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R Z2718 u124 124),Z3833⟩,⟨⟨(R u68 Z1016 68),(R Z5872 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z1976 u110 110),Z2899,(R (R Z4580 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5031 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u90 Z1325 90),Z6682,(R u90 Z1325 90),(R u90 Z1325 90)⟩,Z2240,(R Z3234 u64 64)⟩,⟨⟨(R Z462 u14 14),(R (R Z5276 u87 87) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u90 Z1544 90),Z7463,(R u90 Z1544 90),(R u90 Z1544 90)⟩,Z2507,Z3527⟩,⟨⟨Z811,Z5741,Z811,Z811⟩,⟨(R u4 Z1825 4),(R Z7836 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2747 117),Z3876⟩,⟨⟨Z1093,Z6202,Z1093,Z1093⟩,Z2024,(R u57 Z2922 57),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4928 u15 15) u79 79) u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1128,Z6394,Z1128,Z1128⟩,(R Z2077 u112 112),(R u57 Z2949 57)⟩,⟨⟨(R u78 Z274 78),Z5101,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1370,(R Z6970 u64 64),Z1370,Z1370⟩,Z2339,Z3319⟩,⟨⟨(R u4 Z563 4),(R Z5472 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1609 32),Z7637,(R u32 Z1609 32),(R u32 Z1609 32)⟩,Z2635,Z3635⟩,⟨⟨Z940,(R Z5782 u106 106),Z940,Z940⟩,(R u53 Z1885 53),(R u117 Z2788 117),(R (R Z4116 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4971 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1191 32),Z6502,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u46 Z2147 46),(R u121 Z3036 121)⟩,⟨⟨(R u4 Z347 4),Z5163,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,(R Z7201 u64 64),Z1394,Z1394⟩,(R u48 Z2403 48),Z3378⟩,⟨⟨(R u78 Z631 78),Z5576,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1698 65),(R Z7687 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2680,Z3787⟩,⟨⟨(R u4 Z987 4),Z5833,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u46 Z1939 46),(R u117 Z2843 117),Z4480⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5011 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1253 57),Z6610,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2224,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u1 Z398 1),(R Z5254 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1498,Z7431,Z1498,Z1498⟩,(R (R Z2452 u79 79) u112 112),Z3441⟩,⟨⟨(R u78 Z692 78),Z5683,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1782,Z7760,Z1782,Z1782⟩,(R u53 Z2729 53),Z3858⟩,⟨⟨(R u53 Z1038 53),Z5990,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1984,Z2904,Z4600⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5045 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u90 Z1330 90),(R Z6708 u64 64),(R u90 Z1330 90),(R u90 Z1330 90)⟩,Z2245,Z3244⟩,⟨⟨(R Z514 u15 15),(R (R Z5282 u87 87) u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1554 32),(R Z7478 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3536⟩,⟨⟨(R u65 Z849 65),(R Z5759 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),(R Z7852 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2753,Z3880⟩,⟨⟨Z1104,Z6286,Z1104,Z1104⟩,Z2028,(R u121 Z2931 121),Z4708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18608 ok18608)
