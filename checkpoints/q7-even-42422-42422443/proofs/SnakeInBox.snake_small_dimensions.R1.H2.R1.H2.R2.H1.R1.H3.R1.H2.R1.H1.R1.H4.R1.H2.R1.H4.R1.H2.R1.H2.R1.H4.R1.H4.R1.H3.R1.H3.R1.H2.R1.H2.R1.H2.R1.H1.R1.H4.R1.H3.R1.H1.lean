import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s37033 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 7231970441589584003104) (lf 90117)) (node (lf 88859811120682653817520134) (lf 1144039658738401380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 1026932871938031692) (lf 56630687948871) (lf 56630687948871)) (node (lf 811051) (lf 972878681226281016) (lf 811051) (lf 811051))) (node (node (lf 1646745) (lf 3457381) (lf 7674692308155511570480) (lf 1646745)) (node (lf 12819243179) (lf 963864886311043116) (lf 12819243179) (lf 12819243179)) (node (lf 13758931085) (lf 1135024762163822678) (lf 13758931085) (lf 13758931085)) (node (lf 141303419347153) (lf 7969714092754625363980) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013756563) (lf 981879282806915079) (lf 1153035866970128452) (lf 12013756563)) (node (lf 99517816152213) (lf 9298140896832749518900) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 1022405085738827788) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 5903633724897170210836) (lf 17114783975) (lf 17114783975))) (node (node (lf 1548443) (lf 1035940071326973957) (lf 1548443) (lf 1548443)) (node (lf 11658900734477227950124) (lf 1080989262411497526) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 59930430971973) (lf 1022418280818081818) (lf 59930430971973) (lf 59930430971973)) (node (lf 3547567) (lf 7969930271034297679894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3162439) (lf 7969885240535582031904) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 138547525812344) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436416069) (lf 112158239883340) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 140754334220348) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624369291) (lf 3408241) (lf 7010609525898806263864) (lf 13624369291)) (node (lf 1071953479747289230) (lf 1026915281094344748) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192777) (lf 1026940569861783642) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 140752387670028) (lf 974947) (lf 974947))) (node (node (lf 963853893275631750) (lf 918833288956182580) (lf 140752388292696) (lf 963853893275631750)) (node (lf 34638307581975) (lf 1135006070466347060) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048137830297584074776) (lf 1022401787338113038) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2089211) (lf 7231970434992514236436) (lf 2089211) (lf 2089211))) (node (node (lf 4228128791) (lf 131950321729614) (lf 4228128791) (lf 4228128791)) (node (lf 516151) (lf 8412634134196832010298) (lf 516151) (lf 516151)) (node (lf 108203214782563847118798918) (lf 1022425977802244128) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260687) (lf 6789194537325686030362) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1220741) (lf 3342673) (lf 1153022670682914852) (lf 1220741)) (node (lf 12550774955) (lf 94563234922540) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 1080981565829988430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484325) (lf 1022435875957178438) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 3473785) (lf 999913478834225208) (lf 1187857)) (node (lf 1466419) (lf 98964100005940) (lf 1466419) (lf 1466419)) (node (lf 680003) (lf 1080990361923141728) (lf 680003) (lf 680003)) (node (lf 2056403) (lf 7010483402019495477262) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 9060335670) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 112156629106742) (lf 101716906541208) (lf 101716906541208)) (node (lf 14698569931) (lf 1022399588717477908) (lf 14698569931) (lf 14698569931)) (node (lf 14093884496544902529086) (lf 7969687076654419230742) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830161) (lf 1026940570868416602) (lf 6509830161) (lf 6509830161)) (node (lf 4094107681) (lf 8412679170193105797178) (lf 4094107681) (lf 4094107681)) (node (lf 66528037642343) (lf 140752723410980) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 999913476820959258) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598033) (lf 3391835) (lf 1153025969352065062) (lf 598033)) (node (lf 90673421238057828838834188) (lf 918828887218683948) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551661581) (lf 1144040757645852750) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 17181728990) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 3473791) (lf 999917877149237308) (lf 11879456909)) (node (lf 33538930286643) (lf 8855355988668131672116) (lf 33538930286643) (lf 33538930286643)) (node (lf 1531287650886516756) (lf 9372026978707803340900) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 958517) (lf 999902480899211278) (lf 958517) (lf 958517))) (node (node (lf 12550627475) (lf 139646903238710) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 1080981565829988406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193520556769360) (lf 1022405086409916438) (lf 193520556769360) (lf 193520556769360)) (node (lf 9408965512754617893054) (lf 1153018271696814102) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 131950455947360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1144016568389992506) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 1022424879364341808) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244337) (lf 1153012774809681952) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3244349) (lf 999902482107170848) (lf 155659)) (node (lf 1035920284480454790) (lf 126452897874022) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023060679) (lf 963882476886474828) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 140749837197368) (lf 1958125) (lf 1958125))) (node (node (lf 1006739467) (lf 3424615) (lf 999903582692556848) (lf 1006739467)) (node (lf 16040468647) (lf 8486484153190006341676) (lf 16040468647) (lf 16040468647)) (node (lf 12322920481182758551622) (lf 1080981566367072342) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419314353) (lf 1153011673955860492) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3556941843) (lf 1035922479140667399) (lf 999913479773749318) (lf 3556941843)) (node (lf 134702591025317) (lf 1080962874132398132) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 1022418279878557708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66527500640313) (lf 7010456383720266088468) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12684894349) (lf 112159112495180) (lf 12684894349) (lf 12684894349)) (node (lf 12685107373) (lf 1080990361923141686) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280612) (lf 1022425977399590938) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227913) (lf 1153040261929697302) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1153035864554209312) (lf 1335435)) (node (lf 15637749927) (lf 1144052852877934716) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 8855464088253328293964) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 138003609010238) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887652990688889487364) (lf 3506545) (lf 7969840217733447778360) (lf 9887652990688889487364)) (node (lf 1450033) (lf 9298239971626505338924) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 9371981937213971415130) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 7010438366023221690382) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 1026919680013271092) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407757334) (lf 102259816349750) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311374549144) (lf 1022413881966198798) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065756268) (lf 7674701299961603538964) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 4228079631) (lf 138547525812302) (lf 4228079631) (lf 4228079631)) (node (lf 69823216705591) (lf 9298077849736501100602) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805324288167) (lf 138003608764448) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277077) (lf 6936804518712649908250) (lf 3277077) (lf 3277077)))) (node (node (node (lf 122887) (lf 3473749) (lf 1153025969217847332) (lf 122887)) (node (lf 12550758563) (lf 1080958476085542956) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 1080983764853276750) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 140754334302278) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957263) (lf 3219847) (lf 140752388030520) (lf 5435957263)) (node (lf 3959873587) (lf 837768491972378676) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 131949449314400) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 1153009475066789902) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 6442893319) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 1135019264605519926) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956382669815962) (lf 1022413882368851988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358953199) (lf 6789122477532624715798) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11208532131) (lf 1080983766396960858) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969646010400) (lf 981886979791339578) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 66528037642341) (lf 1022421580158320678) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 140752387784730) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187975) (lf 3539291) (lf 999913477626265638) (lf 1187975)) (node (lf 97318390243469) (lf 8412634126500250615852) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531386380) (lf 138546787582030) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454063665) (lf 1152999579327774732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 9060483077) (lf 7674728344649111994430) (lf 14027202705)) (node (lf 33538930286629) (lf 98962489589812) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713788998) (lf 9298240003512342544486) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 138554908639412) (lf 999903580410855438) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 120409073868947) (lf 102263507845178) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227823600260169882) (lf 1026940568519524406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401054597152) (lf 855766399216762902) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17249059068) (lf 999900282412793878) (lf 17249059068) (lf 17249059068))) (node (node (lf 125905692565667) (lf 138547525812320) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778626117) (lf 9371972912422530613306) (lf 6778626117) (lf 6778626117)) (node (lf 1049465172316979368) (lf 140749300326448) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424565) (lf 7674638256163890004000) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 7305766425083811184672) (lf 548883)) (node (lf 3825541159) (lf 131950321795184) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 8412697194487219961932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 1022424880169648188) (lf 1941675) (lf 1941675))) (node (node (lf 2885804043) (lf 3309929) (lf 1153030368069730352) (lf 2885804043)) (node (lf 12819194023) (lf 9371927868729675431980) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412365) (lf 9372081014206750490710) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818464107210014896) (lf 7010591487311040937996) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12147957909) (lf 94567060668460) (lf 1044957172629045318) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 8486529193584326639668) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288983) (lf 1022425976460066828) (lf 6510288983) (lf 6510288983)) (node (lf 113643491687329514818043960) (lf 999887088138846228) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1220749) (lf 1144026463994478597) (lf 1220749) (lf 1220749)) (node (lf 139100905971885) (lf 1135039055815114806) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108474179749) (lf 1022407286104293408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178765) (lf 6493974574551758274586) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3457357) (lf 1044957170078908448) (lf 1597603)) (node (lf 12416589993) (lf 7896017206044386557996) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 9298194953222417596492) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 140754334236734) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797121270329483268) (lf 3473779) (lf 7231979461982978293816) (lf 9887797121270329483268)) (node (lf 7583703081) (lf 837768490630168628) (lf 7583703081) (lf 7583703081)) (node (lf 131955422757064) (lf 1135026961187274842) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056437) (lf 1153003977508569102) (lf 2056437) (lf 2056437))) (node (node (lf 2214797333) (lf 98964099989509) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136309) (lf 1026922976333217846) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558312547387064394) (lf 1022424877082640398) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 14020088513050675347516) (lf 999913476418306068) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1288063580436086798) (lf 981902375571374166) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 17047216314) (lf 1026922976333381690) (lf 17047216314) (lf 17047216314)) (node (lf 9076870068535266394278) (lf 1022413883442593828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293463) (lf 1153022670011826202) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1171591) (lf 3408215) (lf 1153040262869221412) (lf 1171591)) (node (lf 24741897609229) (lf 837764093925867564) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 131948912312398) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 140752723771472) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 3441021) (lf 1153025970828460092) (lf 3288604689)) (node (lf 3959840787) (lf 8855274923874838855732) (lf 3959840787) (lf 3959840787)) (node (lf 981902380672499858) (lf 139646433427552) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131109) (lf 6936768483318561112078) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 126452763508790) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 125351037091894) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072781) (lf 1022424877485293588) (lf 2072781) (lf 2072781)) (node (lf 141304358887615) (lf 7969714098252183502870) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8338730055520019054755) (lf 119855828107354) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 981886981401952314) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 1022435873809694758) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 6936714450018637217824) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187973) (lf 3440993) (lf 6936804530807277813808) (lf 1187973)) (node (lf 130303739076749) (lf 9371864818334892130348) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432139) (lf 8855419057754612645974) (lf 14027432139) (lf 14027432139)) (node (lf 13577312605488242360368) (lf 999881590043754508) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812127763) (lf 837764092583575557) (lf 7969930293024530235454) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 98964100202548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 1135039055815180400) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 1153030365788028942) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805797005) (lf 1144016568994218042) (lf 10805797005) (lf 10805797005)) (node (lf 8389107771) (lf 1135026961187029046) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 124809469149206) (lf 843875) (lf 843875)) (node (lf 3162371) (lf 1153024868766679062) (lf 3162371) (lf 3162371))) (node (node (lf 6641602578041397330052) (lf 139647037456480) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 918844288368394372) (lf 9298239979323086733370) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893027) (lf 846777891659677752) (lf 893027) (lf 893027)) (node (lf 3408183) (lf 6936804522011184791584) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 8560145022098342395936) (lf 1204357)) (node (lf 7046766629) (lf 1144046255204073479) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 9371927886321861476428) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 124809469460540) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 3457387) (lf 999917876343930928) (lf 10403045515)) (node (lf 16040386703) (lf 94566053838892) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412305) (lf 119854821277786) (lf 53331750412305) (lf 53331750412305)) (node (lf 9445818463007429755056) (lf 1153025967607234572) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5838921751) (lf 1144008871808172039) (lf 1153040265822011472) (lf 5838921751)) (node (lf 9002857885867424645268) (lf 8855473082258443518004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120967257) (lf 1044959917515800588) (lf 8120967257) (lf 8120967257)) (node (lf 1040507) (lf 6936804515414115024916) (lf 1040507) (lf 1040507))) (node (node (lf 2214813719) (lf 119855827861582) (lf 2214813719) (lf 2214813719)) (node (lf 1564735) (lf 1144052852273938486) (lf 1564735) (lf 1564735)) (node (lf 8707908163813707907236) (lf 1022420480244023328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293453) (lf 7674566195271317061658) (lf 3293453) (lf 3293453)))) (node (node (node (lf 172037) (lf 3457359) (lf 7969786163542802956324) (lf 172037)) (node (lf 3959791659) (lf 8855247897879028072492) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 9372026965513663807564) (lf 15638012101) (lf 15638012101)) (node (lf 16175177957) (lf 124809469526084) (lf 16175177957) (lf 16175177957))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 1153025970560024632) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 981883680853508148) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823225868432) (lf 1080989262411497568) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023651) (lf 7969687072256372719630) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 1135006071070359604) (lf 5972959257) (lf 5972959257)) (node (lf 8120639513) (lf 1144016568389681206) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388194831515674) (lf 124809469083662) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249050813) (lf 5903651740395191353366) (lf 17249050813) (lf 17249050813))) (node (node (lf 270353) (lf 117656804851798) (lf 270353) (lf 270353)) (node (lf 4228325425) (lf 1135009369000886330) (lf 4228325425) (lf 4228325425)) (node (lf 1908841) (lf 1022431475628900388) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 7969849208440028119066) (lf 3359007) (lf 3359007)))) (node (node (node (lf 139271) (lf 3539287) (lf 1153018272770555942) (lf 139271)) (node (lf 33538393350157) (lf 8855274919476792344620) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 1080989262411497550) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 140751984681048) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 3359103) (lf 1153030368875036732) (lf 10805715087)) (node (lf 12550824099) (lf 918833285265195060) (lf 12550824099) (lf 12550824099)) (node (lf 5973254165) (lf 9298194966416557129828) (lf 5973254165) (lf 5973254165)) (node (lf 1024117) (lf 7010591488410552565774) (lf 1024117) (lf 1024117))) (node (node (lf 6107389979) (lf 131948911968263) (lf 6107389979) (lf 6107389979)) (node (lf 105016045559987) (lf 138546787237942) (lf 105016045559987) (lf 105016045559987)) (node (lf 139652943790294) (lf 124809469132820) (lf 139652943790294) (lf 139652943790294)) (node (lf 9445881521099734106334) (lf 999890386807996438) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528894308389) (lf 125353386082400) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161584323) (lf 1035930175722487866) (lf 14161584323) (lf 14161584323)) (node (lf 108807751488355205353373736) (lf 1022418282294476848) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440941) (lf 6494001599448057430048) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253521) (lf 3539297) (lf 999900284157624368) (lf 1253521)) (node (lf 8707709976289488486540) (lf 94566053691436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432133) (lf 1026938369496318038) (lf 14027432133) (lf 14027432133)) (node (lf 141303419363537) (lf 6493974566855176880140) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161191059) (lf 94566926106668) (lf 1153040264614051902) (lf 14161191059)) (node (lf 103916265447603) (lf 981883681256456244) (lf 103916265447603) (lf 103916265447603)) (node (lf 118211661586583) (lf 1022395190134030348) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 1153040261392826382) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684845205) (lf 963882479503720524) (lf 12684845205) (lf 12684845205)) (node (lf 4094074925) (lf 8053850166) (lf 4094074925) (lf 4094074925)) (node (lf 1892579) (lf 1022405086678351898) (lf 1892579) (lf 1892579)) (node (lf 3416479) (lf 1153025968278323222) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113757855876) (lf 1080989263820882020) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026932878649892996) (lf 9372080998813587701818) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1007727) (lf 1022421581366280248) (lf 1007727) (lf 1007727)) (node (lf 3178809) (lf 7969822190140798730272) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 7305757417884556427296) (lf 90119)) (node (lf 10847144912192706764806) (lf 1080990361923141637) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 98530627489893313900199942) (lf 112158239735884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007659) (lf 1022435875017654328) (lf 1007659) (lf 1007659))) (node (node (lf 1646761) (lf 3506533) (lf 7969840213335401267248) (lf 1646761)) (node (lf 11879669903) (lf 9298122878036193493036) (lf 11879669903) (lf 11879669903)) (node (lf 8707800064226900869260) (lf 1144031961552781398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419347121) (lf 999887087601975308) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161240211) (lf 1026915281966759980) (lf 1153040265016705092) (lf 14161240211)) (node (lf 103916265447589) (lf 9371927873127721943092) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 1022407284762116108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 6789077440436839301140) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805747853) (lf 1080976069681348684) (lf 10805747853) (lf 10805747853)) (node (lf 103916399665325) (lf 125352379449398) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930430971941) (lf 1022420479841370138) (lf 59930430971941) (lf 59930430971941)) (node (lf 3383707) (lf 999913476552523798) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3211591) (lf 1153030366995988512) (lf 1335431)) (node (lf 11342766245) (lf 139646903238776) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 1135019264605683788) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 1022424880303865918) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 7231970454783723536440) (lf 7453250302387237781643)) (node (lf 1071961176731369614) (lf 1035922480349102124) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192721) (lf 9371972930014716657754) (lf 62128917192721) (lf 62128917192721)) (node (lf 974931) (lf 1153002877996924942) (lf 974931) (lf 974931))) (node (node (lf 117657945956486) (lf 963869285229969460) (lf 1153049062452035672) (lf 117657945956486)) (node (lf 93694038668630720082395158) (lf 1144013269855305780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564376776) (lf 1022405085873045518) (lf 14564376776) (lf 14564376776)) (node (lf 2056411) (lf 7969840197942238478356) (lf 2056411) (lf 2056411))) (node (node (lf 4228128783) (lf 131950455947342) (lf 4228128783) (lf 4228128783)) (node (lf 8523341879) (lf 8486421110491804434490) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798886) (lf 1022431475360464928) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178773) (lf 6936768489915630878746) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3375445) (lf 7010609514903689986084) (lf 1351813)) (node (lf 11611234443) (lf 981879282806997036) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 117655797940302) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 124809469542470) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973581) (lf 3506553) (lf 1153035866164822072) (lf 1140973581)) (node (lf 3691421747) (lf 1135006070465806388) (lf 3691421747) (lf 3691421747)) (node (lf 679955) (lf 126451891093600) (lf 679955) (lf 679955)) (node (lf 2056371) (lf 7674566188674247294990) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 117656804573238) (lf 14563877015) (lf 14563877015)) (node (lf 12416516248) (lf 1026932871938015286) (lf 12416516248) (lf 12416516248)) (node (lf 14698569883) (lf 1022401787740766228) (lf 14698569883) (lf 14698569883)) (node (lf 1720444884832141374) (lf 999883789738131478) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805772432) (lf 1035947767908483077) (lf 10805772432) (lf 10805772432)) (node (lf 4094042145) (lf 8855401027962940342330) (lf 4094042145) (lf 4094042145)) (node (lf 62129454243913) (lf 1022413883576811558) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359011) (lf 1153035864151556122) (lf 3359011) (lf 3359011)))) (node (node (node (lf 598041) (lf 3440987) (lf 1153029267886997542) (lf 598041)) (node (lf 97318390292645) (lf 7896125292435443646508) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 131949449314382) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958119) (lf 17181925598) (lf 1958119) (lf 1958119))) (node (node (lf 14026940557) (lf 3506559) (lf 1153040264479834172) (lf 14026940557)) (node (lf 31339638579237) (lf 918833288083767348) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1135032458745413732) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1153024868229808142) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 918836587491065914) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 117655797940278) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401054597152) (lf 1022408384944848918) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304359002353) (lf 6936804516513626652694) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88255274414894044026257412) (lf 8926462048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5167947843) (lf 8855464078357723643962) (lf 5167947843) (lf 5167947843)) (node (lf 1080992019110461640) (lf 1022431476434206768) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309873) (lf 6789194540624220913696) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3277117) (lf 8560136014899087638560) (lf 286731)) (node (lf 1384489) (lf 1135033558256893957) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 8855401037858544992332) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 140752723574840) (lf 1941731) (lf 1941731))) (node (node (lf 1812045835) (lf 3457383) (lf 1153025970023153712) (lf 1812045835)) (node (lf 12819243151) (lf 8855419034664868462636) (lf 12819243151) (lf 12819243151)) (node (lf 12322785372643846045710) (lf 9298239994716249522262) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132506789224625) (lf 7969786150348663422988) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3556974613) (lf 1080958476085460999) (lf 1153035867104346182) (lf 3556974613)) (node (lf 134702591025301) (lf 98964100350004) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 1022420478901846028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164312) (lf 6789122476433113088020) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1319053) (lf 112158239719431) (lf 1319053) (lf 1319053)) (node (lf 139100906021037) (lf 126451891093558) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 1022431474957811738) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260681) (lf 1044957169407819798) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3375437) (lf 999917875270189088) (lf 1597579)) (node (lf 11879653541) (lf 6862999537914772619308) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 1026932873280389196) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 1044959920871243838) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797105876965343236) (lf 3359091) (lf 999902483717783608) (lf 9887797105876965343236)) (node (lf 3288703017) (lf 1135001672419835948) (lf 3288703017) (lf 3288703017)) (node (lf 101553901350691461164236816) (lf 1080983765390327898) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 7674521152677973508110) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 1035926877187244037) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 963872580610506806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311374549144) (lf 1022418280012775438) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675347516) (lf 1153025968144105492) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228046863) (lf 139646433083397) (lf 4228046863) (lf 4228046863)) (node (lf 8523341883) (lf 9371864826031473524794) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 1044959918857977888) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162391) (lf 7010591495007622332442) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3490133) (lf 7969876235535350530084) (lf 188423)) (node (lf 12550758539) (lf 94566053494828) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 119854821228622) (lf 6107521035) (lf 6107521035)) (node (lf 15906480301) (lf 1022435876628267088) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 3375485) (lf 1153049060304551992) (lf 2214731789)) (node (lf 3691405347) (lf 7896044232040197341236) (lf 3691405347) (lf 3691405347)) (node (lf 14430134419) (lf 1135039055815114848) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 1153011674090078222) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 9060483126) (lf 12416458905) (lf 12416458905)) (node (lf 34638576115739) (lf 1144026463994478646) (lf 34638576115739) (lf 34638576115739)) (node (lf 16980336845) (lf 1022418280415428628) (lf 16980336845) (lf 16980336845)) (node (lf 141304358953183) (lf 6936696430122569564182) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 11476967587) (lf 119854821228549) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969645944864) (lf 8412697184591615311930) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 62129454227529) (lf 1022424878693253158) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 1153049058291286042) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253511) (lf 3318163) (lf 1153035864956862502) (lf 1253511)) (node (lf 130304007577765) (lf 8855355984270085161004) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124496039062568972) (lf 139646433427534) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992464) (lf 5903624713299868942348) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 126452897726469) (lf 1153029269497610302) (lf 1204243)) (node (lf 33538930286613) (lf 1026919677798498356) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713788950) (lf 1135033558257041510) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 1153025967741452302) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868939) (lf 1135009369739460666) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548349) (lf 1035947767908483126) (lf 1548349) (lf 1548349)) (node (lf 1585320401054597152) (lf 1022424877619511318) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304291885296) (lf 1153022669743390742) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 125906229436579) (lf 139646433230853) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 1035930176930496570) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110232232) (lf 140752723509296) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3473717) (lf 7969786161343779700768) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3440961) (lf 7674701306558673305632) (lf 548899)) (node (lf 7046766631) (lf 131950456012912) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575462789254) (lf 8855419052257054507084) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958115) (lf 1022431477239513148) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 3342697) (lf 7969930285327948841008) (lf 9597722763)) (node (lf 11476983951) (lf 1026915279752134700) (lf 11476983951) (lf 11476983951)) (node (lf 62127843434573) (lf 1026940568519573594) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 7231952416195958210572) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 810731505810817156) (lf 1135001673023848492) (lf 140752388145222) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 8855464075059188760628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901719) (lf 1022431474018287628) (lf 8120901719) (lf 8120901719)) (node (lf 13872496543862660726840) (lf 1153009475469443092) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1548437) (lf 1144026463994478599) (lf 1548437) (lf 1548437)) (node (lf 16980091061) (lf 1144046255204073526) (lf 16980091061) (lf 16980091061)) (node (lf 134705543946405) (lf 1022408385615937568) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195149) (lf 6789122479731647971354) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 140752387833888) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 8043591158634331406380) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 9371981929517390020684) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 1022425980218163268) (lf 8389501005) (lf 8389501005))) (node (node (lf 11610988683) (lf 3506547) (lf 7305766438277950718008) (lf 11610988683)) (node (lf 7583703057) (lf 918833285130797108) (lf 7583703057) (lf 7583703057)) (node (lf 114912656949392) (lf 1144034160576233562) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007267) (lf 5903651735997144842254) (lf 2007267) (lf 2007267))) (node (node (lf 3825410069) (lf 98964972961844) (lf 3825410069) (lf 3825410069)) (node (lf 8120639543) (lf 1080966172666970166) (lf 8120639543) (lf 8120639543)) (node (lf 1558312547387064346) (lf 1022425976594284558) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1711436585663037500) (lf 999917874464882708) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1318945) (lf 117656804655190) (lf 1318945) (lf 1318945)) (node (lf 4228358201) (lf 1035930175722340410) (lf 4228358201) (lf 4228358201)) (node (lf 8781695141208057757862) (lf 1022418281489170468) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326231) (lf 999902481704517658) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3424599) (lf 1153049058962374692) (lf 1237127)) (node (lf 33538124898317) (lf 7896044227642150830124) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698504387) (lf 8053850190) (lf 14698504387) (lf 14698504387)) (node (lf 7584211023) (lf 122060287008856) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 3473789) (lf 7969876248729490063420) (lf 5436088337)) (node (lf 12550840499) (lf 837768494790950964) (lf 12550840499) (lf 12550840499)) (node (lf 5973368901) (lf 1144052852273938528) (lf 5973368901) (lf 5973368901)) (node (lf 991349) (lf 7010555459613533536270) (lf 991349) (lf 991349))) (node (node (lf 6107127827) (lf 126452897726518) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 126450682937398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16913219788) (lf 1022425976996937748) (lf 16913219788) (lf 16913219788)) (node (lf 141304358756543) (lf 999887088273063958) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 1144034161180262490) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 9298140900131284402234) (lf 4765294659) (lf 4765294659)) (node (lf 108807456308923179341512744) (lf 1044959919260631078) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309863) (lf 7010501426313609642016) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253509) (lf 3473761) (lf 7010591507102250238000) (lf 1253509)) (node (lf 6936768500368374268044) (lf 963864884029276204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980293) (lf 981902374564741206) (lf 13758980293) (lf 13758980293)) (node (lf 13577312604388730732592) (lf 1153003977374351372) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 837764097616855084) (lf 999913479236878398) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1144013269854961716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 1144046255204139120) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147447) (lf 999913476015652878) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684894363) (lf 112155421147141) (lf 12684894363) (lf 12684894363)) (node (lf 33539064504365) (lf 1144034160575987766) (lf 33539064504365) (lf 33539064504365)) (node (lf 811075) (lf 138003608682518) (lf 811075) (lf 811075)) (node (lf 3195139) (lf 7674701301061115166742) (lf 3195139) (lf 3195139))) (node (node (lf 8412490009117514285188) (lf 1035953265466703877) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 9372026955618059157562) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 1022420481854636088) (lf 893003) (lf 893003)) (node (lf 3424567) (lf 7010591498306157215776) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1153025968949411872) (lf 1335429)) (node (lf 3825606697) (lf 138546787581957) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 1026932871938179148) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 1044959920737026108) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 3506539) (lf 1153040263674527792) (lf 11476787339)) (node (lf 16040583311) (lf 1135001672419639340) (lf 16040583311) (lf 16040583311)) (node (lf 62127843418185) (lf 1135026961187078234) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 7969876222341210996748) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 1144008872412823596) (lf 1044957173300133968) (lf 84023517546404981246148614)) (node (lf 34638441930803) (lf 1035926878395613236) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510288921) (lf 140752723214348) (lf 6510288921) (lf 6510288921)) (node (lf 1007707) (lf 7231952420594004721684) (lf 1007707) (lf 1007707))) (node (node (lf 2214813711) (lf 9060483150) (lf 2214813711) (lf 2214813711)) (node (lf 4228341815) (lf 918836583800078394) (lf 4228341815) (lf 4228341815)) (node (lf 9003074083391570215076) (lf 1130506871300915232) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 7969714100451206758426) (lf 3326221) (lf 3326221)))) (node (node (node (lf 303109) (lf 3211601) (lf 1153018272636338212) (lf 303109)) (node (lf 3959775267) (lf 810742498980167724) (lf 3959775267) (lf 3959775267)) (node (lf 14564335817) (lf 1135019264605880396) (lf 14564335817) (lf 14564335817)) (node (lf 16980517101) (lf 1044959921273897028) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 3408249) (lf 7969876246530466807864) (lf 1171471)) (node (lf 16174686381) (lf 98962489393204) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 125352379449440) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 999883789201260558) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 102263507337270) (lf 5973155865) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 112155421147190) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14967070931) (lf 1044959917650018318) (lf 14967070931) (lf 14967070931)) (node (lf 9445872513900345131196) (lf 6789095455934860443670) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830161) (lf 119855693693018) (lf 6509830161) (lf 6509830161)) (node (lf 4228325409) (lf 1144016568389845050) (lf 4228325409) (lf 4228325409)) (node (lf 62129454243941) (lf 1022435873675477028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408159) (lf 999903581216161818) (lf 3408159) (lf 3408159)))) (node (node (node (lf 335879) (lf 3277145) (lf 8560118003799113007142) (lf 335879)) (node (lf 33538124849165) (lf 837764096744439852) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 125352379449422) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 140752723837016) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 3383707) (lf 7969930291925018607676) (lf 11879456911)) (node (lf 12550824083) (lf 8043699249423435006004) (lf 12550824083) (lf 12550824083)) (node (lf 1531287650886631492) (lf 9371981942711529554020) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 8389566517) (lf 7305739393590442262542) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738707987) (lf 8926462006) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559963) (lf 139646433083446) (lf 105016045559963) (lf 105016045559963)) (node (lf 17047478490) (lf 1044959918052671508) (lf 17047478490) (lf 17047478490)) (node (lf 9445881521099734106302) (lf 1153012774138593302) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894341157) (lf 126450683084805) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 1080966172667281466) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404901) (lf 1022420481317765168) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457325) (lf 6936723457217891975200) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384593) (lf 3375461) (lf 8560118009296671146032) (lf 1384593)) (node (lf 8707709974640019669132) (lf 1135001672419491884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 1035945568885276758) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 6789122472035066576908) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 94567060324396) (lf 140752388079678) (lf 10403111059)) (node (lf 101716973740197) (lf 8412697181293080428596) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 1022398488668962828) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 1044957168870948878) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269909) (lf 112159112298572) (lf 1269909) (lf 1269909)) (node (lf 8389107765) (lf 138546787385398) (lf 8389107765) (lf 8389107765)) (node (lf 1859779) (lf 1022407285701640218) (lf 1859779) (lf 1859779)) (node (lf 3449251) (lf 999906879482658838) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 1080989263955099748) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 963882476215320652) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 1022424879901212728) (lf 909387) (lf 909387)) (node (lf 3277113) (lf 999900283083882528) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 7674692299359418548256) (lf 155655)) (node (lf 15503532199) (lf 1080990363466727526) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 1135019264605536332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 972878682836893752) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 3539301) (lf 999902483180912688) (lf 7379454317793767374980)) (node (lf 12819243175) (lf 981879283209945132) (lf 12819243175) (lf 12819243175)) (node (lf 44535523139599) (lf 1026938370838528086) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057660081) (lf 1153009474932572172) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 1026915279751708679) (lf 140752388128836) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 1026919677798645812) (lf 103916265447573) (lf 103916265447573)) (node (lf 8191327264458147414166) (lf 1022408384273760268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 7969669061156398088212) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684894357) (lf 1080976069815566412) (lf 12684894357) (lf 12684894357)) (node (lf 12685107381) (lf 1135032458745249846) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 1022421579353014298) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178761) (lf 1153035863883120662) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3227975) (lf 7969930276531855818784) (lf 1597575)) (node (lf 11879653543) (lf 139646433427463) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 1144026463994642508) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 1022431477373730878) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 3457393) (lf 7305757431078695960632) (lf 1155085)) (node (lf 1071961176731336846) (lf 9298194935630231552044) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553310987325458780586000) (lf 8855473103149164445786) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 5682272792713718054926) (lf 974899) (lf 974899))) (node (node (lf 117657878806662) (lf 981883683739484212) (lf 140753059430504) (lf 117657878806662)) (node (lf 93696104730989123407855654) (lf 9372080995515052818484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311374549144) (lf 1022407284896333838) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056379) (lf 999902481301864468) (lf 2056379) (lf 2056379))) (node (node (lf 1812127759) (lf 8926462030) (lf 1812127759) (lf 1812127759)) (node (lf 1040447) (lf 8855355991966666555450) (lf 1040447) (lf 1040447)) (node (lf 108203214782563297027211302) (lf 1022435873407041568) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195157) (lf 999895884634652698) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1613957) (lf 3391829) (lf 7969840206738331500580) (lf 1613957)) (node (lf 1532075) (lf 94564442882092) (lf 1532075) (lf 1532075)) (node (lf 5302231115) (lf 119853210615886) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 1044959921408114758) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731791) (lf 3539321) (lf 999917876880801848) (lf 2214731791)) (node (lf 3959857203) (lf 1144013269854765108) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1135033558256894048) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7969714093854136991758) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 119855693643830) (lf 10805780629) (lf 10805780629)) (node (lf 101716906541208) (lf 1080976068271767606) (lf 101716906541208) (lf 101716906541208)) (node (lf 14698504347) (lf 1022405086275698708) (lf 14698504347) (lf 14698504347)) (node (lf 1720444884832075838) (lf 1153006177068728342) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 2617548835) (lf 1035947770123173978) (lf 2617548835) (lf 2617548835)) (node (lf 3825606689) (lf 963872582892437562) (lf 3825606689) (lf 3825606689)) (node (lf 66527500755017) (lf 1022418281623388198) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178789) (lf 1153040262198132762) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598057) (lf 3473755) (lf 999907980068044838) (lf 598057)) (node (lf 95119232770189) (lf 8043699245025388494892) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 1135039055815114830) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2089199) (lf 140753059471464) (lf 2089199) (lf 2089199))) (node (node (lf 11879587985) (lf 3539327) (lf 140752388063292) (lf 11879587985)) (node (lf 33538661834773) (lf 9298077846437966217268) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587159) (lf 1144039658134372452) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549813) (lf 7674701296663068655630) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698111115) (lf 102263641718842) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 1144031961552699446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556769312) (lf 1022413882503069718) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304291885296) (lf 7010591492808599076886) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 88255274414894044227608580) (lf 9060679776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6778560579) (lf 1026922977675739194) (lf 6778560579) (lf 6778560579)) (node (lf 1080992019110461608) (lf 1022435874480783408) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3375413) (lf 6936768493214165762080) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 1153024869437767712) (lf 548875)) (node (lf 2751782949) (lf 1144040757645852677) (lf 2751782949) (lf 2751782949)) (node (lf 963880284776317062) (lf 963882478497087564) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056429) (lf 140749837393976) (lf 2056429) (lf 2056429))) (node (node (lf 5033271307) (lf 3228009) (lf 7969876242132420296752) (lf 5033271307)) (node (lf 16040583345) (lf 981879284820557868) (lf 16040583345) (lf 16040583345)) (node (lf 12322920481182758551566) (lf 1135024762164019286) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419117745) (lf 1153018271025725452) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10182836929063844724740) (lf 94566926450732) (lf 999917877820325958) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 1135006070466150452) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 1022421578413490188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 7010483405318030360596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1548449) (lf 112159246712908) (lf 1548449) (lf 1548449)) (node (lf 16980091067) (lf 1144040757645852726) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132901) (lf 1022435873004388378) (lf 130307766132901) (lf 130307766132901)) (node (lf 3293449) (lf 140752387751958) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3391821) (lf 8560262115688654241824) (lf 1335443)) (node (lf 12416524453) (lf 7527082324569524437036) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 8855473095452583051340) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 140750239850558) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 8560136028093227171896) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 1144008871808794668) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579145) (lf 9298239996915272777818) (lf 132505178579145) (lf 132505178579145)) (node (lf 111830139851395718072385586) (lf 7969669057857863204878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410071) (lf 1035926879268028468) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 981886979388424246) (lf 1515577) (lf 1515577)) (node (lf 14564262040) (lf 1022420479036063758) (lf 14564262040) (lf 14564262040)) (node (lf 1711436586065756220) (lf 999906879348441108) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1288063580436119574) (lf 139646433083399) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 8523341879) (lf 981886979388588090) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 140752723378208) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211543) (lf 7969822186842263846938) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3539285) (lf 1153030367264423972) (lf 319495)) (node (lf 1417261) (lf 1135001672419295276) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 1135026961187029070) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 124809469624400) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 3391869) (lf 7674701321951836094524) (lf 3288473613)) (node (lf 3691405331) (lf 8043618184630142189620) (lf 3691405331) (lf 3691405331)) (node (lf 14698569923) (lf 1144046255204073568) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 999890386271125518) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 125353251864630) (lf 14563942553) (lf 14563942553)) (node (lf 32439015923739) (lf 119852807864374) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794253) (lf 1022420479438716948) (lf 1794253) (lf 1794253)) (node (lf 141304358953151) (lf 7010483406417541988374) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013838499) (lf 119855693889626) (lf 12013838499) (lf 12013838499)) (node (lf 1441185969377509408) (lf 8486484160886587736122) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 66527500738633) (lf 1022425978204897318) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309861) (lf 6493992592248802672672) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384583) (lf 3375457) (lf 140752387883046) (lf 1384583)) (node (lf 103915728511117) (lf 918828890037256236) (lf 103915728511117) (lf 103915728511117)) (node (lf 12249124497688531337228) (lf 1144052852273938510) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510992432) (lf 7231790286609372577804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 810742499852582956) (lf 999907981678657598) (lf 1543675923)) (node (lf 31339638464533) (lf 1035926877187457076) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 1144040757646000230) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523817079) (lf 1153029266276384782) (lf 8523817079) (lf 8523817079))) (node (node (lf 981886983751221386) (lf 1144016568389681157) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094124085) (lf 1080983764853276726) (lf 4094124085) (lf 4094124085)) (node (lf 1859683) (lf 1022431474689376278) (lf 1859683) (lf 1859683)) (node (lf 17249059056) (lf 7010609507207108591638) (lf 17249059056) (lf 17249059056))) (node (node (lf 99517413531813) (lf 139646903238752) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 9298194943326812946490) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080992018976014504) (lf 140749300523056) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3522869) (lf 999895885037305888) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 7969849211738563002400) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1135039055815114757) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575395639430) (lf 981896877006602316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958091) (lf 972880880249536572) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 3359083) (lf 999913478297354288) (lf 10403029131)) (node (lf 12819193999) (lf 1035922479141093420) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412361) (lf 1035947767908532314) (lf 53331750412361) (lf 53331750412361)) (node (lf 9445818464107209818288) (lf 7969840193544191967244) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1237015) (lf 1135001672419213319) (lf 1153049061244076102) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1026919679140855860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 1022435872064864268) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496542763149099064) (lf 7231862348601457147924) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1548429) (lf 1144026464598868044) (lf 1548429) (lf 1548429)) (node (lf 16980091053) (lf 138546787582006) (lf 16980091053) (lf 16980091053)) (node (lf 9003074085041039229124) (lf 1022413883174158368) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 7010483408616565243930) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3359055) (lf 1153049058693939232) (lf 1089541)) (node (lf 15637881001) (lf 810742497369554988) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 1080976068808933452) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 1022431477776384068) (lf 8389500973) (lf 8389500973))) (node (node (lf 11611021453) (lf 3539315) (lf 7674701319752812838968) (lf 11611021453)) (node (lf 11216124826914660876304) (lf 98961281433652) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 131955422757008) (lf 9372081016405773746266) (lf 131955422757008) (lf 131955422757008)) (node (lf 2007251) (lf 7010456380421731205134) (lf 2007251) (lf 2007251))) (node (node (lf 5972893717) (lf 98964099989511) (lf 5972893717) (lf 5972893717)) (node (lf 8120639541) (lf 102262634922038) (lf 8120639541) (lf 8120639541)) (node (lf 1558312547386998810) (lf 1022431474152505358) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17249050869) (lf 1153040261795479572) (lf 17249050869) (lf 17249050869))) (node (node (lf 270361) (lf 1026938371845161046) (lf 270361) (lf 270361)) (node (lf 4228358193) (lf 1080966172667134010) (lf 4228358193) (lf 4228358193)) (node (lf 9076843046387410583718) (lf 1022420480512458788) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162395) (lf 1153024869035114522) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1368199) (lf 3473751) (lf 6789194543922755797030) (lf 1368199)) (node (lf 33538393350181) (lf 8043618180232095678508) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 138546787385422) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 124809469689944) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436219409) (lf 3506557) (lf 999906882032795708) (lf 5436219409)) (node (lf 12148170915) (lf 9297996781644673400884) (lf 12148170915) (lf 12148170915)) (node (lf 5973368853) (lf 8855473108646722584676) (lf 5973368853) (lf 5973368853)) (node (lf 8121131061) (lf 999895883829346318) (lf 8121131061) (lf 8121131061))) (node (node (lf 3959644171) (lf 131948911968261) (lf 3959644171) (lf 3959644171)) (node (lf 94905178115550791936065562) (lf 131948912164918) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202699612375) (lf 1022431474555158548) (lf 140202699612375) (lf 140202699612375)) (node (lf 140204310257855) (lf 1153009475603660822) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 29140078338083) (lf 125351037239301) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 9371927876426256826426) (lf 13356277955) (lf 13356277955)) (node (lf 108807751456828358694338600) (lf 140752723427366) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457321) (lf 7969732118148251156512) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1384581) (lf 3490145) (lf 7674674293757002055728) (lf 1384581)) (node (lf 8707709976289488486564) (lf 94564443078700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 9298140915524447191126) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363561) (lf 7010456379322219577356) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403094675) (lf 837764092583575559) (lf 1153035866567475262) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 963869282746941492) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976631495) (lf 9372081028500401651824) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800679) (lf 1153035863346249742) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319067) (lf 112155421147143) (lf 1319067) (lf 1319067)) (node (lf 68723570860085) (lf 125351037239350) (lf 68723570860085) (lf 68723570860085)) (node (lf 811043) (lf 1044959918186889238) (lf 811043) (lf 811043)) (node (lf 3227907) (lf 7969849206241004863510) (lf 3227907) (lf 3227907))) (node (node (lf 8412526037914533249156) (lf 1035953267547095140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 1135009369001230394) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892971) (lf 846777893270290488) (lf 892971) (lf 892971)) (node (lf 3506487) (lf 7305739403486046912544) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1153029267484344352) (lf 1597573)) (node (lf 7046832169) (lf 138547391594616) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 1035940071327137868) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 140750105632828) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 3285391) (lf 140752387964976) (lf 13624270987)) (node (lf 855780697633505422) (lf 1144008871808598060) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192781) (lf 1144034160576036954) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 1153035863212032012) (lf 958547) (lf 958547))) (node (node (lf 118207768879251) (lf 98964972421172) (lf 140752388227152) (lf 118207768879251)) (node (lf 34638441930791) (lf 1080962874669400116) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901705) (lf 1022398488803180558) (lf 8120901705) (lf 8120901705)) (node (lf 1007675) (lf 7969822183543728963604) (lf 1007675) (lf 1007675))) (node (node (lf 4228128795) (lf 126450682937349) (lf 4228128795) (lf 4228128795)) (node (lf 516155) (lf 8043699252721969889338) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1022421579755667488) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 999887088541499418) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3244369) (lf 6936804524210208047140) (lf 565253)) (node (lf 1417387) (lf 9297969755648862617644) (lf 1417387) (lf 1417387)) (node (lf 15638077641) (lf 1144026463994839116) (lf 15638077641) (lf 15638077641)) (node (lf 16175177933) (lf 140752723673156) (lf 16175177933) (lf 16175177933))) (node (node (lf 9961593089371192508422) (lf 3424633) (lf 1153029269094957112) (lf 9961593089371192508422)) (node (lf 132503030833297) (lf 1026919677798301748) (lf 132503030833297) (lf 132503030833297)) (node (lf 712787) (lf 1135032458745249888) (lf 712787) (lf 712787)) (node (lf 2023603) (lf 1153006176531857422) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 112159112134710) (lf 10268893333) (lf 10268893333)) (node (lf 12416614568) (lf 963882476215304246) (lf 12416614568) (lf 12416614568)) (node (lf 14967070923) (lf 140752723230734) (lf 14967070923) (lf 14967070923)) (node (lf 2089087) (lf 7010456384819777716246) (lf 2089087) (lf 2089087))) (node (node (lf 794657) (lf 119855827910746) (lf 794657) (lf 794657)) (node (lf 4228259873) (lf 8043744288718243676218) (lf 4228259873) (lf 4228259873)) (node (lf 66527500755045) (lf 124809469263908) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440927) (lf 1153025968546758682) (lf 3440927) (lf 3440927)))) (node (node (node (lf 204817) (lf 3342681) (lf 1153022670817132582) (lf 204817)) (node (lf 90673421238059478307651620) (lf 9297996777246626889772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 1144039658134208590) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114734831) (lf 140751984877656) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 3408255) (lf 999913479102660668) (lf 14026940559)) (node (lf 837768498751226002) (lf 918833286473154612) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1531287650886631444) (lf 1080989262948466788) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 958565) (lf 999900281875922958) (lf 958565) (lf 958565))) (node (node (lf 50031738707979) (lf 138547391594550) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911276699) (lf 117654187327542) (lf 105015911276699) (lf 105015911276699)) (node (lf 17047478486) (lf 140752723279892) (lf 17047478486) (lf 17047478486)) (node (lf 9445881521099733975230) (lf 6936768487716607623190) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88253503491431971867082756) (lf 126452897726560) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 102262635233338) (lf 14161600707) (lf 14161600707)) (node (lf 128108608659657) (lf 1130506872374657072) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522861) (lf 7010510433512864399392) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646737) (lf 3391845) (lf 1153022671488221232) (lf 1646737)) (node (lf 8707709976289488437388) (lf 1144008871808450604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513101) (lf 1080981565830070358) (lf 15906513101) (lf 15906513101)) (node (lf 141303419347177) (lf 6936696424625011425292) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 981879282806915077) (lf 1153049060707205182) (lf 12013723795)) (node (lf 101716973740181) (lf 8855419039062914973748) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 1022399588180606988) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798647) (lf 140752387686414) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684845197) (lf 112159246516300) (lf 12684845197) (lf 12684845197)) (node (lf 8389107757) (lf 139646433230902) (lf 8389107757) (lf 8389107757)) (node (lf 1859747) (lf 1022408385213284378) (lf 1859747) (lf 1859747)) (node (lf 3482023) (lf 999907978994302998) (lf 3482023) (lf 3482023))) (node (node (lf 10846928731713944436742) (lf 125353252028516) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 56630151028807) (lf 981896874993238092) (lf 56630151028807) (lf 56630151028807)) (node (lf 909355) (lf 1022425979412856888) (lf 909355) (lf 909355)) (node (lf 3359035) (lf 1153022670414479392) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286727) (lf 3522875) (lf 7969840204539308245024) (lf 286727)) (node (lf 15503515811) (lf 126451891093509) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 1144026463994495052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 1044959920468590648) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1138699) (lf 3359079) (lf 1153024870511509552) (lf 1138699)) (node (lf 11879637135) (lf 8412697176895033917484) (lf 11879637135) (lf 11879637135)) (node (lf 44535523106831) (lf 1035945570093285462) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419314385) (lf 7969732107153134878732) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 1035922479140667397) (lf 1153049061109858372) (lf 1220629)) (node (lf 101716973625493) (lf 1035926877187604532) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 1022413881831981068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295513) (lf 5903651739295679725588) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319061) (lf 112158239719429) (lf 1319061) (lf 1319061)) (node (lf 139100906021045) (lf 1144039658134208566) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 1022424877887946778) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211529) (lf 999917874599100438) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3293511) (lf 999913477223612448) (lf 1204363)) (node (lf 12416524455) (lf 139647037456504) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 8486529206778466173004) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 1022435875420307518) (lf 8389533805) (lf 8389533805))) (node (node (lf 42334217674763) (lf 3482023) (lf 7674692312553558081592) (lf 42334217674763)) (node (lf 1071961176328683662) (lf 1080958476622889004) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 101553901283135817486237712) (lf 1035947769116541018) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 5903633721598635327502) (lf 811091) (lf 811091))) (node (node (lf 1253401) (lf 981883683873701940) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 918836583665713206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564376728) (lf 1022408384407977998) (lf 14564376728) (lf 14564376728)) (node (lf 2072701) (lf 1153024868632461332) (lf 2072701) (lf 2072701))) (node (node (lf 4228079639) (lf 9060679758) (lf 4228079639) (lf 4228079639)) (node (lf 4228341815) (lf 918836586618650682) (lf 4228341815) (lf 4228341815)) (node (lf 131407277777063) (lf 124809469231136) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227925) (lf 1153018271965249562) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1153024869706203172) (lf 1105927)) (node (lf 1400971) (lf 1026915279751790636) (lf 1400971) (lf 1400971)) (node (lf 6107537483) (lf 1035947767908483150) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 140752723689542) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473615) (lf 3187075) (lf 1153040264211398712) (lf 3288473615)) (node (lf 3557187619) (lf 7527109350565335220276) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 1144040757645852768) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 999887087736193038) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 6442893317) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 112158239719478) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 1022407285298987028) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529086) (lf 6493974572352735019030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87650737709102135901454371) (lf 1080983766262743130) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1441185969646010416) (lf 9298122885732774887482) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66527500754985) (lf 1022420480646676518) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 1044957169676255258) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760605869320014184452) (lf 3490139) (lf 1153030367398641702) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 918828888426643500) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 1144046255204073550) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1974385) (lf 140754334580840) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 9060139013) (lf 1153049060572987452) (lf 14027071633)) (node (lf 29140480991253) (lf 9371864822732938641460) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 1080990362460094566) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 7969849201842958352398) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698373275) (lf 102261024309253) (lf 14698373275) (lf 14698373275)) (node (lf 9224218816401005428890) (lf 119853210615862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520556703776) (lf 1022418280549646358) (lf 193520556703776) (lf 193520556703776)) (node (lf 141304291885296) (lf 7969822184643240591382) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 99517413499043) (lf 138547391594592) (lf 99517413499043) (lf 99517413499043)) (node (lf 6778593349) (lf 9298185936127558189114) (lf 6778593349) (lf 6778593349)) (node (lf 8855486620552901755048) (lf 1044959919931719728) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391797) (lf 7010555469509138186272) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 7231979448788838760480) (lf 286739)) (node (lf 3288670247) (lf 1144040758250029158) (lf 3288670247) (lf 3288670247)) (node (lf 1035937878814244998) (lf 981896875395989580) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941707) (lf 1022421581634715708) (lf 1941707) (lf 1941707))) (node (node (lf 1812062219) (lf 3260777) (lf 1153029268558086192) (lf 1812062219)) (node (lf 16040468623) (lf 9298140892434703007788) (lf 16040468623) (lf 16040468623)) (node (lf 1712209) (lf 1144031961552978006) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 6936804511016068513804) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12147925139) (lf 94566053412871) (lf 1153040265150922822) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 1144013269855109172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1022424876948422668) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 7969714097152671875092) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12684796045) (lf 1135019264605519879) (lf 12684796045) (lf 12684796045)) (node (lf 12685058221) (lf 131949449314358) (lf 12685058221) (lf 12685058221)) (node (lf 134705812644005) (lf 138003608715290) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326217) (lf 1153049058022850582) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3440973) (lf 1153040262600785952) (lf 1597587)) (node (lf 15637749925) (lf 810742496161595436) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 1035940072535146572) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 140752723623998) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797121270128132100) (lf 3424627) (lf 1153024871048380472) (lf 9887797121270128132100)) (node (lf 7583703085) (lf 9372080991117006307372) (lf 7583703085) (lf 7583703085)) (node (lf 132505178579089) (lf 9372026973210245202010) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023669) (lf 999881590177972238) (lf 2023669) (lf 2023669))) (node (node (lf 5972893719) (lf 1080962875541815348) (lf 5972893719) (lf 5972893719)) (node (lf 3825655861) (lf 102261024309302) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 1022421578547707918) (lf 1794139) (lf 1794139)) (node (lf 1711436586065690684) (lf 1153030366190682132) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1288063580436119566) (lf 139647037456462) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 17114325179) (lf 102261024473146) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394310) (lf 1022408385884373028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277079) (lf 999900282681229338) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3359063) (lf 1153035864822644772) (lf 581639)) (node (lf 33538124898341) (lf 7527109346167288709164) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698520779) (lf 1144034160575987790) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 1044959922079203408) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 3416479) (lf 7969849227131725791292) (lf 5435957261)) (node (lf 3959840803) (lf 837768493180338228) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 138546787582048) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 1153012773601722382) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 126450682740741) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 6443089974) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2072795) (lf 1022421578950361108) (lf 2072795) (lf 2072795)) (node (lf 141304358887647) (lf 7674566193072293806102) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12013854883) (lf 119854821228551) (lf 12013854883) (lf 12013854883)) (node (lf 1441184869865881632) (lf 8855419042361449857082) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 66527500738601) (lf 1022431475763118118) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162407) (lf 6789140497428692369440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646727) (lf 3408225) (lf 1153049059096592422) (lf 1646727)) (node (lf 103915460010125) (lf 9298077842039919706156) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 981902372954128470) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 1153002877862707212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 94566925910060) (lf 1153030369009254462) (lf 1812111379)) (node (lf 33538661720085) (lf 1080962874132250676) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881943) (lf 9372081023002843512934) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 999907978457432078) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805797013) (lf 1144016568389681159) (lf 10805797013) (lf 10805797013)) (node (lf 4094124077) (lf 119854821228598) (lf 4094124077) (lf 4094124077)) (node (lf 827491) (lf 1022435872735952918) (lf 827491) (lf 827491)) (node (lf 17249042672) (lf 999902481436082198) (lf 17249042672) (lf 17249042672))) (node (node (lf 125906229502117) (lf 139646433230855) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 1080966173204283450) (lf 125907840344261) (lf 125907840344261)) (node (lf 909421) (lf 140754334122032) (lf 909421) (lf 909421)) (node (lf 3359031) (lf 1153018272367902752) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 999903581618815008) (lf 1138821)) (node (lf 3825541157) (lf 1135039055815114759) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 9298140910026889052236) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 1022435875286089788) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 3391851) (lf 1153035865627951152) (lf 13624254603)) (node (lf 12819161231) (lf 1080958476085887020) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192783) (lf 1080983764853325914) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464106941382832) (lf 1153024868095590412) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3691192343) (lf 1144008871808172037) (lf 999917878491414608) (lf 3691192343)) (node (lf 9002857884217955877012) (lf 9371972909123995729972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 124809469067276) (lf 6510288969) (lf 6510288969)) (node (lf 1024123) (lf 1153018271562596372) (lf 1024123) (lf 1024123))) (node (node (lf 846764701211852940) (lf 117656804573262) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1135011022429913260) (lf 139646433427510) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229092) (lf 1022418281220735008) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 7231844337501482516506) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3440975) (lf 1153012775078117412) (lf 106501)) (node (lf 1400875) (lf 8486313016404165951532) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 9298239989218691383372) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 1022435875822960708) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758734477) (lf 3252619) (lf 7969849224932702535736) (lf 13758734477)) (node (lf 11879686313) (lf 963869282075590708) (lf 11879686313) (lf 11879686313)) (node (lf 131955422724240) (lf 1035953265466703968) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007219) (lf 7674539167076483022862) (lf 2007219) (lf 2007219))) (node (node (lf 3825475609) (lf 98965107179572) (lf 3825475609) (lf 3825475609)) (node (lf 8120639529) (lf 1135009369000722486) (lf 8120639529) (lf 8120639529)) (node (lf 12765696388194831515674) (lf 1022435872199081998) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249050861) (lf 140752387735572) (lf 17249050861) (lf 17249050861))) (node (node (lf 6509830169) (lf 1035945571099918422) (lf 6509830169) (lf 6509830169)) (node (lf 4228358177) (lf 102262635085882) (lf 4228358177) (lf 4228358177)) (node (lf 9076870067985174806694) (lf 1022424878559035428) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277083) (lf 7674701303260138422298) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3490135) (lf 8560081975002093977638) (lf 1630343)) (node (lf 26941055082509) (lf 837764095133827116) (lf 26941055082509) (lf 26941055082509)) (node (lf 981896882577490058) (lf 139646433230926) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449927759) (lf 1044959922616074328) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956877) (lf 3539325) (lf 1153029269363392572) (lf 9731956877)) (node (lf 12148170899) (lf 9371783757939645825076) (lf 12148170899) (lf 12148170899)) (node (lf 5570600981) (lf 1035953266674679908) (lf 5570600981) (lf 5570600981)) (node (lf 8389566565) (lf 1153018271159943182) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107127819) (lf 131950321729590) (lf 6107127819) (lf 6107127819)) (node (lf 94905178124557991190806554) (lf 8053702710) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967062742) (lf 1022435872601735188) (lf 14967062742) (lf 14967062742)) (node (lf 140203773386943) (lf 999889287296352278) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 55528357404707) (lf 125351037239303) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624713411) (lf 1026922976333529146) (lf 13624713411) (lf 13624713411)) (node (lf 108807751488355205487591464) (lf 140754334040102) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375405) (lf 1153011675298037792) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3514795) (lf 7969822198936891752496) (lf 1646725)) (node (lf 8707655931444491223180) (lf 1080958476085739564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980237) (lf 9371927891819419615318) (lf 13758980237) (lf 13758980237)) (node (lf 132507192074417) (lf 999883789067042828) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013707411) (lf 918828890909671468) (lf 999917877283455038) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 963869284357554228) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 1144052852273938552) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 999917874062229518) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094669) (lf 112159246368844) (lf 10403094669) (lf 10403094669)) (node (lf 68723570860077) (lf 131948912312374) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876195) (lf 140752723296278) (lf 1876195) (lf 1876195)) (node (lf 3293443) (lf 999903580947726358) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113556504708) (lf 1035953267681312868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 1144016568390189114) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909411) (lf 855785090914435128) (lf 909411) (lf 909411)) (node (lf 3522871) (lf 7674674284960909033504) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 7674737335355692335136) (lf 1138823)) (node (lf 7046897705) (lf 138546787581959) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 1080976068271931468) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 140752723607612) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 3375473) (lf 1153049059767681072) (lf 11476885643)) (node (lf 1071961176731369638) (lf 8855464070661142249516) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750395921) (lf 8855464095949909688410) (lf 53331750395921) (lf 53331750395921)) (node (lf 958515) (lf 1153040261258608652) (lf 958515) (lf 958515))) (node (node (lf 83573018345606) (lf 837768495663366196) (lf 1153049061915164752) (lf 83573018345606)) (node (lf 31339772698647) (lf 9298239976024551850036) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901657) (lf 1022399588314824718) (lf 8120901657) (lf 8120901657)) (node (lf 2072827) (lf 1153022669609173012) (lf 2072827) (lf 2072827))) (node (node (lf 2214780943) (lf 126452897726542) (lf 2214780943) (lf 2214780943)) (node (lf 8523341883) (lf 918836585008037946) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 1022424878290599968) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244303) (lf 1153009475872096282) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155205) (lf 3260753) (lf 7231952429390097743908) (lf 1155205)) (node (lf 11611234467) (lf 918828887084285996) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 9372081008709192351820) (lf 15638143177) (lf 15638143177)) (node (lf 16175177901) (lf 1022431477910601798) (lf 16175177901) (lf 16175177901))) (node (node (lf 79174434898054) (lf 3449251) (lf 1153030368606601272) (lf 79174434898054)) (node (lf 1080961228892078224) (lf 1080962874132054068) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 745555) (lf 1144039658134208608) (lf 745555) (lf 745555)) (node (lf 2056419) (lf 6125039686479826386958) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 8926117942) (lf 10805780631) (lf 10805780631)) (node (lf 12416614552) (lf 981896874993221686) (lf 12416614552) (lf 12416614552)) (node (lf 14967070875) (lf 140754333843470) (lf 14967070875) (lf 14967070875)) (node (lf 1720444884832141422) (lf 7674539171474529533974) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6509830169) (lf 1026940570734198874) (lf 6509830169) (lf 6509830169)) (node (lf 4094107697) (lf 963872581281824826) (lf 4094107697) (lf 4094107697)) (node (lf 57731273498665) (lf 1044959919126413348) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490079) (lf 1153029267081691162) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335889) (lf 3359067) (lf 1153024869840420902) (lf 335889)) (node (lf 90673421184014633310388236) (lf 9371783753541599313964) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 126451891093582) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974511) (lf 127558584352872) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 3441023) (lf 1153035866433257532) (lf 10805715085)) (node (lf 1482805) (lf 8412634130898297126964) (lf 1482805) (lf 1482805)) (node (lf 1531287650483863572) (lf 9298240002412830916708) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 7852564533) (lf 1153022669206519822) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404369013426299748362) (lf 138547525812278) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015911211163) (lf 1026938369496236086) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 1022401787874983958) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445881521099197104318) (lf 999895884366217238) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274378863047984037892) (lf 131950321729632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 1135009369001033786) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404873) (lf 1022421580829409328) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211569) (lf 8560036935707285307424) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384601) (lf 3424613) (lf 7010609521500759752752) (lf 1384601)) (node (lf 11879669927) (lf 963864884700430380) (lf 11879669927) (lf 11879669927)) (node (lf 14027432077) (lf 117655798022230) (lf 14027432077) (lf 14027432077)) (node (lf 132507057856721) (lf 7010483400919983849484) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161207443) (lf 981879285692973100) (lf 1153030369411907652) (lf 14161207443)) (node (lf 103915996995749) (lf 981883682867068980) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653068439) (lf 1022401787203895308) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 1153049057485979662) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269901) (lf 1026932874152804428) (lf 1269901) (lf 1269901)) (node (lf 68723570810925) (lf 1035953265466703926) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 1022413882771505178) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 1153030366324899862) (lf 3514795) (lf 3514795))) (node (node (lf 10847144904496058220550) (lf 125353386246244) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630151012419) (lf 112156629123148) (lf 56630151012419) (lf 56630151012419)) (node (lf 811083) (lf 1022431476971077688) (lf 811083) (lf 811083)) (node (lf 3391803) (lf 7010609512704666730528) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p37033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7439f84b50a6111de467886082d324cc2b681c9044607c41c484771642189c3a3856d061e0724499822303e2221c1208651126e05a416d8ac10df2113457191ad15fe472e22a91eaa35b189c32891cb0e7d05a622187190e4a24dc4998367235a05a48e48afe82d302840b491eb88a600ca23bc56d061e0724499822303e219143a38887126e0e2c57891eb08ee0b6c3148ae3089b1144226803288ef24cc2b681c904460c3c0f882410e8e221c1c586450e4a110c328871915821be48f7836507320a143a0827911b2029423b878315c620ac2498468a3df110c38c81510a8a2bfc29a91ed8e7e12d625a8860a3d70904392836106ce0a140bf8278a3b71b2c8d8c0a107be040c019456d848a15b28d7c38b0c9209d22b6d1eb15c618a48ed8a3b0ca21c643a381fb0ada46bc443918d162a192459086d7236246b28d7c1fb0ada47ac571862915e2124c8ed8a3b0ca21c6430791ad11b21e0c44f88cb0cd619bc2dc82a904ea0dac1c591af164147ae8ed8a3b0c960e248de51e985b600ca8f3c8dd23cb1de443091e2a3b7476c57851e3889244da8f0c62b11b21e0c44f91a5855e19b22b6c6510ada15dc2bc8b1516361bd42dd91a4a35346a446f51df8d461cfa8eec57b0afa00ca8edc62b0ca20abc8d688d90f06227c33784971615476636c872aa35b46b439f51d78dee1cfa8eac8a7106146be8d7872aa3a719b48e8c8cd119e22828e7d12f113d4736325918ca397111c38c91c991ba1de443088d90f06232c394869d0a61471e32891c58e321d028e1c2af0cdd46d62bb86e30c82165a444c2450545221e2bb864523191d1e3328b231112182444382230e8e2c841128617236a18d43198a3b15c6470605b8276a36f468446c51b58c12184c443822904461d1c59091af0cca2c8c8d68717044a193430b874111b21e0c465872b06d609d41be8a3aa35f1b3436b859716291d1e3a38665164646b637c8ac08e8f1d1c8db488987462b023a3cac107461c644438223045246b458a856f0c9a07ec3a388df0ef62224102865f16362c748d785a2a35322fc4444887a36a221c57f82070cca2bc45918449235146968d285a2a35f16e42dd91ad162946a658d91af2351215644588a710a946fe3038865114e22628dec0b704f5221e4438663163546ce164834ea287050c08f4887910e1bf45604887a2862c842ce8571236a072432686130c1207ec32f8b1d237e2c548d985b90bd6168c21c88870b361e0c36691bca37f450c590865f163a189c2b891b5039219340fd85bb0dae168c443878310f6227c46585890c4e1c5c32686170c121cac336836b04aa0aa413a8a3aa367197c58e9143164246d40e486130c1246cc2cb51bd919646ee31391b98e2e1ca28d9d1b3236f199459151438ae246d40e4864d03f6450c2d185b9235a2c542dd91b6a35b184c30491aca287221c3c19143236f197c58e473f8e321cfa8a1c6670b3a184c30491b9236e2c542cb91430b3546de43d85710dba46da8dcc87b0ae21b343718b15236f16ec312858707d2152c57151b5926e467a8d9c6cd0dea1c6432686270e7e46c646c878311961ca28d7c77910c244da8d2c719234946a637a87190c9a46a28d6c6e30b2d46ae42f88db105546a646e873ea34f053c1a251a591121dec46f873ea347217c8d0c8db1195467e3318208a33b03cc089519b8cc645d23c5c89d0f150c661ea840e861f010c11181c903e903e618786b7063103de07c80f70d9546661698360a0431af43648502a03f407c810841b2049407e20e8427203d465e0208147010913ee2d5843309f546560e481f2a327404420f9018a3234634310872302d9463e112822304e9463639282410c41460e11e91829fbf083c10e8fde89f7015427d518b80aa089c04251898cca0ec28c3c23d0c964616227862089f70824018841089eb13ec27a86caa307198c150518180ae10cc042517fa06a19a4814517d84da0afa8bdc5790e421c04365517982de05cc18b47c791921f1a8bac22322e945de0a581c2a2eb01540e4820880030034001800100ce100c3c28821918e20828b9c7170ffa20143c1877f1196219c29985350d3a17cc39851718d5614da8b7c24104f605fc1b3516d8e3e1904371873aa2d71c6437c83ad0e8d17c62f8873111961e0c3fe88ab069e180435645f18be217d4356834f22d322bc45f8800913720cc303877f1135459e25e851109d1459646d87fca2c7454c2b0516191b621b225ac77911b912c6258807d0969133e2678548a2bf12442b351498ade1b7c3189148a2bb0cbc1e4515b85a60c5a8acc85f097e0fa43c1884309b5455e28885608b2b15dc2ca48198e321964224873f0d4614c23c0c781103145560ac8356a2a744bc4365151823206b28a7c6db0c6a0dfc395514d8e321d0c3a2869b0bde1caa8a5c8dd0fff233c3ff514983b6162a8a3c5190e1d45162488560a28710e42f551418e32217c43087830ef2232c46e87290bde1cfa89fc24106c9225e28c8564867f181c46e88cf112d0cf619f807f067944f636786330e5544ee16c8208a273145437886d5066a1c3a89bc71b226b12fc29851338e3605641a95131901e44be46d88d8a25b18d41be872ea2571be443387430efe238a267c4cd099e00ca894c3db0829449e22284010911179603c807f057d178e2f180830bc9) (ReplayFast.packedGroup 6 0x12a646c87fd03af1c643a086a5069d029e2458b2302d22b4c11c83772436234445f884711a6229c41888810c4624d449886d924b617ec2fb86510caa196458e863d0c722b8c58a83e908c6161c2c5846b019e10a410c81d7014e175c4468891116e21ac41e878d0eee12a4033851b09b613042618014a4b7232c46d87fd09162c8c0b48ad30e32496c35283ab069d496e46c848b164605a456992598e320e7c3a0448b89161cdc590448b96162bc4918848b15a61de490d51d991b6476292bc86f0ac949560a88350a4a71c74307860d0a92054490d835124a34594465524f9196492646d87fd10be0dc48b8521d8e3a0e6c8d951718e3a0e740ac883506a218148b8521b8e3a188c394872f0dae0ddc58a8645147547de38e91e982b214d2443c0e9097221d604182be906b0e74899448b961618441288aff15e21124307848b16421c5c43a87530c4618249188887106a14d2443c60f0c22122c59087170c4618340a8836506d61de43974835a3ee217a245cb0b04a22bfc38d8169164621d4392838d0916191c31d8ae3163a111c24e921d0ea60d940a885350f07217c0de878310da159a245c38d02d22c8c43a8725106a1d4c3a7848a906b15443bed21d15c51dee392873b0d6e0d82245c6210d8e0d82128c2510a9e2c82195c8cf10dd0946245921b23d22c2c57892310c46183c304871704a22c741958ae30c862c5436b87290ef323343bc886f24410cae0b48b2310ea155457b8af1161611143bd8783106a122489383fb16361c04195477b8e2e221a195c7170b6e16bc0fd85b90cd6227c45088a50f061de43be87ef106a2334439848d0e52159c0cf869b0d3e068c1958ac084a305a4591887516162bc491886230c121c5c2aa8af70c7e18f431c8a3b15c62c54222856f0dae1ca446588d111a61e0c3bd877d106a225443f88310912449c303846907f62c6c12887010b1216e42d75231892e124458e863d15c5486e0b48b2310ea155457b8af10e4a24dc2bc857b0d8e2c6c20a84011c8e1d4c29f8368a3d305a45918875126e24cc326c725075e19948f4448b90ea05a45918af116161c9449b89330bde17ec32686530cae2c7458d83af0af21c043ad848b23d318842a3845508a647a41b4448b8af21c5c31f863d0cfa1a0c51d8ae30b5e0a8c1be849107f602ec397848b1196486646d883482d305a4430877911ba482638c9218a3ef1e0c443c8cb110d44d637a86550e7d05a689a836b02d147a616c91e882d305a4590871924621d1446c8783119647da8ecc8cb23b1480608c832aa3ff10042d051dfa416477a89ad2010e320914392836515820e6490788d90f06232c0b48b210e3244ac57f854d23fd44ae904913682d3091438c8725071a05a4895836506ce1adc39d85510a9e2c2c5718aff088e486c89a520182ce2bfc90481510e3212fc29c512b82ce2bfc38c8ac1075a44ac9244169871a182430586230c8e18ec324864115c62c7451d8b150a9e2bfc22381692401489606d80be82d305440b486510e322b048b588dd23c21de42dc85bb10c24892900c1690ca2091439283670d7a2b04157920122d549362f2924b84620d12924c4bf0a62111c2a88ae2a48f123c2dc868e8f6b231c3da478b8f16019a3a2c7190e89491626284eaa4871c941d7875e8faf1e0c3eb52418d7a0d8291fc6510e7d48f632f869491332264303523b8cba1d6291cc7030eb147ae39286c905b20b6c8f58548a46f1de44665235892619ba8e4c71b088e18cc8e4520191b21e0c44f866d0b7216ec900523391961caa918c65915e148be1228620a45b1c9412283af0cca1d8435e8368a457111c89b52298e4a09141d7866506c21af43b05227848a0e24911c64b2445489629c8b1b098a16c43828af6a44702dc13c521f91b6217a8efc71b0a6a14cc2fd91de8e8b0e943a252118e321d120b5c725049605ac1b3487590ea48442a78afea42321d4585871b24222b8c223921d226a21d4585885f10c21e0c3bc886d11ba487c58e849d244306f42b3521f8ec62c8c90cc3a524314876223871b071a45b458a862f226a0fa442f87831056118c2488af0a4370e6442f88610f061de443688dd037a159c24e8b1d0ec62c8c90cd20f158148462a88874a0db19643a2487590ea2c2c83681bd240b05d4819506d90ea2c84392921120660634872837d147609041b28ac1067a43241df909d01ca0a140e1906d027e481290bc65d0ebd48460de8b0a90eb21d49069210a42b0f2c909c8cd119e2042908d21116161c943b4876f037a197480b87610d7a06341b152119616483443a81bd02ea405a907c6f90e85482e38b88d911ba1e0c3bc88cb10c2482a43ac3a115811dfe3bf8874a41b0ebc3b4520b8a6a14cc2f9869d0e5148262248af0a3ff2b8c31991fea40f03ec0925205863e3e32293c51109d5148e29180810a4d480e39283af0ec148062d88b1aa3ff1b6439448878e5e1ca41be86d71476221c58a450b90be1e0c44f866e8a0b142c35d8504a3fb1c6439491fba36e47e638c86f50caa1d022d2c5710b4947de36c872ca3eb18cc399c6d90e6547ce3b1875aa3e30ebc3ad51ef8452088c2cb51ad8f062254303513b8aee1adc89d91750452165a433c63f057609d240cc77f10cd1d1e319856d8e3215b439488cb0f06217c46c88188adb112432c87190d36)) (q (ReplayFast.packedGroup 6 0x21ac3f147d390d61f4a3e6c86b0f991dce46487728ee3231c3b847cf918e1f3a356c8b50d591f0e45986ac8f1f22c4356478d91561ab2110c7d50441071e3e181c680cf1e3c03347878f1a019a3c2c78700cd1dd63c28066802b1dd400a47738ee60052954c3e90c5e1b7423580a504f6074c2c54807900e206c47291c490c30eac0ac83510d561c641a986050d4a17f48e288dd119e218429b506d8e3241b21a7c71d069d0d5e38e835686a31c741a843558e3a0d5289ec717227914d638d85348a631c6c29845338e3614ca29bc71b0a6d16262b785888b1715bc2c5529180ae4a42947c051251d450e0299142a4bf1c8492f522580a2489292ec57924b9214e3928852912b08f444a52178e42485a91dc7212475490e3329242a4731c8491c519f80aa467a8f7c57723dd4676020919c8633015c18c51af848246ba903c053240d475e32c91d6a3331c948cc51958446465227dc22909f5082602a82088823015c208441580ae1052207c057081d103602b840c8827015c209512980ae44a23aec7210eb91d6e390875a8eb31c843ac47618e421d820f9c04303e50da639283688a931c8c2a441d18afa07422dbc5790b6d04860298120824b014c092412380a6048a05fc051017d02e601f80b882270104089411f80a6047a2cbc5770b2d16d62bc85b48b6715e42d945b18af216c22d7c5790b5d07c602181f083f3010c0fc41f5808607d20fbc04303ed0fce02283f287e301141f843f7808a0fda1fac04507e90fe602283f886c31c941b043638e4a0d8a1b2c72506c90d9e3928366a29f1c5c8a745998aee16622cdc5770b351cee38f873aa5270144949528780864a1a935c63f24d544ce1bb815922e644ca744c25904aa3a22953c1bd20351dc63b88014a54b027431052a380ce04343d28786a5433bfc0cd8fca87bb10442bd83dd0d954a7e365810501454a7630d824b04921b2c94dc4c9099600ca94cd00d21be157c87140a38c36186405191dca52f403485783c5210d4a56017802708ad168e32a85a2a5270374947529187b6103a947c09d017d4a36028805505414a2e31881db04b94a2602b8504a20f1114248848ca0c7418c883528780da008c0fa5273a0223b042439012919b201c40d92728ffb44bc43d432b86562332254c71709511f5e3eb87fca4671b5c316871724654a1636b862d0e571c5c39552838b720aa434847eb8fd61f6e45387daa50344c41e4472d8e2e1cb28d0c4c50a6512a639591a1095120e64538838a4ff0e948fd527d8a7e05b293dc8d70f020f1a8fdc71723f61caa831d0630b3e43fa93cc1fb053d49c60ed9270a4ef0b14178527585ba1b2a939c8e523f149c6318856f0dbe0de4161832f0b1249be17888819102229c3f5526d84720dbc90e526b807e010c15d823d04ed1f6643f88bf0fb149a6161832f0649499e30b8694a2d345a43565265841a374a900d20100cd498e141828b06d1498603392010161497e32e875aa4bb196c2d8525ba2ca203a42fc85f11b621b42b05259a356118a92ac1bd2065494e45388808b4319542d04789916e1e24033513fa27e019a8b0c06722c20772920c87f117e2342918c14101091eae46387aa915b233c45686ac8f4b23243d2521b80ce02a4900c7930f0d399e16282c915851fce45f87f2915f22fc45786ac8fcf233c3f3479d918e1e7242ac6fb09d221542d0479391921e4a724c14d01ca02126ebce671bae167c72451f181ce02128f4c0b504f147661f084da938327044df8084a367019c0ef91618f8e1e1a89fc789116e20f23e4c8b70f913efe0ca8276958344c41e34931829e021246cc23906ee0d4a44ac2bb111b197c1514729a26e1b642f987288a730d4c3af85389117039c0e18081096d214e1c4913e90630b6c16c844c8efb1c8433291f08eef1c6c164815922aa14cc3afc807103621a2397c7210e0219843ad46478e3a0ea490746078ace150e8b0885e86971bfc9004251847208ec0ee40a7814e0d2c569825115fe150c59086470efa2c2a2a1c54306d6094457f871b0c461cbc46688cf10de181a3a0c5e50c1b03940e1460795e22c2c91892208a870d2c56981691646029c308860d0c120ebc261d2410eb5119e45f885284a30d2c569861104a10d2e1a58b210c8e2b8c233844515e1119e1a58b210c9228ec11c8641162a15bc3238ae30c762c7438e862315e2194c2498607112a236c43d882b113e19bc36e83e90b16095c233448b9036201a1a5c34b091628ec3258ae30c7e1c74053921b11a6232c46688a711b6233c41c885f10de130c57f844723d1130e5718b1d161612c457884910ace1114329848d0a7e066c7e1434b891628ec2618b232436232c46d88d90696150c57f87410d4a0dc41cf92528e8318fc58e865124b1150e325854315c50d2e2458a3b0c7e2c742618b230c962b8c90d88cb11b6236446888bf115e19443228b150dae029c1a58aff0a871d1c578434b89762c542b78ae30e3a24cc26384cd15ee0fdc37b83e90e821ab41a585431f7d130e1b884c28e63229c44544c3891628ec053860d0c121d6435d8ac1059248e457b86eb0ebe0e643228b150dae1c74311860f0e6217c446584c511b62bfc3fe92550a91122e38e862306ee47641bb87fd0915130638e83a92365122e11c921d1581029e39b848b1642029c51d863f0ec9) (q (ReplayFast.packedGroup 6 0x4d962b293638efe230a9b0c07909714d7e1698312a6bb0e9483652f387124bca9adcf87033e3bda9acc13f023d4d5e3328760a67b19648368491267a441a9aac7a50f094d4e0f786450b354d4603c852ca69f18cc95b922a836f1dbc0db534d8be646e29a5c8df0e854d261b7823906a54d1e43f8800a68b0cb438753438dee14449a0c743267f454c2b2435b86b60ec299ec1a30acd4cee16986caa6731b6428893378e5a0cac2b2533582a24cce1228366a66310a410f913fa27e129a997c81911c61d0a8a3c659228d4cb646e923723714cae31686d723714ca696292aea64f1464962922aa64b09048cc532183ce09d298ec6ed1cb34c7491543ef8dda0b8625f8e58836f0b840db83eea3cf1b6437b851116ab4c642b242e196da0b840db93211726479c5aa532387d2118a990c7010cc21d6298fc63506fa1caa98ec81911c64c6a8a0c6e1115d396636c92d9228214c446e8e58a6370e943a1531990de21b491b912f258f46e42f7873ea24744bc2988e598bf61cfa55fc3e90c5e1b7425e84db1092210c929884f0b0e13a44acc5b907f616ba4aac8190a6506ee0b38366836f2d5455f8b93171e448c1708b77258e1964376873f11c61dfc46f887f0b3a39644aa89590afe1b3c28c870b0aca158438781b70376125410f87870fc6174a98ad1b70e5539665c086d70c5a19648dc88cb225e1d125b0c6630b5d2afe891855516c22ddc72c8b8f0a2a4c545c886e5157e148c98bc33d066a431a98ad1230aaa2d845bb8e59171e14543668b55261e15345a25313858a0dd49864e59a2462ddc2aa8b6105c22d545c785151cb22e442a58b45096212442919118a6230f54206530fa57a124495888d49cb32e3c3678b770e2e15545b085150de2148c25e8e590a7e14ec7e2917b058222bc3e1887110ae15940cc84eaa61b1cac985d25106a14c2646a93078efe483a980c62f0a221b7425e83e909b6118c8ea8848a5ef215c3e152db8cc21c042db85af259f08a42f651e78cb22e3c3769147a3ce1cfa89dc1991ef1408e8149023090e3b22891cb770ab6155c89d8b8e949323548dc48558db24af21f7c54d25ed0b865bb92cf16c20b845c892db17122d542008b8f0a2a148c4ab83ef221e4c04891485189220fa488042e1a59e4b6c1708b5487df020c040807d230210fc88742e197122d842008657171e2ddc28a86cf0dde1c5c2b884bd260e148c27488550c4618cc31a912310a2215c2dc8b4514920fbc2cc9237115a230c0f791470e5a0b8455f53078a221b6425e84e9237248dc42853058c860fbc2ca530390321f0a980c42d25a3190496851bd87d246f297fd23711754bf607d92fb8282047a97cc14f0a594bde5a28b7716aa12c4248911ca28f1b3c8a352f58da216f438652f384820d9a92bd2d924ad4bc643f8862a5df0e141b352ed8f0e1f4c0fe52eb848a0d82974d2e10a6921861d5880710c14b9e2de91338c5e44ca8ded1bd24554b960f78310a5c7237423b922aa25b44b489252e1a3461caa96fc6350e554b7610f82110b454b6e9678b6116ee2e3c28a8b8916aa104c2008523221d4b6623b92370e514b5e1f48511097a1b7426d52d582361eac3ba52cf96ee2e245c792cf16ee2e4c89a88e30efe4b4e28c920ea5a31b8c2ca52cfa59244ee0de8519258a44ea966c09924494b2e04c80bea593199491c52c78a9e2e42891cb8f17122e042f185bd22454b162a18564a587161c960c4db257f212c44152bd8c6646e295dd1a30e5922de24888b6a5731b3c31992af256f468c8dc52b58a321582959c19b0acd4ac63bf8560a55f1314956c4470a614aae76481a11d6144ee2aa913aa4c7478c930d21f10da483e0de8564a3ff08ac0fc51fd8466179a8f9c4490a6146f626d884710c5468607d811ea2fb1b4c28c870aa2df111c29a51558c6647f289dcb5523c62db2265c5050a06132c08f513387d2161a896d0c90e124482893c5130e15236e01b92608c9b091432645398e3a14e246cc22d0681233e392916e91931c5c2f848c7847244ca42ac57110a91dde1d387768e531c5c39444cf8e46133a45fc6fb23fd130e39084c2917b1c748aa48b78cae449a45ac4710965168e2b885a291671c9493145a18ae21682458c7192341094601d825091571c7446c48a78e2e44b2452c0552275227632591bc91331c848f9488f8e32483a43ec0e122f90d4e38e83528b0f15bc2c3410d807204320f1c03b03c5077e01d81de83c300ec0f041dd807607721f5c03d07d502b601b80ac815f00dc05740a9806e02a2055c037015502c601b80b08237012c08d40bd809202f20ffc04d03fd0806026820083fb01340fe41e580760792101c04d040510160278404880f013c2034403809e100a3a1c7190e8520b6467882c908b233c4224877919e21f23c6c8db0f19071e46d81c6909f236c42747ef91b61fba3dcc8db0f711f2e44e87ca8f2f22743cb483f913a223a3d0c89d0f41209644e883e802b22dc00a481f916e207a3d3c8b70f4d206e45b88248fef206c3fb47ed90361fb23eec81b0fb91f0640d87c090af21dc42b484b90ee212a419c87710651efe43b87be9127229c44c4221914e0882448c8a7114921fe45f88bc8fd322fc3f44847917e211a435c8bf10fd2036406889290bb203442e4841901a2102414c80d10511f8e43588908fab) (ReplayFast.packedGroup 6 0x158e3b785628e530e84a0a45638e9e15342aa853f036e1ca46658c65191630dc0de81190dfe1444248852727ae158a394c1b707421c5c1d7872f10a64f0c39493990db20dac0c6872b11a24edc9538cc1161212f49dec2c327294ede2588c7d21ea3104605c491181513ae37884bd09d606da3a7c1af195a325c0de874f239a1d4c63881b7074204649db885327862a2c57e88a7242645729dbc175240e3d328e6c3af27791d3e0d78cad036e06bc64b87030efa1d4c3a781bd27de229c54591cd10a6502443c81750d6e1b243c093b6a7df0e840d78c970e061df43a981bd11ae1e048ae8afd27a7091462853b78e4a0e848ae8d9d26762bf29bcc8d527de32bc2a68855187147360d78555138e272464b8a8b189206f42b38853281212440b086c705b247346095173875e09143be86bd06d13c26367872c95df12f42754a9f8db24b7a394c36306ca1af430b875a835f1ca49db855127a64edc0d78159243e21b48b94a398a2215920d7d423243e21b49db81af073a45ca0d7d21f10da21a424587c10e5215449db8a39153e1d4c8b99349264606bc0de8cc9097e1b4c57781b69ceb18bc9e74aef8e361bcc9bc41af835e06b473a8f9502fe2bbc9ff8e7e9ceb061c0ba818b1e1239d49ffc0ed0252030c044810d01524ff63cb87a8947321a424587290aa24edc0c08395072606349fe9349264628e29fecbdb037a509a54fc869091621948ea916d27fe4d2454f873b0d9a1b949918b1d161214649fe5323858a0db41a84a9f8c9229ac22386230c922a5c5358a77153e124499153ff97c61b749ff542797b612c49c68f98a84b111c23553b7a76e508e297855aa8432c2465c81db152d507e3768742a82b046437f940c89870ebc26153b78e5250549db93b4a83b21c42b254158e5250549dbc151071a4edc3a9941b848a0d92a0ac729071a218c0db83a10e3e1c6c29785570e064edc39a874f0ea650540de89df13c2332425f83330de61b4ca0c82c105a622bc19e8df6a8334a741b0541590d21e043e083a1035e02ec12282a318a20aa4a0a83cca76f14bc9db54178c920e2c39d5415865e0ccc58e54138e021df29f7c3a528092b4607d81208e531ca456893eea7af213c43647298e522b449eb5411848a0da2a07c5fb0a611ca6297872895a314bca03876f15a15036197940b85860c9a9d2c24527495026120838906c1501e39e855aa80b238c46a92110e8617bc34d91b8a7ef0464193538d976a12445d24ad1a43e21b45688ccd037a4fdc2b24ad1a80a14bc2ab921f10da2b440ac917397b606f42b2851917dd2b4638181b7074214bc2a988690916219492988630e3612fc5688bf124da4e3416487770cca2aa41a882370eb602dc325836b06da227413c8b1f03a607bc1428cdf0dba16249ca85b90b6233a2568c3a11032235436c917317b62b441b5872ca2e70dc48b94ad18742206446a88690f0206f48dc931f22ba188c316938d14b22b445f180b703de08f413d54058a5e487c4368729199606f444b8cf0a807192439d54018dda4ec29f6c8691032122c47193eca7a712fc91593d30a654ffe5ed8bef0a3212fc5d291bd17c54ff625f8ae1237a2c4a9fdc6e522b54fe60ed86df0b114fde28c8cf2a7eb0eb444753f3858622ba9f8c15927694fbe8f18c64a7db0eac90887430bfa1a941ab53eb8db21cb29f4c6e50e754f9e37788aea7cb17d439553e3847a09e29f0c23d05454f7e2bb86e70d954f7611e8620a7b7032c05853d982b20d529ebd3b502b24f568f18bb4a7a705645d253d183b60bc29ccc6332731480e3329202a69f1b649a753cf87d2162a9e6c1ef062d4f2e1c293c985a64cca394c7290ab54f1e36c91b8a78b18cc570838505a6188c319862d0c6a29ac61493c183de233a628c38523311ca60db93b70e9e1d4c3944aef82f605d478647298aa61ca40de8c510db2478c40c88d5114e1cb454b836b06f609048cc8b088e530e849e0815110a64f0c9e2872911ae1e048ae91e315dd4f1643488190f0223548ae88a714714f0e1c29390a7830e849da8869103209143e0878111aa06bc8ae88a701760a9c151805505520f2c1b592eb23321b1c16d82d9147224bc8e6c44d23994efe169929d233145761bd915ca77b09143be84c30d7a4eee0c08368a7730ccc38753b78aae1c0c3be53b5897e14ca9d9c63327614b9637392e4a76346e48db8742a2e70b248b953afa53a0d9a9d6c57927571c1436553a98dce16529d3c5ff0a614e961b4818106c14e8e0498032a2d719648b544eb8232144c275537b85924dea9d0c51309b54e7e37f86f319114e7609e811ea73707bc2cb53998c6a29aa9cbc7050b614e562b886fd115d4e4e0bd8366a7230b4c1b1538fa4161d0a9c6c5f30bea0e9c164815906ae1d7c8fb538b8db61cb29c4c23906ee48729c3c87f0e1d4de60ac82c926f14e160cc819d1ee94e0e3c688caa703020c03f852ca5ef4bdc275537f82321bfc293c4bd0a4d4df636792bca6f70b0c5685245823249129bcc7770a66180498153778c3e09e29bac1190dfe49129b9c2c906a145ce8b98350a6db050c09153278fda1ab2261c665048a130a8edc7510e9a476c8c641b796ee06dc9b68b45264e153c5b65371829a14b49b7c07d03854c9e0de9327171d4db62a881b6a6d7181429b536982960d0a9b3c1ef1139)))) (q (q (ReplayFast.packedGroup 6 0x164c1fa45ad809e3bc40a184310a511406a938ec9027e0134767804f1de234fc69e85010b5a54a607f811e8a030134767804f1de234fc69e9359005e00b407e820909f2020c20844f989f214043655527809a3b3ca939529285a3b7aa94c3c507763b5c1428eeaaa4f08941138ed7078a3b7aa92c2270411467609e919caa4707240f842d98d7a1adc2ca83d516c1092616c824906c154862cd822f0b29190e32183ed0b35547e325827aa9671b44a59467b8d0a19ec31051eb8d9247aaa8ec61f0492092c267551b898a14da9c3c3a3111e0ccc9c388deaa3308d4a8bc14b0689545637c91c4a947528c45c55138a32495aa88c63b2a1f0e1c9f4550d91721c3a34cd3150e7d1a5e34c86090d2d22fe2b888beaa1746e48d191f2aa13217c8f955078a864ad2959d1b925fe1c2a844d089076e4212246c4970892194c31391b911a6232c46a8839243e1dfc24692b30a69077e10c81deaa0b15543b05503a9ce19aaa80c1191ea553fe0a08122a9fb234c448866aa9f7143c28351eb8a9211548f554f9898e140aa7bc5c90e1553d63b1873aa96b18c419a81db296953cea588588a9e3087406687df81520ad43c987dea9df52c438554eda38a17f41a754eb8fd221fc45782f309aa1c3aa74c70d29cf21fc45154e5855e097293bc33524ed538e38285aea34b18ac8d2434d8c020d3445654e188c6123c34754df8bb6196c34754dd8e12136a993d45905864c9aa6dd25310c9536623594d79066220aa6ac22f03f1534e21c83f8a9a30b0c3c650ed880243b2a67c5070fe6045419354cd87c2118aa65d1f32993206446a8732a98f0ccc1cd926d298b496c1e354c3906622a2a60c2af078d52fe11c834ea97b16e4154866ca93b0aa4a4e54bb8d7a0c42a52d4a511c152e60f7864504e921de43b88a0a893512446f54b78b9252d62c494b10e1952ce2e48586a96321dc45d54af829a52b607381c2a95744bc8e254a985ae043c18954a784fa09e40f3824300655296448866ca6cf09049b354a3a25e1cfaa50c6db293f0dd439551cfa39e1cfaa4ec1d304e94e6e322939aa77f1c949df549ba39e19aaa4cc12101ff03fc07e86caa92f0b641248366a92b167c0ff5493828252461138340a91f18e42f4548d8dce166a3d9c8290f65522e027804b1ef91f5633087608e831e1c3ea82b48b971d0492a45c38abe44820efc04d007607142e181ff0f9e1f143ba85cb03bd52260419422a90f06f4817548581d212e2a41c00f03f951e60a681c28e834b243a0936f829a4dbca3c47419116199ca41824d055e1d0484e5483a23a12740c5911d22423a8424b84a301621e543c8818d030e05d43d3879d21ca3cdc7e4946b026a03bc77e810d01b20bac8bb90c8882710cc20954818bca070aa3fc5190a222a02a3ec64b27b951ee04081c2a8f30534295488b8cce222aa3bd1652367203c1e451258cd244922e1c03b0b8616ec8d951d38c4e474aa3ac41f0f1151ce8ae921328e3189c36d946f86f61caaa36c1191d823e22a27c60f0c3e09d27eec13501da139c08d4063882e3f7480a80630a59035e06b944e820304043655469839a07d28c9c58f03e940662c885ec8f9b043400480a88f331f343cc50118f2a02a2807c59107e93f76211900f082e107480883d5084e404c7e9c47907e1018e03190150846403c20e901107aa105c1f88063202a108c807842708f2404a3d8c7cf0f89018e031852280cb01e42594063a8de403c27181431e9a052478680ed029e3fcc0318065082e464c809841b0852404480c83d506320fd42d5857f0b223f747e9831f038a0bb408d81e10f9a1ec28c9c079082e12dca369469232551be03c8417084a108480c9013096e51b6343901aa8d7022405e546989da405aa33c09301ae02fa0ebd12f22ca075aa32c71d28c6224c40188e103ad518e35086a928c347148a5d14b069d517e12092f307120b4c16c827904f6517611581f4a3a7474c8dc545b845a07caa2cc2c3065e0bc2a2bc0e522ed51562c883f8a8a72b541b78a3ca8a30de41b68a5ca89f024c05c544d898e141aa25c4db108a22eaa24c87f0e19511e42b88c2a857144465d5429a85250aaa22ca5706fa2f7aa21c5ef23895106387943f8f1a22e2a1ec2c9119150ee9208586a8731a941a74f15807200f401d8f14a86f109c7275435828e0c5aa19ce411ba2167c72b54318f0e1f8c2ec542f80f601e41a2542d82820d0aa15c37114b550a61be836f17e9509e37a91f923521682a11c08106854ec643f88de98e307140ee4a2b84d207ca275c37d06e20dec51541af89d631c42a7854d035e332c6668c1f0db218cc1d293b10df206da9bcd2a9197106be638854f035e15349bc8c3718ca19642489417874a06f4a0ad211278b454c2b353798db206dc1d686f9111e4ec446e93c5246e0dec39641af98e215342a784eb035e33d461c81bd26f21dfc2b393ff8922319a9ebc24127ae505a9f7c24106c94f5e35b836683ab0b1c0ea82f6a76f0e849535399897a1372760c13f024531c6275855a8ac704343d287ac89d7158c2a784ea9393069476049c78fd20bca3a7c6e5070e0b4c39d861106cd13ae2b18725035e271c4e48551071a325c60981bd0e9e1cd43a58753195614642b2887108ce13ac6389419189212c41698491036e0cf41d0833321691d3e2b1838d0985) (q (ReplayFast.packedGroup 6 0x118432486b3072a154430d958b0e7615dc2bc824d0f2a1e9c40f8b1304f609e4115958f2b0a00440ba85be80230b7c58985770af60fdc36385790d66367c6808d791b5605ec2128d450626335404c8d230186219c008954708be053c296843b1b45335666a810d0252558c6b04cd581d603b48ee80531ac12c4e0bf818b1af1207e3ca87a708c219241ca881f031602cc0c88d991a8a03bc5898d9718530bac099810c9627054430d958b162654ccabd82749627351407787950f4e1b1c35982df062e07b40868867825250b46b0481f903e05442308649072a186c13c8d010b7f515c2df481f82a219241ca861b014a09ec13c95850b7e173e1839457032d171e3c083cc8b7f192430d839504f209ecac285790aee1acc39d958f0d8e11842a8857b07ee562c18994a9030e365c6cc8d9f1b560ecc6ce85770af20aec1458b13014627dc4ff85c113f511862bb86490d660e542a8857b07ee153c30d958b0e7615e41268d652b1e219c13d822b2b0a11840bd8307021e16fc70d8d831c22342c6f9803d084a032cac48137043e1e543c4804d008e371c14380a28b7f19241ca861b10ce09ec6b295850d661cec2a8854f0456118418385770af60fdc2df83c11bf516fe1db824d072a35942bc85770c921acc39d958f0c36219c13d822b2b0a15442a7846102f60c1c2e382bb0b7d06fe3ca81bf0f11171e1e08e068b7f00f42bb8579162610941e08d091b0237e4065808b050a02a46e28795009a084c3c481bf197232dc2e08cba88c30b7c2bc85772b1e06cc2bd83f70d8e1acc12681972ae60c4c0a88c290576173c2308d0f084a0edc68682850b7e03141458cf888c315dc2bd83f72ae611842e383b71a9d171e3b687531ab111860658151055215dc2bd83f70af204c440f87950f261e9c086800501da3354589842508c2171c3c24cd5a85a35aa40fc1310196054415485770af60fdc054808700060024044810d0f520edc40f8cd52b330a2c6984cd58aee15e4589842508c21e2c2e3c5c70ba2335240fd2251a5d173e68c8e3b1ab6032c2e780b108be12c472745cf82621e543d3810d01da50b46ba45bf99f63414098804d04261e2c3d4810d01da50b467e401181621e543d3881f021a001400888db07d6173c2df8c2e985315e42bb958f1c36353468582bb0aee15ec1fb8e11055215e458984611852309c65b845f0a32384c70b955988765212614c5770af60fdc7088b130b825564614851908be385c7099597829e142e21d852c88c32c4c2bb857919ae32846158cdd09ae193c223853708be1184285553991222192589c57916260fa461a8c2d8b7630ba589c5c90b7a0fa461648678af215dc32486b3072a1cec6b2958f0aa215ec1fb861b2b161b1c0bf80b3032209a418b88672b2e55ec58995810782386c7088b110b0a36d2588c5770af22c42589c5770af237cc7038db32a720bbc588cb11162a170458955979a9a1acc36383172af60f046a5557b8d8a1b1c118834500d60504932c10523b9219e1ca8d6504d2186c4334dbfaaf638ec2108e4e9b5f36bc9328dbeab2b0bbc638558f8d12178a6b2c5770c921acc1ca85510af60fdc30d86c70af209e413a817f03223594aa5822f0626508ea1185e8ab1b04e40988d569acb5634ac78d65078635226b2cd65010601fc116852d1bf6564e26c8e029acb1b1c2bb857d0d6607d4189942d078635fc0cc8d64ab23463c104558faae615e42be8e1b1bb637cc6c18d4d1c220874068822d2a6604c4077842505be04343d4878b009a08246e3558d8d8e15dc2be86b3065a0c4c0fa808300fe14b41e08d4d1c22136470b558b808600fc13d55898196561e04580a8ab0b15dc2be945c82930524296558381aa031c69a5561aac22c6aac0d5811a9a0ba46a3558185d60bb46da557f9c26157c70b5435867a50d41a14daf8432084c6d7557d807a00ec6db557b8852109471a5161838a4582abcc0cb01a6344aabbc7890f0a1e543e6c7a50f9955d624083f6aae700e401e8d50aae3551c6a2556f860e54caab6ce4f0abe395aab5c6690e81370e6e18de7041e374a6e1c21d0426370aaa0c4312a8139566d38e4d9c9a157c72a55699aae157c6aa55679aa6139c6a055658102020c1a2556380a603ec8ee55618b762c72aafc41b0f0955761998abaaab715dc2bc82350bd202041a255338aee15f4a994cc1aab232dc2e48cc0aab316f42e08cb8aaaf45943f255558b0a367aaa9c6b90d8a15e42bd840f0a1155467328e5b0e12382aaa7c7530ed9553619a8adeaa9715dc2be822f03e94b0e31783e92585552671e84d91cb5551e6cf84d91b4955162bb857b07e9550e3f18786aa8315e42bd84ed082154fe72d8e510abe36b2a9ec31f1ac154ee70383c51bcd54e66d985851bf554de07184b2aa6b1f3c3ba5533845a07d2a98cdad1c160f146f54e439c8639542738d70aa5f21a42458350aa5b1d8c91d552b887a1a2ca93c0e9096d524e1cd926d24b60f2a9cdc6510dda471269fc6e72735140602585011d6124d63048611054516b632285948b270f541fa4501809e3bc428084fd1df914060278ef10b5a3be42808081085a048477680f309b23a8a280c5ad1df2013c778804d1d9e13ec77f81250a0200bc0798ea30b261b9c1fa84d91dd9164e280804d1d9e524c76f8709126a13641768eed1d96) (ReplayFast.packedGroup 6 0x1622b39c5c92c7d472e36482d723961522b38c6ed0d9e20444079237225e510c395563f8de658fab37c04300ea0104039834301f159b6a1a8310acd7079c0e8566985a64bcab2ad6550e55599ea5286ed077e5982b32c63f2cc7090413a56618b925126a24939aacbf525c97981f2acbb18ec44c86af0e75596e11a85eca94b1944312939b0b925292b2cc36d03b652fcaab9276acaf0cbc1cd90a0acab494490e565386e21cac4659165073e1be490e85fd2c91190e46585fd0c85594611e863f0c41593e395964ba36e4fd2a2ec64b2a3e517413c54e9a9d219b23bdc64904821deab24d315238952fe1628373297d590619886f30e194ebe39293aea8331c94a0c433f8e320cfa30ec61d2c914cb6313932ca96b189cb2040af841a02ba17ec14705f94e1e3769386a53b1b7ca5a48078e4a4a721eec05707b91a6637c880684870e3c12141d786de075a301c6ed0d310d36301834ca8c717dca314aef8dfe2bbaa14c727285146f636e91bcac5f0b24b2555158ca25452b13c12f2c4d11ee21a847aa3e3014c8f855b1826656c2056c0cd0159169e11485a6ab2b0834aca55a3865a568aa4ac21329294d9e1c29366a5eb1bbc97a41c78aea071ab11c0e12c5d578e11795e2ab8f08bcb115193845e464a09ec13d2b8d40661179018abbf08a4aef4c71841a31c2a59c6252965219e3058866917f195c45f54df8c72537a9ebc38b27ad51ae061946a945708ac51552dd8dea4b722d1c6f50b45168637a85a09133197444c487d846221f2280c0490a01164e2168592ac9b10dcaa247d58e021f529a9c6e726a50c662168318a32b010c8ca48078752201c260564b84720ea41a7433f8ae20cfc8fc5649820202840b656478fee1e0419383cd2c8b067c76e532da65a5452b0cc2d72c31590e226883102c20d9ab20d3152a2958fe199870ca4ef1b5493b563da8fa11d413b563b8576489ab1cc76322d958de15d93e28c8745941a742438dce07bc44e8643048608fc01982d7021e0c5a9f4c39127d158d6ae985aeac6712d48e254618bde17d4a305631887e14b2498c231126158be1158269057d58b621e868b2c5708cc2f65629915a1fc419255e38872578ab13c4e701e2046a2dac7050b694ea6025812f0f11206e0f893a903e5100e041807d0cbe0afa006c48701921e543c8881b0f3a100c00680bca54b091c14c92a4ac4b0374965545588725152b11c59103e9588609d8788ac3f18fc349561d852a1882b0dc02507e111ee02280e308f6021401283f28207038c081409f8142027c310561985aa00cab0bc03103e53f4e1ea8fd2ac2b037425956138c7a1882b08c633088e118a8f8c13f23e1497e381925ea6771c9499d54c786de531ab07d2f3231a58360b1816123b9582e2228462a3a3474433742a5885e103a14ec2a50c2e0a72b04c8d324a6162ab03c0d92595443631394a08d331b3c34c4ef79dee445c243910cac0b196c2d7560389fa048242dc78b10b61482b00c7932b9557fe31c8596abfb00bc206410388f602e2080c103020157e604495f8abf701fc03d81c2abf3030c05555f784ca1882afac1c503f957ce22c80aaabe3199c25855ef886205342768524abdb1e5405595eb88b20fc2af4c08b019e4804ae655e7847a09d2af2c027017d09f60a6852c84e709cc308827c8f67046c3d984068b4f169c32f85eaabc716442f455e1816a4a3a8cfc209233e16baaefc5ab041157760a78342abb7053cae255d988720fd2aebc0d9017d16b60f885ad03e95756219840caba70f5421683f0aba311ec25955cf886e1492ae6c0cf08be02aaae5c08b015557260a680d90385571e0798120a30308bc8c055c5846a0d12a3ac43b0a550b760279474803300640108084839b073416e55c3802e007c042430986120bec36547cd8f261f32ae0c07900fa14b2adfc0ff2b5556f61eb83f2861708d42f442fd82260bf418586caab7313bcadc55bb8876050c2778524a01f10e480755238446548aadcc14315a156de21d84b8ab6b1b3c39541d7873e08e40eb4ac18df20e8c1978ac1238956ce1ec83f68f33154c0c0916c85070a0c1478620815f02bc3cc8c70ab6303bc176810c815b095c05655af80f2020425b863d096556b621985ab2521406621c90188b1f163c18755ab828613bc09047d3809a4bb2100c7d3040156a601881f4ab4f08340e281e0ab4b08d41168596a62310b49884fd3886a3f4aad1d5810776383aad0c4e71ae9567e1de83b71bb5566eacd8ddb078a37caacecd130abe3452acdc3c107863762ac0c3c1076e37e2713ce270abe3892abdc09923b955c66c6855f1b15219e30d8866aa1312fca84556380a20a9aaa3cb7d07362f826c0cdff1acb157c7014d59ab0236cc6f982ef1a95353e0628d3490cf09ecac282788b7f19a46d144619a8a04d46d240118c921acc1ca873b0c3615dc2bd824d0aa20fdc23080110b7e367c433819104f2340466a8da30d1a12c2433c461072a16fc00886490d66154439d8d4510ce15dc2bd83f71b3e186c126817f04f2340466a8da30d1a521421d954699ab117c06780b090cf16fc1ca8197016611842bb86490aa215ec1fb861b2b161b14363957110ce04148ee8b1380de01ac29648678a4613bc6d3481f845a50b22dfc6490d660e5430d86c70316061c13d82792b0a03948bb83128023))) (q (ReplayFast.packedGroup 6 0x45bca9c92349d2318a446088bb112211dc91a916f1699003619983a11d223b6485a90b321620224210800d2b995e9e6498b672dd2325abd2d7790e59400673e900508be4002bd1c167279544f698f913d14e15e861cd9778a9bb44cc1f494dca7cf15c49f35787af0e136ab8ac1ef291a5c549e6543d86e20e6ca1e579f870a5c9e1209726af3b574c2ca579ba3c6301abccc3332c7e0f1c2dc82a90d255e5e8d1932a8be30dc438b839b05921bfc2f85795a3965e4e30c86caaefb0b2436c977ca49f0dc49275791a93a0f1a8e5c2d523955e3eb0c86caae0312f4b80578d8c021aa41a7577d897a5df2bc5c64b016e51641e3978983a60aa413b52ef85a64bba9fbc6ff27ed5e1e2dc83e10b293b561978ed4af0b074ca2c578383a609dabc0c3712eff1b64927d24f0e595df637f88c8aef71c2c26994b2aef30dc4bb9577780aa015c2db57758c3e09dab91c3330de60b241cd9722aee7235c3c088cb22ca23443f983330de60b24b91d7252e460f22bb8c6d906e2189c395976fa2e2232aa1ec6f328795db61218c34aed70decbb4d7632ecf234439652bba576478a9ead32b1196487c9ea5765866a5a8abb1c6f3058653aabb0c62723e71b645e884bf2372232c90f91f3176d5d7e0b39668aebb189c9e3575b87424282baccbcb24a65c62a7cd2cb05454b96169838325c9530638194f89dab4c7c90994c08653067c76a42cb864e0ca4165804d2a6a07fababc0ef02195d5601c803d09bd5d4e2e086ef0e195ace2bb96e326a61914332823d2d655d4690f922aa9830df4a60574f9196487c9da574d87420f1aba5c3af10a55d261c49228ae8f2c9cb8c8b30ae8b5d0440288192e870564b63574182b20e74991573f847220d2b80c5712e015cf61ce834eae7745949ec5739873a0564b9bd16f2e6b1d7c9915275805e00c493a57338926582ab98d2bf0b155cbe08380a5032d5cb638e82c924da1bfc8b4572b86265ca608384dcae4f0aec911572587364dcab91c199064d535ea6b9424adcf0e74b7347c389b6212c3e157218ae2195c449571f898e1b2a1a9c39d06a545c690f916522e1449e3699126ae3b08e41b6825d0fd649dab8dc1590b0d5a8e36996a2a74312f49d056fd8da65bf2b86c6532e195c661f494b2ae2f0db493b571587c2041c26f51278de2449ab89c84509b55c46040970f80fe17b2352c62b03b61724a5b85890d4a49bab86c4930cd55c2e11e9222a98b0dbca6294beae131794b57570782b25c16b7d916eae0716e4b1f565786da595ab80c6fb115d0d36400834d24395bf62b886ef2d1d08fe16a823eadf3198438085b0adef08dc44942b387360db4b7c83c705660b1436996fc869b0e6c1b696f9078e0accb7f86f3058a1c743698601069a1ab499387f111761fb4b7b56ff86da0b14369839b2df24dcc1e3880105665bf63f487f310fe49dcb7bc2f302165bdab7dc71d10c621a4457848b0c020d5a3f3c36d058a0cd41ce86d30de65be41e48199064e1fc43fb87ff0fce231490e82f30e1e13541a656f98de60db416283350e3a204c40894eb0ffe180490e54eb8da653aab7bc6f32c7e077c934566b84865bd211fc23f2cd558f611e963d2de9524e1579492ac7b192c11e857726a607bcb1e56f58aee19149a996b32dc55bce1b78239097e05642248538ade30abca6356ef855e0f2ab76d47726e55bae30e81010c42091c0b656e98da60fa4b3994b129655af62b7871d05925af2b73c4bf02b2111c29c56e583f616c2b70d48d2dc2165ab71d3531a7e5b8621c83f0adbf00bc0b653cd8dce4f3243bc3e910ed461631e9184a5e34bc49154df7866a0e8437982c31bee58a2b6ed45917315b6e2358257078d4fce37993f2adb31c1492e56d79be24c9ab6ac44508d5038607080b8ada705dc13d56d187ae115ab67cf6f033e3b82b22cffb2c8a3da2b66c38326495b2e0cc8f64ad93060491456c7897e112429b52358ca648d2b62c07b00f20d0ab46d68d16420cbc5ca568d86665a32b61c3af283533a6a8e91eb06cd337e6788cdf0b7a33a2675c5c919d550461d79410ad6f1b741f496b722dd5b0692991d5255152de31294b6ad7f3c6485484d9214541ce850907307863fcab5ec6f3287e59cab5dc7ef117121de31285c9296621dc33656b98f1a21eab5bd4db0b155ad697d811f02220c4ab59c3d70c415a8619794592d420f1ab58c3d707ed5abe1188342ad5b4bc4b3956a99be2074c99345878dba18942e484bf07d2111cb548586ad570cccb3983c70f022312b54d4db0a6d5336a668594ad4f5a0cb4883f0ad4b0f5c1f856a38de2144c38756a18fce2042b4ed69d16460cbc5cb440b80ae102c019569f8286048283bc233057d3fae83b83b907763faa83bd077077a3fe2b4ec33506662b12b4dc0e9057d13461ef84d0ad330a7c91282a6ad2f548c2d48596a3df47bc1045021a042450c2865695805602fab49c045048a1c9431083d707e220c4ab1c0552ac55a46b418083087207c42cb54e7a34a539cb1f568f8e3612fc456568d866a2b0ab45c34306295a26153968781b60afab42d51d23d60da2b41c59b2a4207c2a8ac3a32a2946b68d291ad113d5a0631f8694a9771abca5d5321847e4c82b3fc245233159f68068fb52cf7066c77156798df244bc8b291c50bfa4872b3bc5b905521a5ab3ac62d0dae) (q (ReplayFast.packedGroup 6 0x59bc4a591bd16b90f663b7838d05a6190437186f328220b4cb3785770da605440b0816302f645bc9af915b10c656940f5887f06865d4c386806b0b7200cc2ca83d9267645ec3818c7a84971dbc1c690b10c821b8c369937b152e325c5bb8379097e1bcc1998b090e1e476445d8863108a45bc0a8824aa6f71dbc85886410dc618a49bd8a8516ce0abc19991d911464ee691a8c44a6f71dbc1c686410dc61b4c25f932520024b948ec86f310c61c3c8b788bb02a22114a4b84db07c25a0a992c76f071a190437182d3264a0cb49a8d35f02f65042992c2d323b2218c8b781512821092e169836704961b4c26e84db020e0f849af95212d8a4da405c8196a1631dbc1c690b10a264c9454b8c9713c232e44ef8c7d0c6e0de41f4870316121b9416993af02a245bcb5b886504b64754a125325a64a46bcadf5325a5ca5ba4549837916094b965228379157546be37282d32cde46bc4ec8c79237b1c0c1d79418a35f5ba42c3894b16ba054438193aea1631b4c8588c9716ee32e425f90b38de60ccc1f4944b0e1d42c6adf8fa1897e3a3c5ba86f306661b4c978870e9d1f1b4c7474f638dc65072747c3e925825c6216cc4b921b500363b7800d1d1e3d8c28c83950c921b4c16c8ba5173a2c9c38d84bf0de60ccc38788bb108a137426d83e11f422e843718e910b360cf4b548ac69f43041c369856f296e5a3c0e982c105ce46f216cc76f001a3a3c7b18519072a1b4c16c8e91067a42cc6fa8df11e3212745e78b3326f612fc379944085b3146436990b102a20b641998b33165a5d1c59884bf11060fa442584da85b3146436982d90c5212749dc81b3235e23047d09758a35f1c5438785c90de62cc27d0c447097e230445d91d5108a11a4b9784dc9ec72f2438d8b9f17b60e545978fa106663a4419e8acf1be25d8cbd74e918e425aca747c76f072a192439a8e8f1d223d8c9729325067a4d448d78852a6a305d40de8ff09ec70cb419a83331ec62aca972d2e52cd2214c19e91aea5cb09040bf827b04f208acbdb81f5067a09248d7c75321553a46747876f072a1b4c5a08c1f07420ccc7488c1b264a0cf4856c3af21413a4619986f32d5652dc15481d3235d3a3e3698e8f0a323a440db86f306661c3c4628781214b06f41d083c89d233a3c28c876f0e6a0e540088649093a3a44992833d1e32406619a833315724046bd5920e9e3342a485395b708764d42748c49d0a323a4478c832d066a0ccc55c8f63acd205ec9af4f199ec659a4a2f833d016a3c648544f63848205fc13c97b7067a42a4aac90a69d231464748832d066a0ccc7b196691f5a2af27b1c15102f6161c9af8abc9d23127474881512cd2517c19e80b52aba3c66adb90a69d1f3a3c0d797489d1f1dbc1ca82410c921b4c7b193252e9605fc13d827903a60aa47478b6715f20e84b504e8f8ede0e541208f6325ca4c9419e974b02ea3fc40bd8f1902621924bde850f0a3a144c2e8c629049a05440ba817f02f645bc7f8827b04f23a3cb5f8865055200dc06590192ba6224491a90ad214a174400082dd20214c961208721264a1d44b7a52e5865a4b9480057bd8ede1cd432497bba3b25ebaadfcc932dd22d9a7b1d7bb2b7e40042878f62ab7f1dbc1ca97bb20020cf400886492aba05ecb5f86652d624632aaec85328be1d440c8918d2d625afa800c3352ab93d8e3b7839504825eec19e87350022192439090a90a461c0c3329749075e4634adf8365214212c4b588f6302ea05fc0d09000af771dbcbdcc3952f6f0ebc99257b5a3b25ece438920eaf6348d45d757af90c648aabd6c1bd0ad55eae25f886f2f5311dc956571397922f6c5eb97192c8f5d4443d54cd893a18a44178871114615ac1e1866f0ce617ec2dc94cca37b2b1c372831685b31b4c5f18b3307d21bcc3878bcf117612fcb89400d801a1dbc3248721237a1b8c332823d2dea42cc16c941d173d0b6600691bd0ede1994390823d2dea42cc3718649283a00348de876f05b21994390823d2dea42cc19e8649072a2f245978acf17b61bcc1d082c32c8e12c45d796ad892642d2b23c7532c8e3fec1e1819b20f20a2c76e5647874208f40c5827905520a2cb238869245550760de8519283a4766369884710fe1c5438785b90d4647642ca536584e6064407c51bd8da646f45cf8ba5164e2e840de851926ca59ca8ded1bd0a3206f49dc8be31f5a2f3a9dcc5190da612742b5887310e2494c43f9747252b1bcc9dc51bd9f422f6a7d6c4bf23793e8659796e917ad0b6616c800d0da63e848588ba5173a2c9c5d096ad27693e8611e86650e425bd419e90b3252a3eac1da83b707423e847c98b2f0c1a14640a68faca52b1d4c7d750b3866a0ccc55850b1a1622cc48598b32a3df559497c50b38b0e2cb2858c3330de642c425f8bcf2dd22f2a858c6d32162146438788bb08ee21148b784db07d22f2a16cc00d05b142c65e48bdb0b0e2f5a16cc76f002219243908665047a0b643104e91a2de06f428c92c485b3028494a816c801b5d2c3b78735072a1924120958b00221c840a8816102c605d40bf827904f60aa411586652e920ebc15c8621251e5b349d28249054e51a402a91ef00660b641eb83db0aae16e427184b1067a06bc0068e9116822acc59d81bd066a125c7fb4e918da63a4485881bd0a32127438a83b3202542c63148b67169e) (ReplayFast.packedGroup 6 0x512c94a529d871e4afc94e52c5a3c62eba95fc2bb2e1514e62248159073a14e2958c38f05a60904b07889d03ce590a94ec7630aa549c621a83f8a37b2f7c597872d235f4bfc94a51a5a43e05728bdc84521b72dec1b88b2e908b1b4c94a88bb108a48dc26d83e126a642cc1b8889b0ade32f2859cbdf26562f5a858c4bf08ee48dc8b78537269a308a7d4d2c523c5171e2e388c4902b0e1c40a4fa1ae4a4d1c94a4f63a58a4ed2549ca67148a5ba4549400d8ede15440064e91892e541c8f146a5866a1a9260fc23d11393046b18843f2e1d092e1d792ea82b71bcca68400d801a056c1258c1f1e32304a44dc71d05921bcca1f929484970034369824b0a323c646088b3f2de20ccc94a8a65118a3a443c0889b15b53046006876f04963c646088b3f0a321b4cb7886f306664a5453294b7118a19241ca81d30f0208f413a82a918f93c6628c82d89d1f19842d742d985b2483a65cc86f08ee4ed24ebc64900224f7216cc86f08ee4fc2159c1d3020e0c5a125cc0f097e1b4c5a096f106665af41598a6718363a4456e415b801a1dbc0ad82d90496275a583c73921b5275e33285190e421b4c5b68333252a230445d88c524a647543ff878124da2a2c3248011072a08f431084432552327c7488afd11370db485248799136582a16cc00d0ede325c16c8575152d0b662238649072a08f41ce81592e6e45bc58488651d22494c8ea937882b700340ad89d70a32127416c836f055e21e2543c89110e50b663b7824b0b6a2a1c32086e30a32290c19982d923b20dac40990a490f30e740de856b07961e0443c49d782b600344eb8a852de22d9a4ebc15b03d600324eac6e30fdf19042cd41eb83d629142bac23906de5b9a0adc57502b5174643997ac8b6b146436997190b923a3c92986a311821c2a2bac24b0ede0e542ba8e9105b20cd41998ab88aeb127428c97ad0da621cc438925310fe5c642b9d29516d1056e006815b049a2d9c19996e919263a4457c87e72dfd056e3b7800d072a19240ad850f0a3a144c28f85731d220cf480081eb15760db411e85d102b23ea21a6c39b05921bcc0ac857485670db4159834c8aeb12fcb82457383d65c6c5ba41eb897e1b4c1cd82c90de65c1a0adc4bf0c923a3c0ad86e31d2240048ec886302bb05648b7415b897e1b4c5ba89d713aa0e6c16486f306661c3c45d88b908ee1ffc422968f0fde45bc26e85730aea5e34193815b02ba1dc41b681290f460432006c76f0da600340f585b5173e2e945ce8a4f0a3212fc907887310e2224442384db07c22c1c8d2865317352c1e2dc85c925a22e8254ac5190da6277a2dac00d03d62a5428c85b520222f3a582c491160916d654a800d03d62c1c2da8b2c968b4ac44544b0784962a52582c85f24552a5600681eb1792295c5ed82af245618a443288912f6125ee02280430b3507ae3b781eb12f6146454a86e30c822c1c5828b44960f19043718519160e299459f82af066647644098c7d837a0e841e64b07871a190437185190da612fc5838c6f065a0cd455982d30626041c26e88472f6531be3208f62960f1464582c3332f692a5628c86d3152a2d144efc6f30666277a54ac38d152a299459f8c110de6172494e881515b52a5628c838d0da612fc54a832d066a0ccc5598a3f16861b94169935f0c561724188810703a6137495f8588952b12fc28c838d0da62a5451f8b430c56172438a88c11176494c422858927f213740e98ab3020e4fea54ac5190da61bcc4efc70f260e230a352c3790d4925ee1c68c0f12f625f460f8a671682277c60d86e30c822a542898c090e062c14264c57709912a5636989df18360ccc37984bf0e1e476445d8863108a136c1f085950b72503ca7349df8b9249c456e8815875e59fa0f5c76f071a07ac0d7922883d71dbc1c681eb102a1b8c12582d9065a0cd41998ab905a64d4216cc49d0ede1904371851923b2533478c96c52b4a0d0c040814f05b1205628c838d0da6092c40a8b6d1516327c37983330c6e0fa438788c11176494c42293cf09c2074c0ed810727f62bf240ac49d102a16d619985b4902b18a45218b69055e5c642e4886b114619ca2dac49d0a321b4c379870f07b34ac4461424b8a3240420f5c76f071a092c2da86e30c8207ac5428b67192e18ac157833307b2205444893b887b3325c54282af078e0e64b3f8b0483d71dbc32086e30aee0e3436983d916ee27844ef86f306665ebc3f4887f2d461c3463e85b90e06165c0e9945916120b4c99d81eb275e058c94d43d98ede0e3432086e3152a144c1ec8b058aee19941d78249274a5a0cb489692952b1dbc32086e3264a4004bdd45b584965e9c3b7838d0da61c6c25f85b50a262a545bb8c7d0de60ccc582833d28425b5c5844b058e06277c4f0838d0dca0ebc9df4a958a261c6c36991af067a400454a8a4516ea1a9455d4a959be25ba45498b05055e5d8c409974c8b6b12fc3698fa116ee42cc65c424b8ede0e3485885770dc619041258513152a16d454289bb137a31bc1bc870309922be254ac577152e27844ef8c7d06f21c0c58484c9a6760b4c26493af2dc2058c0f5929a8b6b1dbc32086e30da60f6480092e50de64bc42da45038e06140a2dad7530e1a16e42cb85952a46574c54a837915ea16d45834a9594fe16d454a43d98ede1b8c8bd833307b145ee3b7838d05a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2044245972283d70b340f58b40a7732d9c54296f1192d4d2e3b1800ca65f0b342a94835a99a2b3c1bd8bde88a3504ca2243ef8ab642aa166c5510a9a0b341f789ef200211443b4833d106a1bb47048e0d0da64cbc64d8b0d097e4fcc46f931aa65f0b341f788350dda0dec1708af893df2aec1bd8b7a87df20d41d282cd20020cf42288769215e0fbc1c488350dda382470686d313de4cbc51a976915354cbe41a86ed059a0cf480084510ed23824706932f161a5d8c9a5532f8dda0b3419e900108a21da47048e0d0da64c7ca1088d10cb25d8c57449efa7722d9a41ac2cd067a400422887691c1238343698b0f16fa334c64e86f305860dec25f88af2ecd0fbe2a6845107de0b3441a946327ba2c349978af8906b11445be8cd3265e3272166c835070a20d416689eb85a6059c99942cd8aa20b344f583a3106a0e14b3789ef2ca259ccb48922726ce5e7cb1482a913c252944ec5691859a1bb41708a9aace720d44f79651059a1bb41be82d3070a4ccc0a8931b11ba11dcb638c54aca30e14b3789bd193658a41be8a8493df20d41c284510ed2156c87249eb96ce0b34376855127710b362a68451193a11445be89ed13d627c44f7883505a60b7c1c285510ed2334cb148a9d06fa0b341cc967eac53192cb669227051a4ac2166c4bf0e360ccc37986d31c3a1cb446888d710fe22bc3c092952c7e0b341e383c90a3e147410e80d10f161ea4086933302f63c9ab07c65923894e9e4578477274d37de25f83330dda1c64369968f2c5222ec0fd8df72c7d4f769ee8b66906b153441a55bfa8c2594a9eec6ed27730b845bd483588a215443b493dd0dda1b4c1d883a507de38b441a93b9059256deb4788dd26354ee69dc8b7a906b154441a8c9aa7bb11445f0845116fa0e6c369855119a60dc4bd2532f8da64f728e1c62b238514e638e87ff0a7122c699788b0ab4b40bc7c481991f8929fe640931f14fd557632886272c9155661ca92beaa431c8c32f9186a8c70e7c376871928c5541e8fc96fd11b9518e19a82c506da541ca75860128c5541e1cf94e791be507a25ac4b5276953460ac93ed2e8553361b8836d1619512ea258b0d06f22a6aa25c37b06fa28d2a20c65f245d50fe87190d709b23c9aa10c63506fa5922a0ec4392a890fbe5e48bdf07de2f82a0cc65f2ca1504e1b893fb86de2a6a9bcc7210cca48ba733c71d20020cf436984bd0a261bc4b518e011176226c45682c5157537e65ef8bbf097a37e263dc16727852dde38185550eb9279e3908665230d11462a68451001a279c7338b7720020cf49bc84c3075e0e3485c83a116f52dde800833d001a1b4c7048b770c4e46e4468887f2ea65a8c63d52c5959e4fcc5974c7b91a221fc9629347282631ea962c8cb243e1c0c3be92c4a6a353ac4684b778e2e40045848b7706f65d8c4688f089ccf279c2a893511cce189c4f386d3260e2f245d79239a56e478a733c9e708a24c1c5ed49e7873a4ee44f385511cce326a4f3c5512772326c62a8451199627a44f386d3073a0564ba1886310d221fc24593491536090c65e967316f520d61b886d327f620d2228c54d08a137de2dc925c88a311446fb92390a46154464085130aae448291cd23908a21c0c6fb877d26f315445ef5351a60e2f7a733c159097e1b4c62a8b7b1cce5d0c37996faa49f2be45429659192548e6228925f073237dc91c924f06d60dbc1b6941ca49f400419e8e09215e493c941c15903023ec2927d0010e3a2be45b382c52ec61f9c4008350a473154494e8c9b18aa5bcc54d4df78a9a37da8bdc555247137e639386d3177e144c8de917b06fa295a6fbc71708a21b4c6fb85231bf20cf48008e09218e144c57a976b16b937e69dc930726a237e26fbc4510c7a493c6fb837d2841493e228863d277237dc1be93071bf34a7452b4df7a4be0e6432e86d30e5a234446588d710fe487c3c09379066658fc94183c6906b26ec4de931f250a2a141218c9288a315342284539af1a22b2228c763106a14e45ef8c9b097e1c6c92786d3048a0ebc58683350c7a19743908b7b067a0e846fb8df903f6188422896988a7320d43b18c9b249e2c3431e8539153602dc1b682bb047a09dc0e992770fca4594ba04539a49e1d8c41a8c9b097e08e4586836d0a72326aa07c5db0d2520d62a68834a6f72344bd0887f2d462d7241ad37b106a493c36994210e5a503c465921f23c65062a10c36b06f6507695f8a34a83329d4b1d8baea81f2a14b1d8bc8a7f75dcc5b353dd897e50f29dcc3710da61cb41ce88cb2ef249245b3537b86e220d492786d30e5a0dc431e88d111961fa490f924926f62a1493b80b7057608f4bc148358a9a20d29bdcaf923c62ba241ad24f106a4d441d782450da64c7c465921f0cba1c849bc9001067a1b4c98f88d70f02234443f837d0c7a0e84bcc8df908e218829bccb6723c62d3a9a8c6d3263e232c8b2921f06fa4d445e45347977e5d9456752c5a58a2f2241ac6d3263e232c8b2837d047220d41ce94bf15f1493e2a6924ea53b0e3c95f524f8ec64a7492793471935493e94e9307249e2f2454288a72f422d9a19cc87f108e1b4c26e870f06720432927c6d3249e229c1be88cb243e45949a8d73f2589493e9278a56a68f1d8c54d930717be0dbc11c8159106a4c963af93b48a7314e462a530785a60e1412552e58da6) (ReplayFast.packedGroup 6 0xbcc57cc1eb02ce155491642f38d520bca4f6c04300820c5a228c659088a5192179c2f30dda1b4c2288a5717be2cbc1d190b12841114617984510e7a1da41cf896787624342179c2f30d53153c0f542f383d611441798399096a551c39b84e116ed147e3328736896b1b4c1ce8bbf0a2646f2179c2f30da612d45f08cd316fa1476bd092bc896b11440f587230da612d44b38bdf165e1c5c95e86f3066646f446888d70a1e144c28f851d0fe621fc3c08bbf2c7e0f241e38703098e155410e80d10a0e045419382cb0d561aa416085bd258a4f7c5eb44b58cca1c7425a833d200237c44f68a9b161a2deca5f9763100127b636992bd2f42232c55d8a450e9f4594a5f44b58e9e1b4c4f6852315f21d4c3a684b5153632045bd84bd0a263854b9644b58da64af4bd0937b096a23445ae832d0d6a12ec36488470a265caa57cc5230da6438c2898b5d2ee629fa4f6c1eb0da61c0c2638555096a2a6c5bd82390de60ccc164921d10021fcc43f8327252a0454a7d44b583d61c8c3698633257a5e8446988d11196235c522925323aa45943c0823926920d3c0a882c10a92110c30c86cb0dce2dd41f484b5114b5b6c9e7474f83d61b4c39b8523219e144c6408b5d2f4229fa39bc7032a09138632e876e896b0cb41f486d310d6211c9e7913303a61c2407c810709c10bce16686d3173e308c533931f119645949368b4083d70bcc37684b51cb20bcc3a7932f0e6e19240f5824107161cf44f688a522d927b625a932f03d61cdc1c586d325065e9a452c76d02fe0aec13c44b58e9e054417986ed059a12d23a7c737265e07ac1c5824105e61bb41b283990e9e26ec3a781eb265e1cdc1c5824106ce0bcc39e93d70eda0b3436986b70716192492788a519251d3e0f5932f0e6e0e2c120836507320d9c35e82c10d6e0bcc39e93d70eda19241668c0f1682541c60e8df7192a15bc60d44b5896a303a39bd32f03d60e3439b82f30dda39643a79001067a1cdc17986ed059a1b4c5338add16820de41618df12b6d1d3e39b82f30dda1d3c4f6433f8caa0cfa4ddd2e30e851d3e0a884b5896a4c6a39bd32f05e61bb438c81eb150a1cdc57c833506f20e345b3833d07460b0c6f894eb29cd1cde99782f30dda07ac36982d3070e1b9439b916d0e9e543c649817b0c760c4c64b832d074a598239bc2cd03d64cbc1c382f30e7a1b946078a850c6e26ec4de87250eda1cdc5b389ed02f605840b1915b23ba51040e982f307464cbc37282cd181e1bb4369874311c2237c929887f279e58fc64985b92da216524f6c1eb265e0e1c9e442f385e607ac1c6932e8e6b0da435e87608b0f5d8c46842f3a72a07ac99782f30b0e3274587871b097e2df419e89ed153a0e8416186f3066a111c25f871b0da61cd40a8916f10c633343f9887f27e64f9c64192692c7e382466381fb0b725b643b647358c92090416686d327ae0d9c3b68735114a32fca2f856f07d218bc052815b105611aa64ac65b1929229635e82410576197c13c8c9528ce229415049ed8de62c3c19a86d306f25b5c6f890af03a6076c0ad87350e6e32fc45c97030b2d161e99791ed03d50bce9ca93b90da607ac99786e5193a161c39b82f3153a27b43b642f385a60bca4f6c2d3266618dc5be89ed13e21c9416686d302a205ec0b0816322de4d7c8ad91dd10c6074c116887f2d6e0d0cb1f8cbf010216e42ca96a52881333697896a28b0f1d3c8b6950f02a232fc31d858719990bceb34815105e54ee6997881503d54e569ca81eb071a0b341b586d318461cb4465921f181e478c5ff5395859a30940f5855323db4d2c261434da3aa494c2b7862f2dee4aa20f5c34d074a07aa29cd1ed24550d361a68bc903d614e4858c659175d14e61668b9f0dda4b8c8e2434d83d6518c1a68c4515f10d3629c839306991ff69cd87fd2e3114e60f5834d188a14e264ac5db2c6a165229cd463073e2be4372853922da1cec649863b0c92325c8588a848a73518c57c8c950e7a1b4c3b68b670a722a1438f865f0576493cb1e8c928a7308e41b785390d314a0e649924f8c5e0fa431d871f0cbe0aec4eb823d0886513c13c81d3014a53649e750b1855e529264ac2cd181e311625f871182b24fb4299434d83d61b4c376834d0e221b4c16686ed2636056485888dc8e230e7c64d83710c66592429cc65918890d3616686ed18460b8460741eb83d62f8464e82cd184a1b4c1a68b7c85e712fc8b78863108e5c5465f83e90c5e5adc159c2b309bd07ae99782cd0da64d2c0f58bc9173e1c6c25f8711159e0cd419e8e09258a5eba0f5c1eb265e4d2c38882f30a720e549dc471183d60e4c99742f385e60e4c29cd001067a4a0a179c63b0726400438e836b0da62d9c57c86f307360b241ca924f150a1b8c93688010fd221fc93b82f303a6165c2dc85db0e22325426a939483d74cbc9a582cd0da645b40f5853917922e7c5eb9713152718bc1f484470cba18ec915886524a6475454991328a731b9429c4e1da9a60fe421a868e8a73400419e934b22da0b343698539215e0db456e834d15752a4e2dc94e08d5b20649154539859a303c57c8c93066a0db41f490af21ae55941fc41eba65e4d2c8b682cd0e7618ec0f59713173d07ae9a5873b0c761924166916d277207ac29c836f15262a5a29cc2c907361bcc25f871d0da6387429c86ad0fe2)) (q (ReplayFast.packedGroup 6 0x238446f89eb24a621fc2c482e30e1927be45788630a6127ae2e4856f0dda1c6436988e111be494c43f977b115d25268b2887a928f1b941c9873a9157176c34848a58c2e09e244dc1511155211631c85948fcf510c8dc46a9a25e4594a76416582ca11542a445a58c7e09e22c3c5bd27f112d632a85a4867311dc91b934d0a690b362e48cb683d71bc428984bd08ce21fc2748959224d05561bb8a9e823b07ac2a7811d200212d43b4833d1c160ce40aa81eb059a1b4c0b383890a3a42bc4f786f30b0e12c4861845106f6177e6118c550926332a228c45115b9161e120836507320b6ca4b87230c7e161c1bd89e9113651022c3cadd161a4ecc587451d82ce4bca25ac155067209040f5816707120ebc1b24339896a0ce43548bde86730b3425a8b9f0672047436992bd25fe4d1a25ac3390a4604748008e6716ba0b34604811d15ea0e6c1b686a90e3a1b4c64084b5257a5e342c344b58da62004245887f11ae5a8c95e8c8086731aa419c84b517c21c6408e8acf165e0b0c379833d066a0b345cf86d317be1da41bd92bd1c124d4225ac1eb0a9e07ac2aa8703023a0ce45678b2f05861bcc19a82cd173e131c3698bdf09c20dec95e8399183a234428794ce867307ac2a78339114a0474800833d0ed20ec485c433983d6153c08e94cd096a0b340f58155023a1c0ca66855525921dbc422851d058a0aec31f823d06721b4c0ca85df04ee2dec0e987e724ee555c1a84845857618fc11e866504f209d4a3382a122ea07241878c9523263a3cb0f842f2a6d147608e82cd0da62b74586851d15751d4639c90a68bbf0cd4263875d0c3e183c95e88d111ae1fa43c09277078e074c1548fbe823b07ac2a7811c86730e6428f411d82aa07acbaf85df023a436c37982cd128e1b4c3a88bdf17c24af431983a3119644bc8e2865906711d462ef811d06e2334c86d82c907361c743b483330de61b4c1d88e2d21725b148bb901b0786422cb57814f022243e479584d5115e237c44745df823a177c6fc8371190212f428990db108a055208ec11d0ed205541c78751165e2f841d189668ea304743a888a5873e551a3a8c155071e04743b48966896b0b343a88b9e823b177c6fc852302aa0e3c36984b5023a438c2898c812f4a2d7208ec5df1bf21d4425a876f0cba0472167d6b12b66152208ec1550c7e0e3c29181eb0e460b34369823d05765bd413c88a5023a0fa40c890d31e42144c26a82ce8ea30b345a0839b1291177e0f582d103d60554381855509c21dbc3a88018823b1b4c65e97a516e9006631f85550e06131c1c7823d057649ac13c928d04ea02d40f681e702fe064460791cb251e226c1508105023a45d400c85df08123a3a4a4c2cd0da62d0461197a5173d251e5cf83711845232687190e70e1242ba452d4d307f210d4349489b8c3e114c22a958b00651146584849315d10bce38185552a590b465bb918922f50556354815505e60dac3b482d1067a40047048e0d08a22dec5868cd307461bccbb188df2c1e3152228c15505a20cf43b490011c1a38240f582f3072e059c7d88451074a1bb480082f306d60b3436996710792066444d8a67148a18ccb27489ba63e508446886590fe62ba4a058b4e88a34004179836b059a1b4c5be913d0b0e2c3a19ccb4f2ca62eba168c2f3070a0b440aa836b059a0ce4228815505e60e1419c82d106d61b4c98f88cb225e507c31a8be116fa1dc611c965488a3308c5ef8cd318aa08e41f1c63708a10ce61ce83a517c105560f5815502ce48b40f5815502ce0bcc1c68385031a14f457c852320020cf4179836b0da60ebca0886650d7a1b1c3ad93790ede18e434183390a2632045ae8a7f15ea31e438b88d10ade5d8a19ccfeb216d05560aa81eb13d60bca0aac2f307260554168c2f306d60b343698a5714ce2a6c52292bd07365dca0aac2f3072622946fc82f30726226c1b58154859f3204a1e8b5c82ab148c16f82cd0da6306c25e85130de20554729972c82ab1b4c1668c831292251c5bd88c9257a0e7416882cf11a22f5c19c884702aa1e8c26d83e30ee1226e0f5852306d61c8c16686d3183612f4289853b113615dc3738c930d961d543a5839d21f1324e378836b05820be446483331c025cb2464cb7b073a232260dc239181232045ae86372ca922961c9836b03d61c8c16686d3098e1c0c2aa851f0eba0e64307861908a6306c4528c1d0472226c355834f1002122c43f88d7252a333244dc2cd0da6320c649856f07d2226c26d8b7b108e234495e4c1d8da646f25ebc2cd0da63e849a48b4116f6122c46b92bc914b07ac2aa84c70eba110c30792c90ede147c1cc866506d60b34369850f2982574c0c98195183a2e7c5eb90b3165e18dc1f488d311ae0ccc92991d50f02229260ec6d3198e307440088d124da333698f8b7a998f134c26a8f2c983b211c43582cd0da630741548c830c6e324c1f491330b1653742dc82571d261a4c65fd6c5291212ca649ccbd287a2dd2641cc23287a2d0260ec84710d60b3436994c716822dec5ba92bd29ba49ea60dc6e72dc20bfe17f86ca93d7153c1cb475d83021522270c75d09c21d82179c6a905e607ac4f597a32895303e26385550a9127ae17981eb181e1da44f5833d200242ba607cc0f0a461b4c60d833d200237c46fa90a90a262d7453f858715e9306e98382f2981f) (q (ReplayFast.packedGroup 6 0x1df43ad8bf5172a0e640ac82c9165e21bc6678c690eaf06f424b856689130ce408a86e50d5e12246788c3b0c4a0fa43328c69092611143b78757196248ac8d597328eaf1d642aa8c8d2602333a244c75713fe0ce408a86e70dca12242a9932b11aa1dfc46991d524a618b42588df51806125c88e91570aaa30326fac3e9093a44cc9dc91010b7216ec2c98e8f18bd12264ff81150c5a0ce461083e918a65ccc3298493088a20bc415886b243244cc2dc85bb1986122474749ff822a18b461a850711a6475463193b919911d5e372876e8a0f4cac08a4339822a1b9467b850717ee0ce46598cf30c4a551c0a893ca8673153408a8c3d07d21b9467b8cf30c4a215446991d5067115ce89992410e55141e3728cf719e604541b8928511a6232c8ea92491966141c2a68c3c8a0f18941f48339ae6631aa08ac5730dce2e0c373857313fa27fca6d86cd0d6e1ad435795271bea0df455096cd2cd214741cc8151194256cc19c8c2b0f7621bc46e864b19764ac49fa81bd241e33940d68a390a1e1d5c08a8507190937d6a9393072a4e1b9c2b994db0d9a33941d18df519ba583c4658855070a4c7c61597271541583e37c83a30dce15cc89791c50cb2316aa93c57329b61b9c3668be506e2549c6728fbf8df23efaa93c6e70ae6536c3668be50ee22a841b8839b0dca549c46586652efa32149248ca105a200643b7560b8cbe4612adfd3e506e22044852550386e24dca628c6ed26352e861cc8c508ae715cc08e4a69886608bc2f6457394d215cc28c94db0dce1b34a8195bf17624c3c2a68ba0ab7f1b34a6d95b78a324cdaa81c51917964cde0de8371266d29a628c950329b515ce28c94db0dce1b3453481bd24ae1594438887f0ae529a60de851929b61b9c366856510de48dc42a931f14d156ce8b791a310a929a635b851d0a9a29a2aa3d74f278d550e9858b68aa5b18f4a095527a9b61b34396550fa36e4faaa82c5192a0706f492b54fb89de148aa7bc43b2a4d536e37386e519c64c2c5c253418dda14645ec5163a6162e1a5f6c4c502b214da5f5c5c10b76338a2ebd5430bad0b8e1718ae897b306f41d29340979b2ba424e9162976748aca6d8e7497472e8c5f68bd91766153c5e64bb3976653ec9314b558db214643768b5497472f640de94f7174615345e6951317d553de42a88d50efe53dc5d954fb8a322faaa7bcbd922bf06f48af538fa39250143a188190d464ab2905c6d723720cac2b351e98c7e47a28efc0e5057d292690591df271e484440c869b0bde2922a77c4871f0953ae77e819f1f19539e19a86d50e19538e2489156a9c3125c3138561065646e239fc6ed0e7d537616186e1115953662278c0ea99f1a4c34b863b0ed145861069160a99b10dc022805101b624c2a63d09b1e2e136484754c1a03a40bc26c8f12a97b0b6c1b454b9877a42e2a5ac3a11fe552c619990a4a6071c6c95784c526055196b3a92412655491e28a8561248e1c2a9f2c37127c9517e11e82bb071e52e2a22c4471125510ea338276a88346d4a9185b0a87b1b3c94a88bb27cb1ffc91b93e52439161e318858693d715dc4f554138e4a51029e7c6dd279d461e3919186a30b1c8c8c252458c72491263cc72318f139d636e8e74896b1bd425a49d78e3e275a899c6dd22654fe631893f8a81f1d8cb2e477b87161dea8edc72523b5502e2dc85bd0b5e33ba9f9c07b0bd94fa62238468a4df18c49fc81db24dd4f9e31793b8a7bf1c1460453dd887612ca747c7011d1d1dc631a8770a7930cc419e90c692f719044bd53b987d24eaa9d9c7d7069d2bd62de8af5296245f243cc44510f14eae248960aa68f193c2e09346a74f4dac43153958ca6125c33553838c9e19aa9bdc0b704e54dae32086e30a321b4c423887f265d4d361f085b925a14d1ea81917ca65f5e1c8be530b952a047291ac62924692bf657e8a8aa5cf0dc4985872c95fb436c57e4647a5ce191a996c2bb2c3d4b9e46f887f25cd4bc61b682f0a5cf4b8c08e43f387aa0fca597c7ff08ee2cba971c5190da64a52962c48f0d254a0e24b866ea4f71274314866ea4ef18a4537524f892e30da922c65b281d1f9e45d88b9246e44bc3f3522d891e15828f6c829080946f669f94bd2971465e36a9640a3271b44a7b4c01892e1274600513d893a2b6260dc65b1835449e08c8c74a1b719249f450cf8a2a158285bc333064d42ce32f82a0a163146408e4fbf85920ea4adf4fa1847a0a82796c60f0c2a1a42135c7050cc616c2131c26304d618822d9c65b0b651f0e2b783e90f8512261fd84889e430cc4a054e67a8c25922729c10701f131e62bc8c789c5b198ca714e158cb61c142ed85ae9c1b0b241ab4df98de6144c9224cb7804232da07ec0fd024937de31f86908ee30ddc3b848ab8cb622aa57cc6d307d22be26fac6512969333633087012dc9331e32d81ea997b102c2db4cb780d6044a64ac231232d324e2b793832655320e3579696983718e42ed8c1a938f271c4684c79898e4eaa60ec2390d31306ebce85b292b3111433589590911302631d86e319292f5e07f8124915718e44554b7d887a12ca5bbc65126592d7625e9382965f4dac1ab4b0984720ddc0aa9251069d2be62e494ef29652bd636992e695d31bb491f4a7f8e361cfc46f93a711b927ae2bc85e31cc91f663ec928a85c7172431286ed0da6) (ReplayFast.packedGroup 6 0x642de85730b5e318413f8115003216f42b985130b5e448c61945af8dce1abc32d85b90b5e164c2898c7b022a00641f490b11d36440c29184ed2209144e648865f003216e42898c9104fe045499588d50efe3a6c31e868f023a42c4247856a9d371b943b44c91822a00642e485730a9a32bc63391e3022a5e5c13f4abfa656214697f92e28a2700640de811c84ff1b943b4827e88134c2c5cc427f803215cc37290b1023a04542e48cf50b7a33bc32d85b904fe32d463691e31f5a487c63d886d0c7a1a3c24792b484ff15cc3728c6d003215cc37290b1023a1b9c357811523c2164c2e48cf50b7216f4677925d0cb6144c204827f0d1e18f44288c3e84ff00642b986e52162045437386b304fe1a4431f863d2b5e2abc8ca8c3f2a6e14b41f48e9b211a095c825427f81d212cc13f91848a270fec357865b0ae61b9400c81150d9a324437884bd09d2144c233884f18f621c445c863d248d144e28986f1157d47862de85c919ea33bc32d940aa247045431680192656234c8ea93b9023937d69858b4a98f7006408e8c7b0032146408a9309265531ee00c86e526162d225d0c019022a4cac574c8d50efe287a51cc3af18f5287e969811c939f09145d0487787d21bb432885c9296621dc43d9253225e23048e283b90e1916862de85a0939718b42e4932b0ca21bb446988d11196224443f912f0cda1c341dc939a9317490442a425d84c2033412e4987842e59d2449d21f224515ce00c8573023921e632891e08ae74d0400c45078dda2ba49d89192893321fc9714203aa6a080a128c39f06a5006600c8251022a18b49e388cb225e15ca19cd1b72421094619c8251022a0064316850711a6232c8ea921f18d64ee48f184991879141e28380188ff714449cc44998a9a32ca19cc11500320ce446e923726550ce619c801909320e943a285fb0d6344dc40c94048ae74d749fa8b568673326419c97a317b912661288cd086a748443a185fd28710ce600c8251022a18b43668cd12ca62de2128c251003204544498371250a232c8b288d323aa494c19c88791932197436686b316f248743b882370c0a2a648c2863f071e4aa46104251803204544498371250a234c8ea88790c5a0d4c1288c152772312a128c019022a224c43c83531396273c19c865d05be1b3431e8c4b073a0dc494288d70f0206f41e483cb04360aa446a877f1196459446992530ace4cdc24784950932146c34987850f1616e43e387fb2cea0cec128921c86a7224c1ce801906e2045494288d70f0206f41e582a91196459446991d50672197416f86cd0d661ac450f898702a25c941a99349046e292c8c2863f0c4215cc5a34987873a0dc494288d70f0206f41e483cb04360aa446a877f11a64754929865d0c5a5364607860f0ae6261c4c58c030ace4cdc24784950932146c34987850f1616e43e387fb2cea0944b2a833a8ae7110c307862d07d215cc23185b92589287e449801906e2045494281bd11aa1dfc51c88d323aa18b42a68c0d2772310a449c893176e21e462581670d6e5042449c893260e2f72449c879022a0064316932b11a647549dc930717a215345d3487990f204546fa801890f3006408a88792f2e4fc243cd307176d175e97091e283770fa431788788033175c3728339022a224c5fa801919622e5425f81590a6621a424588650e3a1ddc9b985fd0c0a08e41b58aab0c7e4a741a68c3a80331b940dd8cf70672333c2a68c3b022a2e544498bf50ade1b348ab8c8d172a197400c8aab18d249b48af877f1009286e03e947a91271b940dd930719ed175e37281bb19ee0e749838bf48ac712fc1f484de888b03b4094856283771b942eb8bf5037631a4a68854d196106ee37281bb022a30ec634862f0e3215bc32c8445112623848b58b9490f3124443c45d78dca06ec19c81150d9a4f3c2eb97a31961175e61d8a1f1436199c22384bf0c5e0fa438c856f176648ac7d6886510c6494c8ea8893108e44cc23584630caa137c10c8429019e04d42eb53cf848a0ce432f86e50d6646146348cb10cb2112425f94aa83771b9411b85fd0c0a06ec65884bf279e2aac11c8bf529574f4c977839902a22e5429b86f92c654f3e1c783390dca0aec31f81bb196217d411b811504ea09e40e980a52492488c61d524987d2535c73a41bb8dca49245fa83850dca49245fa86b7046e06ea924c5fd0bea1b9419c81150d661ac411c8aab2a42506415d8c3b172a1be41d49249289e074c9e794ab10f549263728239071e2aaa4ffd12f26b90ce637289ff199e492419c8c69092e4d740de93c4a9b7144464649ff822a27fc995525986e22f724ffc33924921944465912f13fe4842924c1150dca33c43168339278e232c8978c6320da27fe1d283388ef318941f484472456127492c44898ca2484219cc1150dca1abc19c848913fe1de42a68c4b0ede4cac46592490efa2eda97bc32b1471455e25e851122ad37d631686cd24711de608a89ff0c5a1b343bc8df5247232aa3bcd2f713fe04543bc83390dca1abc3b7877d17b94bde08a89ff0c5a1b3491c89ff09120ce436686b325ee06dc65589e70ee22a9a97bc9ff09124bdc2a68c98a5ef04543bcc62d092e1de49e352198efe48828abc71d0592046437f92f693ff1b946fa89ff196137d62a6848893ff1b943b78cf106721b9425f86af0cca)))) (q (q (ReplayFast.packedGroup 6 0x1a6464c904318fe15549645043a1a633441eb8bdd2efa2de2668c3d724b1332608c86ff065e0c9a430c4bf22811a66629834d10320f5cba18bdc88db18ac8d6446588da17cc23245378af215dc2f444a987ae2f7425485f50bde33441b8869916f112a61eb8bdd06e212a2260c855248239d2254ccd107ae2f741cf8cd10a6e13046648cd107ae2f742548861119633441eb8bdd2cf22de2430c3d717ba08e454c94a121590dde11c8377073e12a625488610d3e452a430d1c50d3612a2260ccd116f20f5c5ee837107ae2f7432886f90752471446e9237221a2c2c3ff88611532189c1c788e1112213049428237237a32ea430c3772c5d0d361a68ccf11aa2184664862707ae2f74402c3710e650d368218c21069a2c2c40283d717ba0e7499181590a963262821c3d717ba0d345859739117b153c64c434da08620141eb8bdd069a2a6411c836f21a60d3a1a6c3d717ba0e744308cc922660e44324854f0aa2326461084472086218466488a9100a0f5c5ee871d117a057411b85fd10ca46f41a68cbaa26718a42a88c20a0870f5c5ee82c916f13026313872a90c344cc66790430c7e238c1eb8bdd18120db458589470ec621846684c09a266333c82183950c7e238c402888307ae2f7411e82bb2ab209d461081d31cea32ecb1c945f19a22c2c1cf8c09058a53b2899d04311aa0f5c5ee8371250a32eca2f938b161542b6585945f250a32ea821ca99100a0f5c5ee926d16f137c631d89468a6f196462942519032238c434848b04a10fbe11781f287af0f5c1f796c307de37c45bc83d721a614dc54c836b070a2c2c19e82c3065e0e346678245075e19947f9914f11a2235c3f98781078e0aa47d5819924f20c8a1f7c3ef19a245741c683ef96f20f5c29b8a9926660b4c585833d06f20cbc899854f07dd37c65bc83d70a6e2a640d990ad19a24f2c37c8b0b067a0de4161832f20860e342a78df119324c6c46e86e12d1d410e8218ccea15b2de4869853715324704667838d260e2c2c19e8379065e42b28e0c1b316f214dc54c9043260e2c2a821d1052426453a1ebc3d702ce32621ebc3d7071a333c1c28b0b0db60dac29b8a990c6a175c62943d7a4c6278c4f2816102c647748e08cd10a6e092401991c7281e333cb3f90430c720924a0992eb07ae1adcb4151c7a1a614dc54c8cc9055e4c1c585837920fe49348e390a0a4c747041d78cd0a48f089ca1a520b80320c5c189822d26d147867b8819f1dc5471e1978b78a2bb14dc54c8ccf0c6a434c1b5838516161b6c98a915ca08732ec12490d30a6e2a6458581f706fe076c82151c182a2434c9da881911c645768368c52a247487c89785350a6617ec35191c4a1a70e845bc4537a1a632ec8918ccf071614dc585855122ba58e45bc833d065e0e841d78cc91842314c25896aca2bb33448918ccf0a9e32648698cbb0aa230841c5916d0eda3964604c6eb0dea3024661512387122de4393853716160cf41bd832f074242b489950d38712434a882c3a122b9434e29b8b0b224633448699105199d44ce667876906f642ba891c24116f214dc585832f0dbe0e8426190d3199e1dbc1bd863f250a234446b87e90f025e44a2c50d38482434c610854f0c92326422396c110ca478c62950d38a6e15fc120889d244e08aca3490d32246154466751238a6e2c2c882c37b250a46dc43048cf865e42ba430d35d18a514de4678c2126ce32ec2a8975f1932333cb3481512656232c430921f0a6e112462948cf85a6233c28e8c9890c3232c897886119925b341cc838305a61a8c8e390d384963342467c86119925b341cc966902a2006422388cf0c1619243228ccf19761b5c99588cb243e14dc25d84c5267631fc3818b7916ee3342467c38310c23324314966902a20b4c46781d303de5adc65d508d812a00ca430c725048259a41c1863f10c242344f289e32ebe3264610844702a214d4432925323aa59ac9548cba90c30b4c32e865b19a2330c28e88611931423631f89e513c64ac2430c6550dea0e9443091c517ba23741698477211a0e1c99a93b4a11b237496c8cce90c319541d286f5238a237423b886106e2333c2a8922b1841412e391971e9d370dbc1a74e678cce1db2321d4611cce190c3954ba1a16233442888c8e8dcb00640218041062909fe00c807500860104039968a83771ce486941158ade06ea00ccba100320454372811d216209fc74d8b3705b206f45b88b590aca21cc8ea93e70a9a2d2274dc0192162047436689de800f001c0ee4e53809a458265ac38f26f531ee31684912415319e1b8943c968b1d4c7c44ae98c9647021afc35f2a3909fe983827e8dcf03543a045738c7e58da289d395092e2d1213fc27f022a15cc28986e718f515ce372857300321b3408a827f0dce30fc460811c9317591c89948c1a266494c460851922fa1a8c96146e78a9a15cc3728ae9196a09fc00c81150d9a262c3738cb495d315cc00c81150dca319c5744c918c5a50ec9954c6786d612fc08e90b1070a319c31694cb05b22eea633c2d917f12ba65748019023a30ce858926295d309fc2b98019022a1b943668c6d131742c408e862d278e234c4689253108e21fcb3a917d0e2a074c351832d1ca61372373c36b15d24a122d7c1950905144e4c5913284ff006408a85c90ae616bc13f85131872448c63345af822a) (q (ReplayFast.packedGroup 6 0x4c340cc819b1a3d4d9e309861b2ac54d766a583c51a9133263448cc89c4f389c6ce53498af215f41128208a637053430652ffa5fe365a98ad30b16454c366b081a51a4541de020857d0af6026407a80329993332483b53038af215f41148208a5ff54f46c94dcf9b9e38fa970d2e11b414bbe977842b0852392a977d4371cad373e727859f1b9d4b866c9859f1b554b1622c83f69bab375473252c38c5a1b5cb04932aa54310942158e36a4f336dcad38dcaa4d315e42be9524a4c715e42bd840e9a8f36ec26c8d46a4b3343c909cd1509b233ea8f6c14f0686020c2964dd59baa167c72351c79cca38f42c28dc09bd737ac6d54cdd99ba3792774c61b0d8e3ba28e0c579046a15dca114949a7f22524a5f51bd887e58c403f8536a35b10fc8c048c18dba23028d1c23518a546061198536a2cf06f46104c998aee15f464c515d878638428abc36d17f1452e1bd837115ad45066858e1108be384a6aed5491ab9444e6808d9504ae36426afcd5f1a42067c6bc50ed9af635fc12b8cfea1a702cc13d504386d20e5a81ac5790af613c420850258a7e156a810d60d06d13e0621a95449dd358341b34debaaaa36426b4d57f1b3133ce37d930299e3076c5574ce785da36ea630c64f0ca6318266ecd4909b23782668cdc11bd6095c68d4ccf9b82382c1768d5c999315dc2bc807d00f6179a661c17506cd32eeacd8d991b2e0efc6ca4cab8aee15f41338c99845607ca2dfcdab0b7e3652644ce1f1c160f046d647eb84720b141e283bb27664a2a178c2c50dbe08e40ed928b0fd60bc263fc0fb2af5318eae0843b096d314e21e85368c2f184430b869093db00644f693be986b189c2b644b5a26a46a425a4c21823a0aca5f7c6352b692f768d193ea971f1bb436990b1112654325aed0b10e1d2c7691b885495eb447488984871df92b4688490690b3e17ac88d4aa78e06131c3fa4a1388ee48dc956869d25791cfe32c873e942319843809776919f01ac0378528918f4a8481a41bb8376440a45ec0432301215e37c83a324d120de3778af48feb014c02b850c8f87268c4d080328f7b1af4810472f87860ef4868460181e64e721a5c72f0c020e641a58bef118e32ac5098a110a9e059c6788ce906d60ebc5ae460186962fbc4638cab14262844300872f869606bc5f7460182ce5a122d1c16710a512ee4638cab0a9e33c43b78b8f06962fbc12088c71956059c9778389119d0d2e25d8cf10c02232c897834b0b4633ca300ca1314224cac9f5885502aa33741ba8c35154e090c58e45278dba1f0a25dc8c70a9e32aa1abc1bd20550d2e1a588c71956153c3b7434b8566231c655866522f632245c78119273e0b241d3835703f60d2c3fa88570a4d0d5e63188c7195619948bd8c89171e046415984bb01760d5c0cd854d186a12c42918511092240947608f8086af231c655866522f632245c7939f05920e9c300872f054e339c11b840106ae20dc40046018566231c655866522f632245c78119074e06f40d687bb0ffe22f43de44bb8976180415988c7195619948bd8c89171e455c36c87bd8a9e33c225dcc630566231c655866522f632245c78119273e0e9c25d865719ce1c042db83fb037a06c43de883788ce2b4225dc8c7195619948bd8c89171e04641598c63273e308490e84bb186a441c5ee883698430acc4008bdd88ce149a568d167056527960a08ad08b470e7c2d148c7918e30d4915921f10da2792463c551118d2796159915f18c5231e4638b1d19e20dec9f588d70f0227941594b79837a44124f2c1bd220a2e3a463ccf113ca2a9c4638bef260e33cc1d2837d16b9231e67889e5154e231c1d38b8e96bb33cca8785a293cb27940a8966902b22fba4f2ccf113ca2d7429a881911aa4f1a5aec44918c52a668f6806686a30c9c24583c106a127965098a110c5a18cc4f248cf963a0cf41bd88ce93cb5db466e48bd971e0e641d7950317dd1a660cd8ee88b4741b463144bb86e2154467844a9a3f246a42d143d7885e1042159c6991932153445e8ccf07ae2f748218c210c660acc58594a1119645941ba8b7911ae1e0446887e90db60b14254869919320e9cb2a9389261a08dc54c8151097631fc2aa8c0f0c1e1dbc19e910528b20cbc15d819b03a6510c76e44bb917a333c1eb8bdd184218cc1598b0b29420e9c46887f3058a3322159c8bd199e308431983d717ba0acc0a88b7905920e9c25d84cd8db24c3225dc8bd19a2333a159c8bd199e12a434c8c9913ca278c8568c7f05660dac5bc90d3117a333c1eb977d17b90ace34c8c99056614ec82188bd199e12a415987530e9630844f189e50d3232648568c7f00321c8c1eb8bdd0e3a12ec017857b0d962de409282c1074e1bfc08c8d690db22d7442a44bb8d32326445e8ccf0952278c4f290ad18fe2de425e88bd199e1b641eb8bdd0e3a0b241d386ff1612324c54c96e319750d3600c87230c321154bc742b393c6279434c8c99208622f466784a9215a31fc1eb8bdd05661aec3a687010a92330c5bc8453074e314c20a90ec8567278c4f286991932472c6108019117a333c1a6884b226612ec26686d9228232ec26083e90565450661088bd199e2154465916507ae2f74b718a9927122de2899c7232f261522856c0190e46131c2aa87032f2a303a45ec6991179410e34c8c992086153c66750438952) (ReplayFast.packedGroup 6 0x2546fd8133081e04343d48797020e15dc2be85cd03ee378412687d11a1e09bc585c3bf1c211f4604580cd0151103e2f38d87012a37ec19d8133020e00e42bb85790afa15ec17682eb1b6e38442e681f52a9607dc1378de1010638ec1268d0f019a561c3ca82dd081d179e2f381751b3d179e04a8dfb07760f147118de1050a07f46e5433b8aee15e4105821f043638ec6f0868b087a179a04ac0950676367c3e88de103024572411c1811c210f7604480a8867702546f087d107ba0cec3c9817302e238446878259019a38f204ac7d106761e942bb857d1046343c01f8095145605f46db8e1105de05c46cf8131021a03ac07691dd00a635aa411c3dd06761e4c7ee8b0b1a62022441180a896173f7458587d106761e940288e39013245e46cf8131021a03ac07691dd1ad647c6039811ea2f31b1c359814b22f2492a7eec3dd01d21f4406192cb1a612c2e3e882df2a6636dc1778e111616032c0b98d9e96170f743e8833b0f262c2c71ec0a9011258946984b0b87ba208e1268b0a8fa338f46cf833b0f26361c3e88d0f1046515c6f04823819a208cac34e3d9b0e1f4468783dd06761e4cac4824d10463784585c23101d20afc3468e3c8fa3361c3e88b0b1bc23f74a0580ef06761e9408682df05de54cc6db4fdd82960f74071803f06761f1c09a81291c6e35ac21d918b23e2372c1168db70312384412a959496170f7401f80ef06761e941188b0b021a04d40948e371ad610ec8f84b0b8afa15dc5158db705de502a3e8cd9f1b0e519c7ee43dd807249a46e5804d0f5a1f446f0820f1616367c0988e3527720f743a083c3049a208c7088d0f0c32182c2d7817d01ae361c7eec19b1a612c2e3e88de106761eb43c993cf1046561c0ba8d86904715dc2be824d04ae516c6db47d186761f1c9348dcb0f5a1e4c4118d311fba343c0448b0b1b3e02a41268c990fa236da585c8231a62068c7118b0b033635ac97e8d869fbb208c6988fdd02fa361c0c4819b1b3d3f762be8577145636dc19d87a51c220bbc0bf818b1b0e367c664c0ef2765208e9348dcb0f5a38e41ee88231b3e04c46db820d0516388c664832125da35aa71cc05104620cec3c985770afa010ca9981f314560b7c1268d0f0f9a561c0948d8718fe35aa411c33b0f8e49a46e58db70316343c3e8c18d1c22096caca47ad9c6a033c0698d0f0316367a1eec417277d0cee9348dcb284635ac0949279007201349ce878501820cec1ee8e3486770354069833b1bc10f7671c8d0f28464e746b58dcb0fa2208c1ee843b085e10f471b8e331c76139c009d4950b3e004c20343dd807e372ca118d6b025249e401c804d0f5a4e743c281070d721b1436386bf0af21acca1b8e372aa60f747198fdd0642388c5858de101a2031c6cf8d3100a2024c0b89264a86f372ca118d6b025249e401c804d0f5a4e743c2814f286e138c2925437829e03b4094811b0642388c5858de101a2070c6cf539d8af215ec20b93bf234638ec20f840f881e38ca8b0c4170d721b1c35f85790d664e7471b4e399b96508c6b5812924f2013401c86b90d8e1afc2bc86b322c238e4040814f029638dc6cf80cb0f0a4e7620e95532739458603e80c10f0a4efc06e80e722c14efe2bb8579277d38e6a118e391ad5508ea1192ed1bc1508e0a08dcb009a00e4309861b0af215ec154820f0542047c01393f1284601f406c80dd081e367c71a8e330262557aa11c1410c36184c15482a12bca047a9f8c0c1017d4efe1858dbea77315dc2bc86670cd2178c71d52ed82825aba950c0cf0f0949e610782131bc24fc471d4e399c72070c8b0cd31033e367a71cc1c31b3e06649658d86961756640cf833ba8ae367a136c04d04261e120fec1fd024e04dc3068d9e83fb09b419d8b0b042201342bb857d19923264515824d1a1e00dc3c287750f261f3c0fe800b801602a2664c04d1b6e55f40e292ec86770cec18f86011ad52c2e2bb8579082e38f49dc84171b7e03a434684b6867749e46cf832d0b9a0cec18f8d6b1aa236dc17681c50d8e1acc18a81332ae60844026826d066638f4950877522c21f3c12681ff199238ec2cf8e331c7210bc2188e351c6e157c5854e398af215ec20884fd1c714a862bb8579082e4a849dc8e3aa543105c950841f206b40d47195279865a173419d831f277d1fe609f81c28b9b1b1c3598cab0626561219dcd51026655cc10881fb009a36dc0e282ed03fa1f443e787c70ff249e419d826d27e21dd42e68e3aa54703b495153f18aee15e4ac78e3c84db4fc46db81c528463784a1b826d1b3e1f3c9c493bf9ad60c7609f860c84db1f149f88db7063a34c406180c91a1e38d413694371b3e030471e868d290109b6126826d18e20ba4708431da86e367c3e293bf0ff24fc46db805d04220a2c711831d07660cec70882ed030a35429dfd3f1277d50de1dd80c52b32388a9f8d3f11bc2508e06880cd077e367c687940b831238429f8c32d0d8e1acc65595851c220c4c1e08d9f028a18329dfc1fb06660cd46db927918e20ab46f081b91b3e4efc71a80cf279f062c68753bf8aee15e4b168e3b0b7a172471e868d17114ee611986890bcd4ece098810ca73f0f146f0539d87ba38ca9ccc25b18e14e26108831f03f934a606280d11a51434e30d860b21a5314eac095a31be508a61148c52a6f716f42dd834aa61b))) (q (ReplayFast.packedGroup 6 0x34d4037808318fe1f342848dcf190d367e585800487f702240028f81019655c41fd808b006e15dc2bd82dd0f2a372a6b2c089019600dc58c80051f0215dc2bd83f70b2611640bd9571011602ac3ca8d6505ba39042af8e3e9acb367c10f8d6483bb02acafc808b1a6e07746c64dcd9a0655bc6844d9f843e08646ff956f1b710f5e02983d69a9f03440658d069a634f2c1d84d0f809e01346e64c719a1e001258cc139162304dc70147d381a6353a3e6c5790afa08222dfce572b423912136c68d0edd02be39c876e815b15e45888d9f26f6172458c40899a62022400285770af6348caec8f811b5609b46c882190076014402285790afa368c21485bf2c9a36940578d950f9a035405687c92752358407991dd0126444ca928d9318e20b7c8ce40ad83ba35e43ca85770af655d41fb8d0108b2022c05640af9b4602bc0678d0101264892057c26d1b220a1c6c981c50b7e59346d281dd1b56368c214821900760144022857d0af602bc6808093006603cc6b0812f0fa60c7c6cb8de1828e5aba057cd93009a35e46d58da30852364410c803b0aee15ec04580af0f0a1e4c6e5d5f307ed02be6bc808b1b2659346d2813b025e365c6b08d0f08b2467416f8305015e096c6cc45bf9b56368c2148d451b7e340406785bf1b9604cc09a8d97299a36926e5c26d1b220a1c6c981c5009a36ac10c803b008a15dc2bd87850f26372c6bc92c52b95372e1438d9300a231fc6b087d31b6f0c841458d9c8b7f368c6df8d01019e35146d5842904da364410c803b00a20114309861b0c1616fc349911304ee242c6db8c7f1ac204a42bb857b258a236a6dbc90b1a0235146bc95870f2a1e2409a8db69b7f15ec2bb95749b6f59346d247cd9b2e36ac38487cc84db36ac1368d97043e3e046d184290aee15f42bd964d1b4a04ec38487cd14563264680824d07ee164c06784591b42013c46d47cd8c26182c2df8693069509b66d58f811b4615dc2be857b045a54ccab781f305be0c0c6a2964d1b4a04d4aba8039049a10a430d860b1a0209e406787cd04da0a1c6c94d9f8af2558458843198c2615dc30585790bc6460434a4089800a022469883189aa30e3c0f943198af20c646d084871aa102260028577011234c42c98da087f715dc2c98e3e811300140448d51030e50747c08e4f083e0fec30980bb0c36367c6db9349054d36de05d86130c360a8a6cfcd550d8e15e43598d9f050a373ca2b8dff0b9a36e418a82ed15d9367e01c8e4f009202ec6f19583043a593472581350f121e546c3c5770af60fdc22c84812bf2344a648c5770af232426b5c41d2c4135467c08da299231a2c8fe4089800a34c406485770af60fdc22c84811a0202240558c910f2134c60028a1b2a89343e2bb857b07ed33063a9855a99231e7405e4b0b8aee164a4a1c31f1285208e36b8c908f8f014c07d8e228823305c0ac8ba8800b00146a8860108211eb635c86c500a6015c28445e7881e0aca208cd6b000a35440c384111b3d148602893a2886310ec0a44411800a35440cc819f1b0e0774698440f8aee15e466043d781e6477219dc0f32b5507f634385e283bb014483b40eb8af215ec1eb4095a1621482002c005012a37ec083821b042e37842e68db6800b0cec04a8dfb026600146b580ed03ba343c0fe810d0f5a03aa0fec0951bf615dc2be82df05da0bac6db8e1104de07da0eec0051ad603b4025833b1c6a02546fd8133020e00e42bb857d019e03ac08682df05da36dc2e6954b03ee378471d8dbf0bcd03ae076804b1c6a02546fd8133007215e42bd87a30f521eac3c584171b7e106c719841109c6046c18f93031b95001619d8e35012a37ec099803900a6103c21887a903fa001469880490f0a1f1c5858db705da56c40868d8701d6003c0ee8e231a1e096c4114e238afa15ec01f908c96170cec71a81fd081e02546fd8133000a34c421887a9020e1b1c3598b0b05be0c4c08680ef0302361a585c095020e17346f080491bf604cc01c85770afa552c0fb8e3b0bcf0934ab54005867638d40fe84310f52103c02980951bf604cc01c85770afa179c6f080051b6e010c63f8d8701de043416f82eb061e552c0fb8e111b9638ec126826f04da343c3c987d0800b10c43d485e71bc20cec71a81fd081e014c04a8dfb026600e417695b1021a361c002800f18fe1e1401f87c71a1e095c0ee45e780a602546fd8133020e17346db82ed2b6204346c380eb23e231fa0fec0951bf603540648de11a6207f42f3443186761eb421845e7850e372a218c33b1c6a103c04a8dfb026600e4309860b0f16013c02680491c66372c69885e7086210cc71b8e3b050e1c246f086930cd20d2a2f3c039067638d420780951bf604cc3c5804f24c638ca207c417084e106c81a8e36867702546fd8133020e00e436386b30676179c6c380ef081e0b7c18a810d0b9a1ea46f08b0b1a620124063878b078a367c07381c3029a04fc8b04b0b812a041c36386b3081e0c542e68de1062637ec2bb857d01ba0f146cf81c3071e01fc0f9440f812a37ec2078d9f273e103c6cf80951bf6388c5858d309c470eec1458e229617103c6cf85e70336361a207c0951bf6103c0fe93491b95103e71c8db70bce361c07780951bf604cc207810d0f521e5c6f08b0b1a1e095c3e84b0b9bc202546fd8189161538e62f38d8701de) (q (ReplayFast.packedGroup 6 0xf4c27384070f66209c0078200881f0fec04980c122ee35821fdc3d7038207f416e80eb01264d2420783fb0e12365a1fdd34903820b740758481030e0fea384c5791b4a36ac9708709171512060c385cc881f4d2497f840f0c190b7635c86c505ba1422207d349038202040a295530b9a03ac1fd840f000235bc26c8d40881f103c00085771a8e13648588d5b2ace1614642440f9c060c7c6e843fb800215dc2bc8d47081e50cc1fd8e56881f000426c90b12ace2d8a1ebc1fd037e033c04980c10002368c72581c3028a13646aa41fd87ae06fc06780931b4605340fe43fb8b0a2dfa1ebc0c128f210ec0df80cd012603046ca84b70d1a36b216ec42f2aa506fe0df80931a020b7400083e1029a496216ec09303fa340210cd213000107f606081c2837f024c0c38d008127032c06280932af233e40df8cfd2c4a066467f41bf8196024c0df9579038234640628cf9050e34140ee8d110b3e08640288c7f03f9086600085770af2010c4fa85851a0507f6065809319fe024c06581bf018a33e4145819d1a19024e0698093037e1f4c0ca8e1305160edc7124093837e031404981fd050a34bc10c87c7033a348210ccd2f0342347a0fec0c5012607f40ee8d33000206fc0e08d3b0afa15dc5158d250b0a349c2cf8219046215f42bb8a2b0d8e1acc69e868d10fa50d210ccd371a7615dc2bc8d2b0e12335a0fec0c5012607746998001037e070469d857d0aee28ac6928585007e03042bc843b03fa347c9a48d270b3e27dc4988d2b063e2dfa0fec0c5012656ec69c4093812648940df41dd8af215ec15241c1887a32420dfcd2928ce353a044c5770af207f2004c41b0f15001620f878a80030014b268005283a0004004821303ba02240df926903b906fe0df8dc31ac6067c0d08d27051637220dfd2691b8649a46d78cab1b8e0edc6e4828525fa35f40cd828b1a4d0026000820b03ba022430d85770c1615f4004953303e60c0c70d81bf04f20edc715942d1aea067c1458d3a837f02240ee8001001254cc1818e1b0aee15f451583c31bcd00269348dae800307740028f8125de022402285770af600047258e5701a606fc00495752ade55141fb8d1502f601f404184591b1a0664ae58d6f0f360f5c420819321a612ac3338669057e3792004c0011b3e39040ee8b19011200147c08e4b01a6395c97785770af656346ab803905ba1e143ca87a507ee116424080091a2906fe00285770b2607741968219190e000468a8089000a3e0472580d325de2c6463884592a8a07046c681bf2b9507060028f8125de000410c8d1503ba0cb46438b1918e211640448e4b01a615dc2be808302f656343c28793016209340f98dbb04b60604abf4001811200040e08089000207740028f8125de367c58c87cd027215dc2bd840f00721e143c983f7000a3e046cf80890abe393409c80450d721b1422c84811a260fecafc853f1a6a014463f85090aad103e04480010abe07740028f8125de367c58c8139065a15dc2bd957507ee35946438d1308b20256b008784800300142bb857b258a00147c080890aee15ec58580051f024bbc0ee87cd1b3e000458c808902720cb42078219190e02543c280670f262104ae5885d1aa605ec6c4485d9f022174ab795451aca05ec03e80830956121c6bd8d210cce19a46bf82bf050e09340ef8d7c90bb35546a184ab090e19a468e92cd1a91025658c808902720cb46438067108221744068094881f00147c092ef03ba1f346cf80011632022409c85770af600e43c280670f261e94420885d101a0024aba8095811204e40028f810af2344c68884ab090e199c3348cf91a0e036c11882bf050e0254207824d0022341420081df0baa4b0c662400981120014ae593db015657e40438009021a0de4aa2807d017e34840c08d2c80032c640448139065a00147c080450aee15ecaa283f700de1204abc8c870f0a019c3c98841094a38fc68995cb1b1602acafc80011a6a139c63f8d6c990f00e401d80371b9a33ea58cd2691a1d2c2eaba95788f9b00142bb8593011200147c08e4f01a604e497785770af6391402782191a3200dc3c287932a8a0fdc03e8459015657e404380bf1a7508666df800483bb00142bb857b043207743e695751a311f36002821903ba02247c085770af60fdc2408d151a263424384855f0565086630d85770c1615e42be820b0f9a087410f8219042637646d98dc503e632acac847cd841615e42be8e07042208246e941dd8f9a022458c80051f024bbc0ee8e571c9e381c04480cb006e00142bb857b2a8a0fdc2c9807d01061164722804f1ad6236c41e953b049a12ac33382be83bb00147c081dd1bfe1f3404480cb006e2c649778b0b1bfa013c16e883d0aee15ecaa283f700fa020c22c88db095609341578667057e37620eec7cd0112032c01b8b19000a15dc2bd8c8719ce355c1fb859308b2390416e879503b935966aa817b1b15321e3e68089163200147c092ef1616321c673c7090565321e6438e408f9b022458c80051f024bbc2bb956d1aca55a43e68e03190e164c7204c87843e02240658037000a013c16e8795006e1e143d285770afa15ecaa283f70106116405588db0012093408681f319cd1f3604480051f0255b406580370d722c6402286c50af2157c6ff8709043e0fec6cf8e3f05ba1e542888d872a8a) (ReplayFast.packedGroup 6 0x1cc022807524d61d9c06b801b0c9619144c1807707d20d0c4ab83332179006e93580d7002e1cf400e87270ece08f402d86cf0dda1c6401f804304ee562c154836b003601dc94288d70f0214cc4ab401b80e60104021804500ea16649a985b9068a24bc19a8f1f0e1a382485e904105ce006a06bc23d002e007402d86510c4e035cac5836b0c05035e00b801d00b61b3c32586451396005c00e897f10aa232c8979515129901de290890280b7005c00e86d900b6243498f88cb13fe269202dc01d0db200fc021823d24d60d2c313805b10aa1cac4c4836b2a3d016e935834b002e232c897951512b5007603b82990f66016c03b8299072206ec00b86ed0312035c00e890305c623dc03b8299002e152c47f91470e110b8e171801681af0a6402d8077072206ec24080d711e51206a3180168377062400b803f008624a44768921047a49ac3258277003a24bc15481bb123d0e4614c8077002e59bc1c3839111e6191c47741bb873e529203bc29900b601dc240807500e606ec16f834503b6010c25d833506f240f225dc043066a1ce482041bb837612062a88988837706ecb378551124106ee00b855112420e1c4b18647127901de0c4805b0aa225fa02dc2990312005c039807100ea01dc02d89fd0dda153c72c89c080b7005c01f80430376256c240890d047a49ac25d805b0c9209dc1c8865106d60aa45608932890306ec1f4807500e60d0c02180450f8e120449981db207d1f1e02080430f8d06ee00b81bb26161b7443b895683770fa403a80730686011403b926b037623bc199852d216242ea0ddc07500e60d0c020804303761f1e1c980f883770fa403a8073068600fc021804500ee1f1c48e8333207e3a4c12d852d216206ea3e3c043008a076c216903e8f67035c4864299853228723cdc04b25a909fe169827e8f07076ca324735a28a454c39f4709934249ac47c45ed8d4648fa299c3a306660f1a290d26b13f113ee313873289af06947a944b5837a3ff2240c42d12660cbc4ad442d86660cd448e440f9f2a27247a64407837a0e7493943fbaa5e14ca1f9c6d90be10eb63c191e283fb0dbca494017802e07f21b0c54d09650b76381944c802f005c16e82b3023a0b7603980770a5a01cc0388041008a070c0de94c085273e6c26c8f06802f005c149896912b6278c4d282dd00e601c403b852d096e0b741a5849700e601c41cd83610ea6070c0de902686c3010402290e921e2136479442dda4d61d8c4868a1d0db21dc44ad42938da60a4c9358763023a42c414c930b11de229c46a877f05ba24f48af893e85bb18f401f804511de24fc453863511aa48e43bf8945089e48b4241429385264c2c4ab42938526047214cd30b12b90a4e03980770a5a0a4c2e483d7261625340c4895c852714643b7807300e201d403b81890bda070c0de902c803b0e2c02d401780ea01cc0fe8343075e4f4c16e838d002e257449c8a1d05261b8416186f300e6010402280770a5a308485892e31c0a3c7485d8e01003722e426b878c802f0b741c681fd0cca0ebc12280170036007403a807703021cd48b983610aaa0a64206876f2d320a8c10486891d1d0d860fe82dd030245cc12283af06d21b1c35b838d06d6010c02283d718424fac465921f0aa618f42cd9379088644dc1fd42dd83fa0ebc9e98245008601141b0836509861adc0a8816705ba1c9c1d683d71842154c31e859b07e6551c1fdc945139a2afc4df43f38c5a18d448143d78e4e1dba1d6d26b0edd0b7616e926b00b61dba16ec07500e60d0c1d6829305b90eb6332807100ea1d8c15f94f885bb257449c891306f25d6a14cc071002e02fa149c95d12720cc450e41fd94464c2c4b041bfa7f20dcc3ec41898dc625ea0bec8cd297d035e1ca805b847a1924ac5405980aa014430f8615054d000e0248eaf009a3d6414b8f77050e3d7c00183b51edd000e00180491d5e01347ac82971eee0a1c7af838f077a0ee47a98f6902965242001c04d1eb207f48ba8f5700923abc14b8f77050e3d7c001825704aa39c47b7817d03123d0c0ce8f528007000c0fe80491d5e01347ac8297037e1824a4589091216016448c87610e06243c27d85c11f150166026804f0969000e0268f5903fa45d47ab80491d5e0a1c7af81bf0c1e000c02c805b1ae635c433394190c7a035c73882570fbd07f60268f5900923abc1438f5f037e183ca458d731ae216ac7c581fd283218f431c919501ae3d5c7388257120a16147bd8201885a0fca0fed48b009a3d642d58f8b00923abc14b87d51eee0a1c7af82010cd23e0c06e842f096d06fe0248eaf009a3d64a458d731ae207f403e80db01ba3e0c149829705323ddc31095ad25223e2c34987d5037e08060db83ad143106fe0df86691ebd07f60248eaf009a3d646b98d71254a02fa0dfc04d1eb201241438eae82fb09540be8f6e81d706f499c406180020f846ae400f801e0644007817f001e024c36286c7020a0184075818b001d03ae9868d788183369426c8d4480bb369402e8d4480c300fc2be857b0a41017626c8000801f024c00083e1037e03340fe800f1b2a061c66e400f837e030c04980c107f6003c9a491771ac2348c6db8d92801f0fec0df80c301260304007828722ee348a007c3fb07ae07040fe82dd01d6024c02e806100be0304000840f22ee36946c992e11b42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c347498781da30a24c0c037019a1e2a4aac0cf2b95253e1d1928127e90d3e1ba834e8dcb034c387870b0dca4cc22fbc5fb0bee27ba495c955111d1ab6356888e921f087c4c3490784560c422ffc6f9111e206438c84bf0a6217ec2ff91c529ba2372447c8e3283e223c8368b568fd70e342a942e58ade0bbc17296b90b151d3e28c932e8c8b10f425c4383870659a412082d3279a19140f796d285e31b7c0ed87eb05e222bc1de874f0fc923ae38d9444909b03a4a959305096d1fb6829904d0b3e40da17bc8bf2352475a17ac5911fad007600e89c305ee153c505401d85ee282c3f6884d125600dc01e8447003a11ac4178847097e1b84baa401d909a24ac17a8ba305ee282c314862f0c6e280c4f98907072a58e450684bf06da0072426c2f517460bdc5058037007a15441c98981109a27cc4ed898908ca12745019639141a281c323894e909b0bdc5058551130200dc01d890e85eb0bdc505838d134a192417a8551133a2604475862f13e50bd617b8a0b12560bd43f6c55113010bd617b8a0b134a12fc3709755109a1fb4421921f04820e3401d803922de05441b382c1140e0cd417a49a5920e0bdc5058551130218dc4cec2f7141600dc01e85511302111c2358989905e211c2eb86d3140d23ae16993c08baf12fcbaa42f791d6241c1be82f7125623ac4838635133a00dc01d8a9f11a61f6c130823917465e8c2eb89c285ef1b644758907007600f401c837f229e234442387e905ee1aac26f48eb91d600ec01e80391312260436c92c313e6090c495837b27d6234442387e92eaa1aac17b4989933a18cc4c491d511a64f1a4d0c37b2715262601b803d2da9260e1bd8371158d1f46066820f24021f424bfd59505de1f2c3d487de802f005c774497b802e42b21a6c017069925a600b968486bf005c1af4963802e32f24b0c01719d1132600b84c892bb005c958440b802e102a4adc0172cd5256600b91ca92af005cb214243802e090a4a8c0172c3124c600b8930929b005ca534949802e47aa4a2c017275d24fe00b929a927b005c8ed4807802e201a49dc017253d028e00b80a29273005c8d8464d802e1932226c017089924ce00b91dc899f005c267492f802e462a019c0170065021600b8084925b3a5c12b90469253028422b48b3848a1c94b4c82a7053e026404e868311661b1c14148ad8ade1b7c16188ac8d831b1435d86c10d6a2f5a492d2ab0356068c7aa48f38dba23ca004c04f0011218638d88608c07052c3014923809e35aa490c2d313d91fae1b787ea8f7b1b243de491f8076394a48ec6f3216d175e36c85d68e2f1b6491c46d78dae1c5a178c37305e1244e36993a08ac71b742b1490f8c5e4922486c62f2d6d20c636888308fbf04a43ef490b81de30a20e5c019039524261be8bee920b0834afa42dd8aaa0b72038c76300e1240e00c935e91ff006499d48f9803252a2188c01906210c5e00c83168627006418946e980321ba2001c04b000523de2aa8aa691e71d8c54948ef80325ad2476c6ef268d1c5e38b8c92919b138ca3648af858a4bc2352c6d50d4921f631594e482b71b540ad48778da252da42ec6d12ccd2106376944890631bb4b304827874659e230ec6190c39203631497328467005c21f82331c911f7e076810c8b1f00642c7400981a600223ecd03321f6068c77e434fa46e1ffc16294a10bea0d3a3e9c0170c3640823e6c1bd05591f1e0ac93ed23ed1ece38297768e13068c0d58f4e8dcb04e409b870e8d873df42438f828cdb01ac03481c2862b006418a4603a85e070a2c3c0d922ed152e0a0811f024613fc07f453384b21f42290d293017e12dc259809b0cbe584a04ac037012913560de93c50911130601c80371cd512ee37885152325120632988911072124c4ac442d90fe1fcc3798331232e0c942dc8ccc87231274957921f10da433a0dfc6df06e608e40df926f07722522171c0170d8620c491742cb84720dbcb9e42ad86de52fc19a947685330a6480d83b91ff90a661e294b884ff006416b831684a342c46108511178907d624e8493175d072e1c3915a837709cc13c81cb03e9062600b80532461055636c92e881af187c2414077a10e3a3412d903a80eb1b7c9e84073a7ce46ac8f140718c761974348405b889246fc8f1404587d2440a021d23f236e46ea020cf111e62157c79940358ca219b200ec2512559006e8a792412291005e00e801b002e016c020803512760554465912f0e7e24fa01ac041006a006c00b801d00b61bb4122827f123a453c0ed88d30982494c49e858727f225442e485790cc6255c8c282e11289010600d801d06fa016c199805b006a007400b928511a221fc38c86ed003615bc021857f0d9e1c9c97a870f2d46010445782c1008a1b94374892d124631e41708924808b01cc03a8342808301cc020804500ea135426983431e35010e8a7837f06620b0c9a84035802e007402d801b0d9e4c7c46b878111a221fc3f9837d0c6a1bb401a807100860ccc1d1963f252a14cc8fd83c9085604e410e82ad0ba60b2c406804b00cd010e0218045129a255c31c8599291a16e4216870c80e301d40398343002e007402d801b0d9e4c7c465912f049a1c9c39e80710cce194415795150ece0afc0eb907d127609fc216403f87462dda00dc01b00b64c2c477401b802e007402d87270e7a) (ReplayFast.packedGroup 6 0x2d721fdc4bf07f52a6654c90669813189c8e88c0886530ca47f64e33888e0552194c3291ebd345668a8fec9c5747848064e2592a20c5a704cf610342422a703c0c5019639a254cc31f1efd128624b84a1153135ae6b590289c0b113c2ab4d7b8d661b1c362893a9abf4c346af4d539c1235ec0cd8d529af73adc0cc8eaa9aaf355c79f8eb703563eda6abcd571c0e3aaa6abc1a9034a3dca463c2cd118d2d766ab8d7a8cd338145ae81991ab636343348f8e9c471d54709ce0d1f3e3d540d3901a9c1b38347de81a11e8938360ce913a9adf35bc7068ebd033e3d12708c66513ad38360cd81991d6138267a78ec3034a3e626c6cd8d1f4d381e0d38ee49c0b45fc7f74e038a9a5baa700d0131e9e069c7cc40d78c22035a6ffc53f0aa537f60c88d2c9bf745d40e7831487730ee47f24a1d8626287407c41058d8e1b140824deb92a20c4a21bc4372d4934567af81991f491fbe3f78d149b9337346e44de7861a09da112c225039d3796305861b04f535fe305861b04f135963079376914b18244524c278b92170461347159aca35fa389c32f16ad1a6e389869b0e29336e2b7857119b5378e31286d129e6464a630c65118c1376633282a09ba72dec24b8b5884e309c4afb4dd18c1e5dd268fcd1f05652a1e543866e9b9b373485a83b7214d33ae313862b24ed336631394fd1ba12fae5f58ceb19b1374636d8c089b6f00e401e80371cd916b62d694691b6d373e11381ce9b9b0eec1e090cc9b9706840cf8ee49aff35fc780812d1e1511463338451092e44f26e4d0131fee0ecc8024dc580565b7a6d9c35d0d9536c67e381991f1534666f5911313f9341e00082731a0e376c6f38c291b6124ce80082b2881f34642074105820a24ca6a0c57b24e91fbe6d990a7078641d22f5c5eb0bc608bc3f74d159fd235047fb47099d561c247b9440f881e345475981ab1e7136fe0cc81a11f7535960988d649b6f15f43654db387820f148404da180aa08940424d9f81b21fe26c9cfef1dae067c7b04d8d9fde06647b04d8b893a125c4bb4d898abe4262492c9251dd6406c0cf8f789b0f033c0618ef48ce73d040d08fb8859b199c33982cd056530060698c009aff04cc09881291e9135f6ae180b89a33345468c81a303423a926bdcfef210e0f0483e4d75a31258726b9cd73223e107c8854d738852106c88a4d71845608c407c4d6d9ada3b0a009c41f002535be7cf8ec9034a3d526b6c709202535ae77a819f1f09359609b812b1e0530060628ef4859b170416646739a3e172460040e3886a038a338c43f0a5517be33985ef0ce1040e83e8fef0776422a071c0e30205355e1548d569ac73dac7d881a51dbd356e7e1902903323e126abd29707860efc7fe4d45826235126aac5eb142202126a9c19f1e7d353e38291749a9309640584bef84ae2fba6a3c0ed02350f7612c83dc9a8b04d40948f509a8704ac09c8f048207570c0814005809e00126a0c3bf200934f607184b89a77050c2954d3989ce26da69bc14d2b9d34d621095e89a5f1d4c3b44d2d8c1618642414d2b9ff63fb41df90088603006418086ca81c309a40704d29809a012475f4d279a4e34a410e820f20b534a66939055042641ea693c211043e086c82b4d25a0ba083c83e44f989f21b02691c6210a8e5baa690c51526e92e3e25f8b8e925712fc4954d1f8696347624e84971805346679e8f95033e3ad268acd15035206740d38ea69a2b103c0cd81991d51135e68984d703323aba689cf9d09ae3b1a688ced71f4e06947b04d099dae121c848492d9d46121c797487d842e086c81d407780ee3a2449647d784720dbc93687d710f934162fb8a7e99ff10d425c4cfd8e022262456d3f50df222b446e47c7888e1f1a410c62911224754231934d0cd50bfe36d915485c71b1c17141e580320bfa0f1c66313ad017e3b190da80171f7c3d487970f9607940f1805f0015113601c9576881b0364b4a840c80271f3c41080128513038c21a95d084c707241448055087216448ca8263089a56f267dd2cd054d33e61ce91f702b25cd23a7c6d30e9d135e0cd84d6839f073c1044a77892229da674c55f1f8531e624e8c7899cf3ff4863855f218533362c894d4998b21b42b241158ca6045265ec2c30df229fa649c159264a4f62648d0d724e2437a643c6dd22b245ba63fc2391c192c5e36e86e1162d170e2e1911c98f3124c53a4c71a1aa3c9426c90e0910301d444091489853096c5f7c58513f92dfe0fa938d17b507d60fa8b9f092e2e6a5aecfa71f8619a47e54b0b84ae3a52553c6110c12558a192c6f906492a867a1819f1d752a4e56682c31659292614a92930c411a762f9869d0a61291e36d83751f7d288e1d581591491287616a81f2943321bc8af4a0d90fe27d2501c1bd06f644145018810941751dc9914805aede2012503cf851d8240a2501d23727d527fe1d281bd26850d36229834c8657159c195873293fb291c9858aa093f305d47f741bf858a06fa4fac6d316b927ce8588f628e1f5eac95a433186621bcc38749ef8c52127433949ed87d24b0473a482787461be41b882c9104e5184465880493c702049b049dba32a26fc8ba49cd9d0a407422f9028939708bc11a8314939318a424e9382938718cca6492ae93835ddc50449bf8bb621124d2c6dd0dc22c524cec231045a09ca4c4c63b0cba)) (q (ReplayFast.packedGroup 6 0x3c8e79182ed208922961208649114a35943104ab7956e0ccc57b4f3397ba2bc20ddc64b03753cc65a3849116ad3126609849118913cbe39c90049e530cbc19a8b6284c3076c31882609e4b0cf48544f1d8dda0cd4162839f0d5246ca662c2af0c562a1e543856698830e6c19796ec9817224c6624b07960e44625fdcc0b17f612746204c0b892e302a55cd30b15712dae9858b6a9e3743742af90089e233a3c5d14f0f8922493a198c6d50661010e37686cf00853c2e20d913e99c330e46438ce09bc7378c55c833315fd378e19a8de29e0f393c6594de395fe0cbc5b74cdfa6162d32633c1d30b92378a5f5cbeb19bd2cf69858b3c89cb0e6c272470b8d9e1c2a5adc3a31659139636784e4923b31ac9858b5a89cb0b242728c668be3198c10385b689cb17c49f284e50fe22472782c2e304953c0e1ed8928885b0b0c21644818c521202774d2850e5618d44fe46718ce21a3a773c4711b5136fe32f82bb2d0134ae6df8d2a9dcb1b748b44e578c1e18543474935926a48f254bce57152e405a6dfcdbf21560f148424ec58a32310a761cc571a8a3c3a75fc03926aa242a75dc2110436416275cce0701863b225ebc01917ad34b600083e11a593ade28c94da9d5b278ca564e399c720c240fc4e018d8e326418b4deb8a2237aa63ccc791c0137ae28c8c0c8ce719cc7cd9015034e3d426e2c9031b8a37aa342c6851d5a3dd40d28ee69d5b069c0d48eac9d6b26741398eab860e0d12674cce91f3d3a76742855f1d39170e2e190328a6714cc7e247b581de022c48587a30f521ed43cb815f06de561a549ca931d564052631cc6320653ace21a96a49d572a4c7cd81a91d891a1675c8fb903563d02141d2930d0a0a0a299d09b21c6431c74f8f3512164ff42994ea781ce45da72bca971d4d36fe1e183c120f12a5e54b8dbf1e851a2e074868b0c890ee672b8fff07723fc2397c72f210e0edc8454c7998f206740cc8f7298f33edc0d08f3e952f06740cc8f768ce74e143394a9395263ee40cd8ee6952706740d18eb8859b0b345494a6794ce31e454b4d3d887a34f21fbc3f907ee020cad44ea9825e04ec7a44e87826e04ac7b34b0b9d0e411458590829d4f3e740d38f52909b21342584e8b80fa4fca2e0c5c117453a1e7438e8b04b640e2743c25904aa3a1a752c12d1ea10a3e31a828e9d2b1b3ca004e938c220a82744c6ed29461c3239ac5190e6939ee1ce8b389cdb095c7e843778c6a0dda72cc7691add12b625784ad0109019604080649caf395c1da83b31fc5395e83983bf1fcd2abe1bc8aae9ca72ee42488ba89b5319e46d44e518c1e185434a473fa67e1cfa727d30b16e538561878e1522e939369ff8c389c930bb412b8a2c9c8b553461543198c26182c18c868e8f9b0e743e64d05897e3412290c0dd0a41383632e96809b531a043104d8f887e10ec3494ceb88765852630c43f08761a5a212c001084a10647224c11873a0d3c408910497bb0ccc19a8ab48813102467b4b5393b20fa44be4ac1874a1ac2550c1bd0d31249631984910655231e0de83a5118d1ac696c86b111ba17ec3a248c78aca1dfca02469d8e661a74396471588e21a52366cbdd23c51a66197894e8bff224c4364599874a1ab2278c3a30bfd0b3616482c515710a3e31689fc815f02bc14780111c910a3e05786190c162a8400083e10b5e15dc2bc86670ede394416689ea815f0a3c0578667072a124a06dc0db251e0a0a21bc4370346304221bc6991f750a3e333876f1b1e0a3c057931b154210dc277855509e24b340b383b1124913c66ad8d6f05ea0a2c1d28e0d203510de550828f1b1e131c39180af2636059468992250c1e185421b917b1c52014c27981432a520d343668181015e4c6c71484f109e61f646d48c6115ea050c02982a906d6447417a8451158216641c48ceb1ba649fc5a94599815e4c6c38a8397087e099c2cc88c69b1f154c147c6670ede0604057818d051e1c0c964866509de1d6c1458d6e851f06042a680af031a199c2ad8e4d0516036c147928f1b1e51f42494e4d8a9a156c0c687d91c920e241d84e49815e21d633384938bca570443a852c85eb0bd42498497180d36a614682850b6d344e263875c98c7067487d4c11833a3aea550c66729ee02ba4aac281051a188238ac2b7072d19a62d78552815f063405742f5893a124a0f2c1e505ea069c0d48eb085eb3af40d58f4483cb3bac7bc81a51f7902be0c080af032a19a421f81490cce58c4608814f0286318c6ad81e5093a30820f2d16705e907360f281cc89af135c5508d12898346541c7830e87f705641fd42f58e2a13048148fef1e263ff47428f9f1eaa255410d804b0f2a34d43d3901d2b620bd2334cc63015e06040c68668815f199c0574d8f9b1e36a2714d4eb206519a633484ef1c91318e3338c6289ab0e9426a4d47ad9e402226bc15109ad350e0948d4698af04c46a147d38d8e1f4a4bdc8f712f52b462ce8ad089930e14264493d86ba24f204ac0cb0129258e382896292bb192c4ae49578c3e255a249cc57092630926c7ce29033a363a14ccfcf04ae39ea081c2990205392688e9125213930b67c68fc9034a3bf2613cc27185938fe3048611053d38f686e90c10782409a15bc2b9056e021271dd1cf0cdd38e650e81f89c6f40cc7e481991f1930b66168c2a9b6336c48184e358302) (q (ReplayFast.packedGroup 6 0x153c2bb85790bc6359c2ad4095800e061c04a4219887e052204ac00700020f8430986190c36182c2be8095032205ec13c82190862148c0a48dfd010610fc6c785531036303c3b28cd08433025465d8007012a064400b82190c36182c13c85ad8aee55bc70b42198c36182c0c8827902f61b1c2bb857d07de08648d18229062209de27587d08433182c2bb85790bc6184c34a81059a5e08646ce8d95076a366204ac193000f001c9b880950022001c36385770afa04149c081f3062e47bc65d4105812a001c39c839323de54c204ac0070d721b1436386bf0d66041404a801702ea062c13b8d3b2b9224ea260c1331d7d09de30d860b031609e436385770af2178c0fb83171a650416003809504ee041469d84c103ee35fc0598f5083ef1b1c2bb857d1a9a07da260c007020a182c30982770d26363c04a80170c361b1c2bb831704ea3aa469941058ede025465d8277012a005c00384c11ebe35fc059817f29f60412260c60b0d8e0c5c30d8d0a84ef025400385770af210fc1858cba812b001c04a8277012a001c26085ad032a06046d245ad800e184c305814f0ede363c29644c1832a334413bd3810b5902568de80078c361b1c2bb860b0afa02540308017000e062c13c827701820c4c0fb83031a0e2fbc1df8d4b00010c0e2bb85792bf6286c2f440c18d8e03043018f5f062d09de30d860b04f21b1c2bb857d04ee0c4c0fb8d330afa186c30582790aee1b1c18981f7011236d213bc6130c161dbc6cb8ea70d25001e04a8cbb000e025406086c700223d7c18b833c8433567c10c8dde818300446cb4007812a32ec00380950c36182c060817f04f23d7c58c8d908183025403081970c3634bc3b7805da8ce2232003c46100c2025400083e10d8e02247bd91c10626552c6ac805d1842001cabf8db904aa337204ac0610b5e36140ee8e41032a0634680846103021ce4000803d0aee34bc6d5855308b202546d284c11a4e343c3c287931a1a03040008feb09b24d7204acd0108c200041f0861b0aee182c18182771a3202549348dc29b5715346d58da51e7e16b26d2c61b0d8e182c13b8da49b57186c00083e10aee182c181827722ce34626c2c7390c26182c349876e9a1b3434ae58d848b5f018439c80891b5606540c685ae9b4b0c54531c61b0d8e34bc82145af9eb2022400083e10c32182c2d7836b0c2634bc3b48737184206f430d860b04ee36948898a62815b1b1c18a80ac9bb755bc65d4dbd876e38ba6dac4eb10cd365e36385770afa0fbc18b955a9b0708c435c86c50d8e1afc359942d051624ea6a8c68f015935367af83128633020418c85e49a2f30a470c4d0b84ea3542664c36f1599219e363831310ce34b400083e11bb635346da8d0b228239246f94c29800215dc72f8d17185236f2629cd2d0aa50ece0008db50b0a386a09bcc531b3a365c1d98d98801f005c2e68d590d8e0c54000803d001e04dc0829349016636bc275878b1b3235346c187a919913d460bf81049c97005c2754dc1aade06446c0cde51a3700042bb8e1f1cca346c6148dc09aa313ac70f4d339a0e13ac5f74d0384aa096468145ad80020f8435c86c50d7e15dc2be86b31aa216b2668c61b0c1609dc00083e10aee33423d2cd33050e343a003ce4b000200f404995692ae236e4077810d0f521e943e58007042e3602003c0070f09352eac98d4a9c2f341c5f783c31b21371e118868d2d351f46000803d1c2e360c7a88d0b1b6a376c6e3842304ae01343e84dbb985236e26c8cde5000215dc6c84db99b76157c6dc430380020f8435c86c50d7e15dc359822d060616b2707cd0707862fbe00085771a1636d45f78e1a963305fc2bb8d070786000470b84d91a990866acf83c31c1d0256000803d163239043c28793043202c404a90ec9a03024c6ca80cd1a013dee6ff817f1a5936ae00083e10c32182c6d54f7789fa048a7b3d59d1a013d7e00083e10c1615f4116881a92f300042bb897907d226d26afc0531abd3906720800089d713aca2894529ea3366409c8e1696233d445888da49a67013c0248d329eb315dc2be954b071e0fba725c0010842108c7254461ab1a11827abc28b1af536ae39c86689b2336446cc8d01185236aa7a8c13b0272365a7a7c06f00d212e26b3c63b29e9276615989d90b7a2772668d1c719a227f269dc6130c1634ea6b0c6130c163d3c348453780de01b429b4137826e365c0968d60826f04ac09b8d669e9f468c34a4f499d8a12446f54ea58cba3a92531cf490a2a298c541892514e53d265558a79124a29b278dc44f1e3519c60a194750ce13c2e2438f0a8e2b18f438a86209e8b18e48ca4d3b89de34ea762c5111d893aee9f7875327ad349675d8d249e773cec0d381a11f253cee7a4819d1e7534ee6c78d3a99d333a47e24ea988fe54da752c697291e1a52720c41908463902743cea91d0e3a947fc40af815e148a7a1c65d0ab53c061098004999f1bcc78049eb842e087c82940ad93d6333c0564f419c0e3ae47424e9d9d3a3a7a79fc08300f612ca79ed5c10b853cce30892669e3739445be8f2c88eb11d4b684bdd8dda1be45ee4f018dde2e326a2cf1b21c1315e62b8d4497bb1bd45c547139e662f743894ec395722bfa6a2cd451d8604bc7804f39a7c2466c14e4ea982723aa2736ce7d1cda3f92452c01111493b6e02780491db5) (ReplayFast.packedGroup 6 0x530c23447ad951a436c57f47a5a2c6339238ac2450b591936b128e2885370a6c326400180021c523b2c0011dcd1b2e0008e3885070004141430180020c02363c00117ad1b16000960a8d7f00046d446b9800225520e6c00103991ace00094988cf700047014271800209c227cc00109f119c60008d228cd300046ba464d80022922131c00104c5152e000854a8c430004a9645218002148230dc0012095186600096ea8c270004a09460b8002548204fc001013d17e600093788bef00048c345e78002279a2e6c001230916fe00094188b5f000447f410180020402184c00106110bf600082fc8b5b000433d40ff800203fa2bec001127915ee000864c81ef000407b44f5800213d22bcc001231915de00091908a6f000431044c980021b2a251c6350c6629c2250cc0322d62d1a249d1b7091111d69858b8c88df22e4372446186e22012229c1250246009c03c80be886f0004390874d1b65109632f932c87df00ac0188453099d0a4e1498f96876718fc11e82bb1bce15ca1c5c119240e3d4a19cc651067213ea05dc0bb27c1036e00080da86330e848a84303a6b640aa172cd53051631e213bc6ed0e1906a613b84371f3a06a47634277886e405a114cf29156d08661b68f1c83ef0db462041dd8a322f320e0c38b1d7504de0528eb8820b1bb46674097812e11d2072c46f1d65030625184a0815b006426440a38e3622b204ac6df05c9024e32f88b280c3018453f4089807234d2030c5f90bed005e36e89ec802304fca56400f8b0a27da003c0f32c050006000866d000d0006003806b00de14b4003853700da15f42bb800f002207cc02b805300d601a403780010f5a022439c855116a625e46be85bf1b22005c7a7868d1c1d005e00085771ad236ec7b3400f800e01ac037852d001e0224136800700c2022408280168113001c3d6853700ae015402985791cb635dc6ea8d391c8d0186003818100a2357a007c007001e005c6979366802f14dc02b80530d721b142bb85790fea233c72189b9136a26dc2de8e5e801f14dc02b80530aee15e43d6953f136627642df40078aee182c2bc86b3000e003c00b819103260184008873b1932563c0088d1680c3001c00b806104da3982030c00f0322024a00bc00f030e003c00b81910129005e00b800f000e182c359821903261cec0448060802f003c0c38017001e039404ac1931bb6186c30582790aee385a00bc0e50126022400b40938d8e1acc36280070d72003c0bd913318a5005e072861b0c16003c0c982790afa15dc1f785790bc6005c0bd86130d8e358434a8311045210c413b400f800e024c0078095031606340088c990c161acc39d85790aee563c00083e1263630a46384095801e024c07280ad031a005ca2b85cd012a09b405140ad81ca003c04980070d721b1436386b3038234b40ba91330aa5003e04986c70aee15e4056800f0022062c09b81f71a0e0c5c5f78d0313fa15440608d59147628dc51a88371459030600880c0826f0c0c049400f815a186c36385770c16039413c800f03ee341c18b8e4b17dd003e056861b0c16039413c80930d8e15dc2be83ef062e003c04495191c96219a072c18b012502b60c68092814734b41d940958b9a3602049c007184206f46d340619caa3082007ce61000f001c051800f030e06340c5806128ae17346f281c11a35003e072800701460184007819319110186346826d00221544443400f81ca001c2e680a3038201846c080e5000e173430586b300c21cec05680a30382077421287a50c2605fc007809309de19c2049c5cd015a199c049406181ca028c00386b90d8a1b1c35f86b3032a060403080110aa204dc6758094826f221c33385cd0382077421287a5012755445888001007a0f846d68e0b1cca471c04989eb286101860c0819501ca001c2e686c7062a04dc1cb87d30b5a018209bc0e5000e173415d80ac81cb001c05181c1026e0c641368dc101c90c6630586b30ec9039600380e5014504de0518007032603941c9833c81cb16bc00083e104da3572051c0a3031a062c0c3800702ea515c2e68de51a5a005c07286b90d7e0c740e195fb23be35ec18c868905160ecc44c810f8a9e156a051c49308c2028c30586b30e76153c66081368147124c2a78011000e1ae4118857b032205ec0a3924b021e028c14596871132156a2bdc4610c161acc249873b000e00442a78e01249a1d8c2ad44938bce118400b80070af6124c6978136876700041f086c70aee0c446f284eb076645047228df28bcf001c2308de10aee15f42f38a2b1ef6065a2f3c2310d8e1acca1a44938c2615dc30585790d1e387c6d68e6517d6179ca9f8dbd06e255041428dd51745118600386130c161184008873906323084a9f96310d1e124a230c00708c2064c65581810af61b1c18a861914c60aec3b746198d8e0c54309860b1aa115ee2bb8579235a563ca9f8c2088c306040ca80071956064c1189269067a0e3c6c187d11b5e22343b495dd00020f8430c860b030206540c9803d0af215ec23086690aaa308420a8f671c4e1e944988d35033a368a498d5711af1223611886130c36182c34796888fa315dc2bc91ad2b1e01823b2c0111b8e1cea2d7c0e9087624c22d6c6b90d7e53ec7ab4095a9f624ea003c007012a06440c981870b5e32ec00885ac8b5f001c0c980950d66)))) (q (q (ReplayFast.packedGroup 6 0x3bc402a8ecf00d601b4280820d038a4e640f080090f1639a42bf8ef5083211ec77640f185be014c758812b000a3b7c02b8ef100aa3b3c012806f060e3b2c09b80f11cd2096c9cc891f0f9210643ca8eed2bd602c2078c053036603c209bc1b300a6381c078c1771add001602a80531d622fbc148800501e2073475140f1830639a401b829100ae3bc401281851d9204dc078841f08323bfc776900f2bb23b2c2bf825281e30a4402a80531d9e3ac409681bb01e20f0475e81791dc5061603581851dc60efc306800a8307060c0c782ed1d910016011806d05be0ba476581f1000a09bc1348ee304cf0efc005400580da0b7c01182e91d9607c4148805500a62fbc76782111d6204b402b8ef10a0239a401b835d1d46350c17587af1dc6099c00580cd1302001420c8eff2b8e3bb21aec2df196d0bb61e08ee285d3014c17682e91d463b8c0c281791add0a460298eb100ae3bc42738ef909c6233a138ccb71d45094e02a8ecf038a014c7588bef04a63a8c65b82df2b4e1f143e7938884a70bb40e6c4451a8506ee108831f0f35043626c8ef9029e58c2081c2ef0fbd01de18986bd16c237ea005c10300163fbc08680771a22049606c8145038504360058fef031a3c5c0058fef00ee040c6888f610b0e41f484389870f461eac0868d4309c6002c7f780771ec2040c7d38d1101b257240e1909b0102589c2069090821b002c7f78077020634447b08fa7034e422c2c3907d063e0a42081c00b13f1037606f947880ef01dc0ba8fa680ef04fc6cf87f900fa52b484b80dd1dae037c746946b030e3c5cafd942d20fa04cc3cf87a700ee063484340dd9a124274046d60309fa57f203bd75712160bbc83e881f2075002e0d980dd1b1a05ec1388e8d036603746c68d93024a3d8484e9625212e040c04c93f100961b0c78b800b0f121e2c3ca87a90fbe0b7c29f8181210e0bbc1bc903b11b6335422c908f0f320fda005c0dd1ec206f413881cd0366364c84e8d8d2c4a425c081809927e23824361818106ba427c8438f1701da3a346f68de9037604343d4808d08b2117c210908f207601dc21c83f90afe002a046c797104a02c425284ab0156094c329808d08d9108622c845f28aa423a0ddc20b0376427c1aec21305230a5c82c41bba10e3c5c177903b05be576ca638591199a06eca2a427181ba06cca338d92839b03740d98e351b19049601c80371e2e05dc7464103884e106c210909b2122423c276931081bb42740de876b2136049427184fd2122180478b80390206107402786c301ba42c442d41038196031474694671dad037609284f709fe15dc7d3860101ba37bc1058ac520fa349410f887d213e163c08f84c90102169c081835d052219c40e6860f0b1a1b2cb8882710b49040e0d98102958b037497d45778ed6049427e909109c603740cd819d1dae422c97d907d185215dc0cd8ed7213637bc0838ac50abe3102562d09b020e1b0c6f78ac51883531c4ab909698530a5c6924ac581a600e420e804f0012216c3d483352ead255e21a8520824b049406ec0fb1f4e066c76b80270ed6426c05f80dd212e157c610476ba9f64272361c12b02623d842bbc6011e2d11ce89682b287db1b0c757428d87da00a41208389292e0584325828d0aee2b1412492270ed611cc2389225113a07248b38956981b157c8624957a44e0c7405b855102c24bec22c824d241a34a47898e85203a3f848148ffd0842084409989568ed70e242a6922707da0924a4b8029244a15440ba92bf075e156c3b58e28958b0e240bd949692af361c46d428d87120fb4913828d04912136146922687db0fb40b0c2db02c24bca1f6c38912ae489c325872507da1ae442943ed816e0e24120945d12ae489c325872502c600cc95f86b907da4bac24186b710992a8698a8ac492cf2d1c9fa88dd181a1ffc9368a6d073e1cf44b38ae306da2a824b3c347071e153c61d876906e2259a606c2c9073e2bbc60a4a638732298a605c63b0ec6251a5fec06f2c352fbe767831f1d612fae2888cca97af04644024bcd81fe450a55cd485087a17162178e8e87fb0ff42e294268d535a8c9d88c508c871544376839f15720cd41b682c50daa1aa432187e5101e2a3cb8b83c70c9602dc11e978896b7014c944431581fe04920c9c193062913ee1b884fa96a7176c92e95232bfd2cf68b6940313f92c661578a3f261629b2588c00d14d92bbe0ac84bf165d12ee6108a1b0a2212ec907887108ce4dfc5a344bb94363084288884f0de212f4907887110fe4dac25d8b42909f4b8c45c884f15dd2ade3b6916c94ff153c2ac49ff93fe3082531c151125510b61d0842c94931b3c376955c946f1b6c1bd964b0e5928ae89793f493cf0dbc4f34a1b967a30324f6c4892262279a4f5c4bf1815279e0de96ee93b308e416283731925271e32d85db288126de624849d092e2ff24dac2c50db60dd44e3910c92f30df498f82af2429255636792b2927b3ccc150493b98c63f22498c24107124bcc0bf85a491ff2dc49858cb091670064b3648ad8c7e15e20e7cdf51879025e35b85730576197c31f9467012e3e84187918f137e073a44cc37d14a922361cf8b5a90cf36fc2df929311290bf617e8196900b1bcc79047f58fea48aa0aac1590db20b141ba872b02aa232c302973a8feb206447184888fa72f941998b308fa3) (q (ReplayFast.packedGroup 6 0x362c0c744ab80d601a4036806f13c21db45088d55140a15444c2802500de0fc441b92d113f5100620082130eda1d4c159834b031e125c4d3418f80d601a402880530386063a200ca210ec6043c10943ed8c123a4a109c4f300a2014c109866d09ae0fb4b64896487db014c02884d7133601ac010801f00de0d1c0b688f7132e250408c838b1f06157c2958302842713cc10984ed00ae014402989bd11ee26cc1f681191295084e02b805104262c4c77b42138aee13cc109805700a6143c28284b8842727a42c689b3042625f495c82b28427116450889dd11d227a4028805700a60fb42248055098a100437d8eef20ca442406481a52a36219443188190e62119c46a88bf09d210ac10993a9107a5d7425544f38aee13cc4cd89a9135e01ac028805300de1634292899723ce14449ad458d80d601bc2968b5a8aef014402a85770b1a1d8c4f889af0b3219d434485a7251a3e84122891b12e20dbc39c90dc8b33015c4d780550b66283c2cc85a52212169e24885511329169602a80510b3e3b3424390688b33015c02891111df6121c88d458d89e626bc4cd8057134628444cf806d00de015456885511b1515de279899b134e14643699387128113ce61084ed80ae014c035806f0a5a14140288ef7097342c428889b8894b1d4c6b7447b80a2014c2078d6f1a5e135a236c65906ed1116329928288733fec7b481991f5d1086199832f0141107ea3f836f04a1106625c86450b890d761cd94c485f7145489042ed80322544264419383260c42175c6e12e010ba68158ead222d0b5e3a9911884db0a44129836d16424c2c561425385222b545dc8835037a0ba412981cd0cb20e94a0a4253852220d417481bd15aa0dac16b82530aaa15341758065096252b491d826d1a565b14ab284b285d7155456a90272bf62cdc19795172181094e1488bc704a62ea456a88351772538c43887f30e522cda174c54d1ca50b5e3818bc7166e2fd489c96bb0e510a461b8837b0522153456342918522452c1d2837106f620d4a02877f22be2b22148c37106f62b241298983106a09f68af826f963a21ba129c5e709d5078695e88d31196235441c912f0efe4cf202ec23d057601742b941cda296455a0ddd14b164905a64c18ae4814f125c3298cc4814305a459080a1162a153c2a882b315fe2b8c0398af0814305a459080a122da029c569854f0aa20e5457f8ae30aea28ea0b4c0a704a62b4a053c0a1014e24dc0b48b232486130c3be857b0bf20dac1c6870315fe2c8457b8e0513862b8a050c937014228ec1378ad3051a2b8c16b80a1147609bc56981e115fe24dc59181bb0ec60acc1a5828d15c61de49158b1504fa21920ddcb21014228ec1378ad3126e06ec1468ae28377073415940a181420d2c1488ae305d22c8c3b18b21056606ec45342e985222b8c16bc1e10b322bfa148c2d705d22c8c1378ad3071a0a42174c2d701420d2c1378ad30cba029c49b8245075e0b8c9dd42d781420d2c1378ad3014e24dc16b8b230cba3c1216bc1e115fe482446e847722550a4639e87688143199c3b682910c5609341378ad303c22bfc05389370cca17e41d7824b2d86110c05082490d6e1af4171815115c61144b68853515e25a0c4328653162a2244240866b0b762c6a148c66704de2b4c1c6876e84df09bc159427d893a18a40f08aff088e029c8ea889127d2118c05283e125a216e44f782a9055e28ec1ca93e284e3219447085ed0a6109be1298b2104de2c8c0de87630696078457f8159276a487c4368567092e2bc2137c1e1188a2bfa129c37103c25dfc57f41e18566153c2a68ae31642073642a81bb91aa1dfc8af8af0831f35b46e58708830b05640ae875f18fd060e64b8caf179e06f410c417995221f345ea41378ffe0b2a095d0130ea640a206fc0df038504367d58f65034a3b62081cbcd09e64db2071c5550a4503863198e3280130b5c1894005801200147718053030235ba004c005031a3b8a002c0091d92062c0048ec9030e39a40028edf00aa3b3c0298eb100d63a8c0718ecb01c22364012806f07ea3a8c0298eb105be1f7c3d4883f00aa3b3c0718ecb000a3b7c17d812900123b241b580571de201b4280857f279a164477f82130b3e107c4c085d3001603c633391de81c7096c4bf40e19dda0024764806f09b209f477c400980a63ac4011806d025603840048ecb03e24a1c12680e31cd2381c65b8ea301e23bb4035806f09b214b477c40f180ae3bc402a8ecf0a02164477f8213083e236c22c8bfc81c703840048ecb00da008c0f882690786002a004c0e100a63ac409580571de20154767806b00da00ec10680f11dda043465b8ea312fe040c12687a901c6002477a410d80aa3b3c07080531d6239a412d897f04e103c602a8ecf041a00ec0298eb10256015c7788501083203c47348e0704b61e144bf87931d4656240bd8ebc81e303c475180e1196d03c602a8ecf041a00ec0298eb10256015c778806b00d201b4037897f020609343d48d7d001211fc77a40e180aa3b3c0298eb100d601a4036806f01e23a8c0868e0701a2300400580e11d9625fc126847f1af9038600f847f01c1043616f80531d6203c475187df0f5200e409580051dbe015c77880551d9e00947808eff026e3b2c807810d1dd904de16f80531d6203c475187df0f521f2c01c812b00ae) (ReplayFast.packedGroup 6 0x123c02b80250a0a008437b801f0e86238c90c89bc804b143c0078005091e30842b0886d225e448ca0f89d08043003c002848f1362448c43692211365007e37b88b0801f00fc007803b004a0014346806b00d20154028805300ce30840e1801f053a1d4c25c8302803f01ac03481c30ec6008400f88f700b1019e035850a80b305b423d403b807600fa023c275032a374201fc023000a289c4e989f1091e42c4a8489ae804b0014034806f096d008e002806900de0d82002c06b00d2043c0238005049e26ba002c10f000a008c012803f021e011c02c805100ae019a012c05100ae009402c810f008e15444d480678ab62bd202cc54d004b043c0028023004a25f46c584d4804b043c0028023004a0d04314865100ae01544cd849d20d6442c02c82a90cde227c897951512810166328805500a2460c14e899f073247e42cf949a804b043c002802300d201b415f800b055e0bdc47d40238042007c011802505ee1f0a023c10f0077003c035806900a2014c0e18e29031e35ba007c3af00b22a9c2fc4005821e003c1fe8091000a00ec92f8213132e269c4a084e512c900ee4d78059154e184c1cf8964800b043c00783fd000a497c035806f132e269c4cd852b0a2a43e2002c3fd135e0ff40078667021e015c012805100a601bc0028f7921ea43bc20d803b1e56019c22c80ed07e243aa01dc03b05be003c08790f500ae43bc20d8051000a032402a906100a63de404883fd0cce011c01c81290fbe43ec3d488251e021e2c0d284a721fa083c7de84590c66002c74a86770a7e04b201dc00f021e43d402b90ef0836014400280c900aa41840298f7901220ff43338047004601b401d94df196e3cac01c81290226129c785883b041e08343c9800b209257e40f882691d31044e0298f7900a2001487d81a51f7a4e3c29f89c505fe249a033c0c9094e20ec3c981a52bf23ef40bb8e98807700940379287209200ec1fa90ea80770154830820d0076015c8778051000a014c7bc804707a6019c65b8f2a81db117c0c88e9880cf106c064812900ce3c2c36c882922aa1012048c3fd001e199c087806b00ae01540238021004a0144029806f000a26a431d89470236080c089928707ea3c541ff8f7921ea41848778f2b209243ac064841b01da04a40e2820d07a6019c3c28f0b0ee620a422d83e908ba0244202833f14010ffe4d4811b0c7601643098965073e26ba1fec00f021e015c0288053000a0fac0d594ef1efd0fae87a848721dd084e12284e8823718ec101806d00de28442f48988801f043c036806f0236084c0078a11068226a431d8989040617a21a0c10f05ed003e514800f135d0bde0358069049f070c17b42138236084c4d78a27021e01441cc805505ee06cc32f8dbf127a246c154890906fa4852109c10f049e23dc036806f14223a941a08213132d0d06035860d05ed093e036810f00de2844752806b0c1a093c17bc05100ae408c00280531ad6067c2438f7e849f269c4cc95051335084e4d3894100d6014c036833302320d0c7b5412d93a226348e491350e861bac4e0411b8732046c00789a7283e237423b85510a9e25dc9158998801f043c31d8947040601bc01283f5004201ac0898051000a015c0078487125a43fc26c852d221d003e096800e8407251c011802522da1b8c1ca85512d4d003e012806f07ea4a1c880800f209d04b6028800500d6015c036806f0cb61ecc1a0852908020ff488c400f80ae442c028800500aa01b403785e9223e12a4007411b821e0144002839900aa014c109906d11c2237c46e887f02360fac17b812d0406121c7c2906b063e257a101c05700aa014c54c895e825b1bb491b9253021e0144002839900ae0154029806d00de093c10185b90bd21c2c32d87b307fa121c213906715320844473812c87fb015c02a805322163e1483584e71285080e02b805500a635cc2d9801d13ee243c0968f8520d60c7c4a9412d80a2001402b8055008e014c06484871efe419c54c812d0405093e36787310e32043c028800500ae0154036806f0b3a17a41ff83fd0952442c24284071dd2015c02a802300da0a3c0f989fd2e42093c3f644a9890e167c83543fd87fa509a1ffc5bd0b420ff6243911e85ef0bdc51043eb80a20014035805700da0d0c200411b821e046c51083fd0da60faa1fec33312bd046e08794df0236282436783eb0666254a1f5c6390cb23a242dc865f0d1d046e08d82f7873241b446e9237021e36fc4538910823718e41cc906d11ba48dc46f887f11c21cc408786cf0236196474485b909d9046e08792dd07320ff437a863929be15fc028800500a613b42dc82f7284e1c2c254848707fe04ec7c294e7063e13cc82795e32202046c40e885507d5046e3d587cf2906046a279d5a70f622412276c05700aa1a5c6eb8e570d71101e0878dbe8803430c24390be84270e644d389a9283e237491b89091b7e23ea087c10f0e4e1da4109840100d601a40e180510ea6014c29f840e8803084c087875300d601a40e187270ede0154010801f00a2014c207809302d900fe4a086d9007d063e010801f24f9043e1098401021e1da43b7818f0ea60154049418f92d61da43a989e900d601a402b80510386101c4d4410f8426043c0c744e980aa014432f82a6821f1d8c08744ab8dda2f620c7c2130aa21db425587531842))) (q (ReplayFast.packedGroup 6 0x153c2a8839500c2308402f82e5014230545e88ca106da0fa433289d72d621172172c54f2162550c2a786250b92144c66f4061820201842a782e5080a328a172c05f0a9e32742a88c190b6a32ca0f4c05f0cce0e5432480e525a21a2c69e93e2820314bc02f8667072a04040f4916d001a10120f4c101184201840f490b105ca0b641f742e580be30840808e9105ca2bac33289d70886017c7488cf917610b9633289d70886040485884bf00be172417283350d3622ec23b853085cb040461090b100be3a440f480610cce0e5456c82e5183e1bbc63342e5847a2b6457680b7183e517438085f1061e29a423d41e982023084030805f03d216d47488c5c83d3308402f849d08b2040429786671d22003419e87130962430a0aec49d2442150c0ae410180c2028422f810117ca121c6724101820216e40508c2100be199c1ca855122da1014968866513ae110cb5280e500fa0204ab281e9093a12920f4ccf9174d040622f80a1020207a42a88405090e2e9a0f4c5511855040622f80a11842018402f8459088e18a424e848509322284454882d0efe11a423180a507c20404b9c8be482030e5432493e3184214bc38f86e3080a07a496886650d16275c2548701095a04040428d41125104060cb919d05c903de07b8101032d12b60d9856689534b44345839522da1b8c15c805f0cce17ac0409565094b070c6e4954f1c79126661080a100be18a424e845908be199c1ca8649272a27bc4e482a927c602d462d840503161264b9c8ba28933106419e87ee88bf0284610806100be0e54324862508be12140e98bb300be1894324839500c2308422f86dd014212140e9858910d6228c02f93950aa2300a242c23d00be0e54324889d04f609d405282a9090a2e9c61e84878cca275c2218cf8890b111c24e87d113dd117e2dc85bb090a074c3bc845e890b16ec2dc86250afe199c5d9845f061e11ec613970b0552317c222d1e32a72111223dc663272e5be419e969d0a462e843b690c688bf028411e889d04ea2e9c61e8c2f0cca1c042d8833d168e0a14b2b44019d165c4445e8433053a09d21f7c551175509e644891d50c5211a433780a505524f8a030c40100c2153c5e88c2100be09e42a88ba684f31944223877904e20d7c5f24061880202842a7805f0ca20e5432482c518420fbc22f84470c52127413891d511220d7c234927b134a02941548279046e23ac35386a100c1117e610855112cd0fbe02f8c210e7a199c1ca836d080a1db4650855107de12741f48c9088bb0cf46f190a28803153c02f873d072a1924202845d072a100402f445d8da61bb4328824d08ba18942e4845f159a0cd411e8877293a53a222fc39f28c61ff43218ada88bb2f2ca318afa880b017c3338395156d100637686510e7a199c3b690b1171e14e42a8916d0a0e391202fc05f18410ffe03294ac8307515c75394ce80b30164815405580aa3fea04bc1bd1fa9017e02f873d03060ffc200854f072a0aec32f89d7289e08f404b893087ff0e542b982bb0cbe0ec4a3393e087df259c5d3405f8a9e017a082d0b117ed017e0c18395020a1d8c02f833d057615cc0c58b5c820b0ffc1f78405020a3c1c25f845ba162101e9b597b2880b15446598c3d2456487c436915f18d50ffe1ff8401072a197c15d85732cca0c3ca338fa088030b4c15d893087ff3c1c1ff90b1241e0b64438849916710ffe25f83950c922e5c6728bf702b21ddc9da82370c0a2194b60955918790ff6858916307d220dc9728b8c87eb20dc5c643ef8dc6196c4df89d70576039492240218dda0084a0f43d38a2231ca0c1c5510a9e0e540c1834b07de0934609800d037a436c8b68afd193e0cd41f488c1106e16e46528e8f2ba642f4301901c83070fbc126854f037a1db457e83d303060d2a1f7c395069642c41f783f50aa20b64858852f174a3eb45f1800d22d90fd62a8834b07de12fc1fa83fd263a2fca1fec7c702ba487c4368e4d25690fd661c871117490fbe1a5852f07de05441fa93d687df0fbc29783f5801a1db21f7c3ef21620e542a8916d0ef60ebc67043ef8e7a1db43bd8a6327ad0f4e9eb81af240904de1ce81bd069a25e4408869f026d0bfe36782fe86c33dd45a28f8686bf111c24e8820869b0e744f34341847a065219fc65f05a6006412287250c7e22b415d85732cc64c8404294670992353c15042ff866656fa176c0ff023d07ae0f58870800b0014176428d800a0a3217bc00507dd0b8e0028dc4857f001464a42b7800a12b214ec005056d09a60028e24849f00141714233800a08ca121c0050699084e0028968841b00141af4203800a2582056c00501590716002895c832b00144ad418f800a25620b6c005048504b60028950823700144a64113800a2522087c005128903b6002893e819300142be4091800a201a042c005127101be002857a80db00142674033800a00ca035c005010901a62ab8005070a2482033c00506be173202cc3c31b12424a02bcd892129015660690c080a743dc2af90f280a33e247aa855f1f0900fe957849d10bd00ee24b832a804b129420740238cba14da00fc6511c75003e2ff8560800b007c0358005295a014402984d7001e008c2a794068047007c007873d00a2014c3368e588043283446f401f803e14fc00f9407001d007e0a8800f00460e94029800f000a) (q (ReplayFast.packedGroup 6 0x70605d81c08237153c9a540bb823603dc3b18c2103d202ec1028b33109e2f0a05dc459184202ec07b87630236127429181ed216206f417441ed978a06f428882e883d71274387411b8a9e03dc3b1811b001a2f4208dc0f70ec611645bf8c2103d207ac08d870f176d046e6108665023606f401980a714b5046e381811b03dd07ae3878204817707a407b80bb040a07ac2aa934b03d615540f481ec83d702ec0f480f703d62ee43b18bb483d703dc0f480bb040a1d2c610849103d62f1c5f88515037a15a44398871107222dc6638ba283d7308424880f703d202ec102874b0cca1d8c5e18221107222dc5d181eb29c63082110c0f703d202ec1028c210a2a1742102c34b0ec62fd205dc221184202ec0198a5b040a2eda05dcc21093a18a407b875303d219945dc81bd2442194c0538873150e297441c82a90176441a110c66701ee1dbc2a78667001a03da0f7c873244107a60f4811d056607a60f4937d11aa1dfc8af88d110fe4b8c59441e983d21c9c0de81ef176e31ec4928be52852517c12941efa69e2f420f4c72703831dbc07b4189898e0594002412da6124df207bc18901ee04b40e081e9166e0ccc2718bdf2bf64dbc28a9369218d07a659b811917be078e2718515037a40bc9b68f54838304b4271854f0aae062409684e30a460bec61040f781ee06260968bb7166a138c22c82b3092204640de8a0700ca52b40918f5481ef308407b812d83120b44096845903c607040f6916d1be230845bf81ef03d108160de80a683df14643878b2d179e2f2c3798af883db11645fa8bd317be394c38741c183c60624168812d03da2fd40e08bde83db45b461081c103d32f445db807317c9078e0c4870305a204b461081e3166a2fd45e88bb700660e4c0de871b14b60284053834b23c612fc03986e110c62f949de86e316a62e8a0f1c18905a204b428c81c107262f4c5828bb88383146419e81c126e2406425a41c1867a146480c90c6831304b45e38bc516562efc291851903120e4c9e48aca831345b45e085b51786153c4798bbc825b04b41598bc505a22f445db8a13143104b6332812d0e061d6c1cc811d26fa235c3c088d50efe234443f86cf08b2457c0de8b290ace0cccb1f848f16fe59dc1e6412d96562efc428937c824f4984957411b8c52224424085c12e1903de9be88d50efe145490740c1a5ee5d7205ac6d30df21c64682831b171d01de24e88ec80c300ac01380b30235017e36e973109b500ce030864900be199c019876d128d00ce0308395016a1af401981ed29760c5c0c8899c806701843248395006602d40608c2100be154438184bb093a148c4a387490e9a1af42a786671166074c0f785e3047a275c14f84432d62588c89480f70626173c0a8800d00ee45bc486886519ae193c13c40f782220a742588440816b0e5401980610c9202d4060d175047a09d48c78225116502d6324839500be199c03080b50aa212c406080190a9e5ee44a38e111aca03dcaa7828b0c3a049c18e8fc11f06069477941278cce12c40cb86011aa503de6b282b90c2a187c94782a681831924030854f128e154402f8667038102d602f8667016a0994b1194671bb102d63248061032202cc05a80a500660e5461089470a9e154402f8667062e09a407c86c9291247b406082a91ae2062433289d708860f6c28484bb0c5212742348833115248d493d864f001a317a060c649072a579a019c39500c2154402f86670e02198401996f90b6e574c21993532cb658ac534936480ef31cc9808ca08067030433087010c9201841ca854f128e154402f86670e3e08f41a081e3040e049c55c8287025a09ec03b8033004e027c07b831d1aae07060068d1e81ef1f5438081970602134427b840e8067006401988f928ae03da03bc6670aa22ae415482050e021c7c01783df07b60c04184807725b616e421f97110382047c28441c1984212ec24e89ef11521dfc6e68566825b02cc0c8962304d203e41ed948925b5049e0f1823d018219241ca93e304ea578479c40c18cc21c043248061072a00642a797b9128e154402f86670e3e553c11e834103c618640608207050a0a5c9f180b50166062c20c81271d1e0f6c096800509f2135a093cc210aa2199caef92cf087e5c44a4484cb097612743f740c18cc21c04b7c84010b6d0186324806103d20ca433085790b3a0e5419e8c21051a09040b0854f00be199c38f83ef038205440b1817502fe05ec452827b05522ae411581d3075e50241249469006648942ab8f032da24b441e889631b6e16e42ee82b903f6368409384051db6030443293b5136e3722060c891044217bc06081bd1fe9101619e8713092e37221f7c06103d20e54914432980c207a41ca82410c920fbc194827a87df01840f48395049601840f4917504820e54324871f0d6e1b2439d83ef086e05fc452866519f50fbe1ca81e92d860182194c17f2d850b961949645077e351a0f4c05f0cce1db402f806103d21944146854f072a192438f93d70ef630840a8817f0732229415486b90886122447088dd112211dc93d8535268230520f4c06103d24f5cb4e833d184205d425a41e99cce017a080c78118f9018602f8667072a04040308c210aa2153c172916d001a028460a8bd1093a0db433289d703d206f479786031bc61d42187c52318e6144458342e58202) (ReplayFast.packedGroup 6 0xac0278f7101123b8c06181a501963a5a044d4670056388474b80cf019a437c08590868057022461080ab253200ac771804f1ee206940dd40aba1ca123c04490e301563c9ca1f84d9086a0a2423c84b31922039c8b680f39bfe065a015c08921c638840158417084e148486f402b98420224079929901b20224871804f1ee202ac79395d728ce00ac0438e97287e03d4092820b02a6052c035412580724ea4af640f581b251ea079c089015638842908435287d03762178520811302248b3900c8113053406e90df009e3dc40558f27025200e4025817503163ed474b81a5034e033c8728ee321a257bc306858721b2002c857841b04361e2c04487af09c607346a140dd887603747da804f1ee238840d281c681bb52bc02796251c5502ae055816f1f6a013c7b881a51dc6049405540cb82e23ed2055d00d009e3dc40bd81991f69013e87280cb027242bc07a8fb5015613bc19d95ab1e4e04ccaf790d9009e56ec86f80f30112037474b40f3a15e084410d821f02a6417c84390e701e6435a044c0891a6e435a055c0cb015604ec74b80cf0022437a055c0ab1d2e04ee0c580ca815702ac86c84fd03b102ae07a8fb5011600dc09c90af21c604ec027841d03aa248c3c587870f2a1ea43f195870156093422c86011e4e50fcad89757208e0b7ca2a83f72a4642c4873857f20be167c2ea41d5827218040a9943e8273032cafd942c805b152c00c86af044e4bec7bb95c5005a467a07ac1750197032ca7f8201215e403461081ed2532438c07a81390196031409e819728ce11fc28083c503aa421a100c0cb0a7e155a0f6d5b903da0cec0f7d467032d07b6adc967c83b34c4409e943e82a742bc10b81528197403406284ef09fa436430080cb03b230820a9c153208d0766871841d009e403409c929916ba075423c943e83ab42bc79380390d1603a487388c9043e1e1c3f1943f24e233fc2bf86670bb1032e06592fd1f69032e065900d28ce59ea065c60125fa065a062c0cb018a3a5ca338ee281eb108c215841d01ea435c87390d908f20804152868b115612c20e6c31f052e417a0a9d0af1c42084410d821f20be421c0a990e6838f148477141bb82ea3ed207ac41d084643641ea90d681e706ec07980f5050e0a140f241bb84660f84a1f419f826a00e421392a082b7199c4f14157845e1644b0b900e82a7403c017826282170a0c258847d01b50426125863d049d02a62d783b0812b0e944f6405f9ce639a40cf8e8480370e7c11c836f07c5005625f857f162e017c22c8109012a02a457989ad135631b40ac815702a618b45dd828d14fa0dfc8a781db0f06006c46988d111960f9c1f287db0fd2487c298860504c24a2c12e80ab043a1e543c4801502160752054c09500be02a48f1410980be15449da80a990c61fa440c88d50afe2c5c0f68109250a31b42248cf917f20a3405496dc82130384146837b155d03860e681ba815333c4592405b8e36016a04ac55100bd01ce407834c80bf02a403984bf02b6111c019810904820e2402f91e307d221940e391d52d82203431f8cf480bf01cc36f815b097e0fa402f80a90212076426d84df07120904019862f088e1c6c07085c90e0e02540f792532d8239d431f82e70dae33d2070c0a9006631b403986df02b6017c054810903b2175c1268a2501c107be36f856f11a61e3c8fa82c3173107661c4824100660fa43178447097e16e436f856f0e362124421884724a64754b60921f11a239d4a1286090c7e45bc0e980a502a209cc979885305821af43c682850b6207642dd86fd1725076642a8cee8213056c03980a9006604245fc805f12da09344b780e0838f0fa436f886510c62064929884711aa39d426f82ef23e9056e054805f00e6056c2c086df006630fc95b979a82b702a402f80730dbe056c42388d1038e00cca378c3e838f18b40ec415b8dbe00cc61f862d02b6162c43588d128dd056e0198c3f0c5a12fc36f84df09b615bc17782e70e562344430870718790426054805f00e61b7c0e3858302b6232c0848033293e30fa0e3c15b015201cc43d8e75038e07660198c3e838f0dd4919415b80e602a48d28033187e18b40aa4109ae7201ca054c1cf00be01cc08480a90ade45bc4868c8710c6211c0ad856281530424039805f17660fa425f862f088e1b7c2b780a908d620bc423856309b6056e17388610e0e2ab2054c91712320fa431784470152118cba8882a8153022c0ec86df0852033c05487950f1207bcba8884281c30fa431784470dbe0dec39580e111a6234492991d5108e39d4235961103de07640458429019e486a084c07301a7076c5d9405f9316017c31280730dbe034c43d88cb27f229c401991b9187d034e4c584bf00e615bc38d8c3d02b62d2a02fc98b00be42c461e405f931630944c88993097e01cc36f805f187e18b4a85932b28ca208c92b92d911a207641f3886f108e158426e80d3021644fa02fc991132612fc36f803314e218c40ed93f900be21ec441888507ce0f9490f877f10961f748f1853109ba1814225810b021215942b080d3094e44fc41e883b002a1e4c16381c72b9a083c12f41ef897e0fa42b1813509b507b69958b2480e72b9c587807315e507a63b184c283831944223835f04e103de0198a8c817707a405d8b37184203dc5dc81c10cce0814971936322bd))))) (q (q (q (ReplayFast.packedGroup 6 0x22e489793f516d1086654681f9866a0e9401041bf81ee0e34610934103b60de42b780cb0e320cf46f18b6f207a1be4161932703f222042699381215103de6108f07075e0cf46f1838d0066503c07b82230aa226dc12540f7871a00cca0795fb23be5b0cb03822480e303dc12f807106e60b146f18b6f00ea555c936407181ee097c0df85b905e2076c31896590d4a5c7410c839b0552393c0388b6c84c72c64535426197a22b345e58bcf0d4a00cc52a41399c3a0fe42018138840f09ac7168207081505f61cf817c81ef097c07b8033066a0db41ce8a85037a08641e48a91102621fc97a8a89085a290a12fd543194109761bc8cc884a73b441db8ed284971794443924b075e18346e44249a00a221c7f2423f85920e842628159165e1eec18c42338b72172469f80c0844f42ac3a990a083cf0b5411f81e70622089c4594231865a0dac1e083b8845f0e140b78210844b19944444223877241cc1db83bd20e1088679d8fab2d963fca10fcedd03363fea108c2d3241508167d78edd034a3da2100c4272751004e009877483e7006417c84c880af015c7f640aba1621b4c37680ab097e2e3c1608893065a0c4c421972883ab53548ff8690839327f400a8a90838f4c2c060412193fa328409080c082d7276460a413d893a29da094cf1b0a9103060608b8102522e1431d816b16be00cc4fe813d170e1d8c179925f128e2da455e89d9075e2cc209ec129170a15445a183a50a9e1ab45b4400f8dda12fc8a390b1171e1b4c44989eb001e0eec0e3412996ea04a40e48b6916ea04f4598816b16be03045c0865d0e6e2e0c1cc86cf037a0dc40ea89fd1dd20ab44658abd22ca226c4bd41d5827a2cc40608b8103922da41b88b75037a182c5a1892516a104f609e8b6903932dd40de9513170504f60ea816b16be131c09e8b870e0616bc0e441d596ea1c9c0b58b5f01822e049f588d31196235441c912f0efe07cc5c381d51686091436241f3898e197438185550e6e45ec374861b086e044a0ead33d16a104a60948b8683930dec55e416b96ea06f45ba816b170a144492b933916d20dc41be837b166227f4baf8abc82d72e0c5ba80c1170207245c387630a2a18ec27189470a4605aa0e4cb75170614543788bd882d72e0c98b8abc81832dd40b58b5f03e603020b5c1f3170a2e0c367816b03922e1c2aa81d516e907ce5ba81bd006627f40538b50818306f40608b8482d72dd40e48b8703e62e145c1816b13fa0804598838d245108060de834d102e15443bf8b43216212742b5416b82d607ce0e48b870b96199c1eb41d596a212345b441c9839215445a183a50fea153c5b441d18eda00aa0e4c13d1709060e1d2848882d700cc5c2413d96ea04a60948b3116a204f45b487470ada30d45a1828f2c762e0209ecb510db207842a68b42825304f45a186d9025104f6511854d16d104a60f08b5081cf19d433e853681cb0c4411a88b28003039c169803101ca3ccc1b38f332a221c9461085c3000237fa088c12903a9039e07282d300623ccc1b3869702f60c4c4e595dc81cb039416980e680db0b4c0b580190e4a0d8c1b394970406187c03687550991039e122939281cb0b4c12582d3266659fc81282d306264bf41458e2880630b4c39280e52a2200c4122871506ce151423885528063039416980310c2e0d9c0bd83170c2e589432f86911bee3d14150403181ca039c5ae80310cfe0724088830716ba0b4c16f802b00160f0c7898ec929fe3d543ef87a90f2e031c742817f2665031e06383dc822319fc0e480e501ce4c1c01882d3062e04f42ae8e2881cf039ca56917702210396983803101ca29fc3b440e581ca1a0434680310306240c09e82e503934a4c3094183a60e1da42a88cbe81cb1a1c33c930705a6061c0c1831280630b4c1258030813f0b4c00c8311248e0722018c03105a6091419f836680630b4c122836703e608443928031095e027c35f85450ab63c0c8d08504813f091401884af2a220b4c1b381670aa500c60f982d30062027c072831111665abc11a8f2c81cb00c404f82d3048a0d9c0f996250cbe54441698367003203944ed82a10402059c15b8552839307440b180ec813f1c9412285ad05a60d9c32f85372c4a0fb410281c9116500c6392824505a60d9c33c8681013e1afc34387650a8a12cc49496d1010605ec018881b062d07ce12282d306ce087c03f87251166072432f80790102589415088b50b590726169836723320a140e4917511560cfc0f9421f80f20b4c00c87250cf21a343408111028e0c5c1228367013e02fc15081c922ea03b49d641118222240a10bd33302f60c5a108c2d30862565c1894205844e088c18842018462241a0f6c313062e08b4aee41d98b7221020eac04b00724a8a00ed0630039073610e820f20dd071e356846e838b1bb425f93a7255906ee46888df258d000629f8f430001069e1bd876700550626aee80f880471c84011405380a6405a0c2c3eb1dd5042632e810882a70e5c275802a827716dcaea85b080db14ec0364139a9a649c434b41338d061ae2092c7230311011e307804682430e9c0c2410b87562bba07ac551097501861c78060819f1c9c14840cb8da62692062c1c50519030e0a38eb481571c6c682408985b64d62004c60100124d62027c76909c21c0c090402b8056013c062900c809f) (ReplayFast.packedGroup 6 0x1cc67292e3018102b664792e316c902ae39e86ad139e09e202dcc21002e12fc019805b255a206447180ab01ee034c27880c1226a07041a581c9171502ae610805b002e028435690b1016a3eb40e28abc80b7308400b805b014242c4582930b1569028e2a787eb2c71016e00b8c2101a61b841bc80f7097e1c6c019854f014602ac3b1802b00b60e340908be480b70de43b1802b067a03dc31b80330a9e07243f5818d015a2d5c59a8b8b0472016a056c32f096902ae31d837901ee00cc6728b970dc607246768571277a1bf4400932724da074c14382850c25028e07b834b1842005c24e8097897e05e2039c6410159005e04b8017014630841c980730e7a02ac14140738726006461080cb187a2e9c6b3836f00e60d2a065c393003230840538bab1ace2e947488b9a814f3c6461040a39842028478c8ac6812f005c6108097014242c40de8fa915b1025e6109307012e30f454a8b4a812f0b4c1c680ab168e0e8c99a892a807f061c10840179842005c37080f7097e00fc1a581bd014e300a01fc0f7002a286c1c68097185e00fc0f48c3d01462d1a04bc38d01ee025c0f48c3c812f03dc32a8cbd168d005e4ec8016807f03dc16f8033037e30aa00bc0f7174d005661089ff002e03d401f80cb0aa203dc2718033002a51fc7d68a6c802b30844ff80f5007e032c0ed8379002a138c3b185230cba0b7c31d80330afe07542889045031a076c04b401581960b7c00a8016819703dc065811b0aa203dc083854f185658e41c6816b174d041e019855114d9032e07b82df002e00cc22c80cb13fa2ab4b1c838d0392296c3708aa3058a0862065c017255e21a42458863108e116407b871b06f2049c08380cb2c720e3405d82c524da0bac5c540cb88b24abc431884710d2122c08384e30ec6148c32e863b01ee0b7c38d803303aa032ca158cd70ff60bac16282e701760e34822410789c61d8c291865d0c7603dc16f803319fa07241cc81d5019650aca5f87fb17ca041c1c68f231e49049e00b92af08b21c6c07b82df024e218c07b8b9719da0b0c175412780660724672411b8aa230f201fcc2113fe005c07a80f7007d03d608d80a1184227fc00b811b04ca049c1c98d67007f138c1a580f50a2200fa093c4e30a46308428884e3024e153c2ac8356824f30844ff8017023615440d98511265230f208dc551184227fc00b8515023604e4093839309c6148c61085150de227fc00b84c50a9e06bc0de920f05b215647b18871175640ac0a8936b05a6061cafd965f039506be1c980190066153c6b3934b14d64484015836f035e2e9209cc4e3184227fc2a885230236145400b84c50a9e04e45738ae126961974bd9863b0a2a1bc4019884710fe4dac489917d15be07542c29050827330844ff8515024e005a08dc01709c60e4407a4073a2e201ca022c515252a511c69040178aa20a442a7829f002e0a4402280330a9e046c6508a8d182a0d2c24e92d7260221242fd88912385046e08d876c808b153c3b18c1919462c0c65983930de20a3c5ea871d0511005e14884e30066153c00b8231054218ec6f8813915f62b6c09a852300890a86271854f0542028419e8de30a2a148c86342a18a9e138c1c98815005604d42918e5d05420d2c6098c9f0de20a22150c0330a9e03d405d836f13fa16d43d64231852208c214fc2df00e1005e148854f1832005c0388b02802f0a442a78ca300662a441c98df1097a32bc28892d707d2005c24e88490056475412d846485230a4414f82a10aa2153c37084bd05be00cc54682a70392329c2b8972d16dd0a9e2a78c1500662a34152c34b054a2dba12ec25d06950a862a884e305220a7c15080330a9e14445468cb301423054291836f0ec60e4c1a5849d055e0c3c4439082854b0dbc11c82af243a1f5c40181d3112246d42dc89ee854319044a380a085230a4414fc6f10a2a12f4203429d81ee19042a78bd5159a4d2c4a3429189c6153c5e88cb3071a153c2ab922885131b4428a84bd25ae149c00b884b05820a22147c6d10a2a0e4c16984bd25ae005c425828983a6230c9a2831084630b7c2a7807084470ee4111823107760f1483f41358a9e42c41e94131826204d480a428795ae03dc5fb42858b2e166c2f096a483931b8c32081c885072e9c4b38c3c803f0f0c00f413d94ce04f4530849714d509ee1ce83a101762c9a13cc3a104eb0e9473d42738ed21c0c2704271837a08fa089c51d02ce14f408942698db64af446b878111aa1dfc8af8b7916ad032600c96cd019259a2132c01901410986333876e84bf12740bcc1bd02f10976165925b069908662b88cf283f30cbc1ae405b8ae2195c02d41c9938e320c60d41bf8e0a271a07bc0f7184105e630392ac81ef03dc16f81790c060b7c8f790b1037a046c817417981ee046c0de83351ffa4dc485890c681ef06f40bc81f90066153c19a90b105be0de407b81c882f305e416f838d216206fc9b883350c0642a20dfd0b105be0cd40df4179806605e20dfc2191fe105e60de81f9037e153c0bc4219a3de401a0dfc33505be005403a8c6f17d103de32086e32f6901d61b68159073a282a038c07101ee2f445e5807517aa0cd413080330c761d8c32e8a5503aa076c82090b123de414203ac3350066295412e82cd165a01d451587e481ef00cc07b8219037e328419a86ed13ea)) (q (ReplayFast.packedGroup 6 0x4bf4a5e92fa863300ac3a59008862f0e1400043138d7a0ebc9d2430f86e202ea067c0cf15990c061808b26861348dc4d04301974e2a545cf42fba1620cc2062c84d01890be615c802a85e710fc0a7806a84e70dc444c409f813e295c1be8218813f0dc404f400d801a09ca0b4c00d02d1069e00681a6809f003402740f3801a03ca070c00d01c109b6006826c85e300345f542ef801a23fa175c00d1e1d0ba60068eb685cf003420442d9801a177a16ac00d09d50b460068dd2859b003469742cb801a1042163c00d224d0b06006944a857f0034b4642b9801a1da215bc00d14290ab6006898e8557003459b42a7801a2dc2152c00d17710a860068ce2853f0034555429d801a30ea148c00d18d10a3e0068c8c851300345fa4287801a332a142c00d19350a0e0068bc684df00346584265801a2f4a131c00d18e909860068b1e84bf00345bd425d801a2c32125c00d19a509260068b58846300345cc4219801a2f7a10bc00d190108460068b9483df003467b41ed801a308a0f5c00d18a907a60068bf883b7003464541d7801a2e420eac00d18c9072e0068c6c8393003461f41c7801a33d20e2c00d122907060068bf0837f003462641af801a32b20d6c00d142d0646006839682fb00345924179801a2c020b5c00d1479054e006855282930034602413d801a30da09cc00d182d04d60068b48824f00345724121801a30c208dc00d14dd04560068a8e821f00345414107801a29ea080c00d153503fe0068a5c81ef003455240f5801a2aa2072c00d17cd034e00686e881973a0c73881991ced02d6066921a815b14fc6a240ab83522a5c30081ee814700343b7409f801a4fea048c09101421b4c61090b113be2ac2048c00d014230849858ac300ef42c4369933680e72914039854d1486003452692d910de4b4c5254073801a293451f885511aa1dfc8af8a4080e30034130405b8e42135c0d4874d0d8d00ce0068152802f06f41378566802b03fcb4f400d8aa2003400b80150066016c5368a6b01ee1d8c6f88a2c80b7005c00a80330a9e308402d8c0b00e2028454688f32e7227f40518a5a80e300cc2a780f721624044519405b801a0054019854f15160d2c09e870e801b003407b80150066153c6108a8d14f2006e24b83ac801b003400a80330a9e28cc51a84bf0aa2097c516400d8cce006c2a8800d184212fc12f805a801b005c00a80330a9e0034546405b802e0054019854f1621006e00c80150066153c2a88393128e2cf43118c21003616d43bc8a8c8037199c00a80330a9e2994131844514c1005e61080170036005401983a5111e20643bf91e325a629e200dc017002a00cc2a78a8526822a3200bc0150a9e00cc5488a9d097e154453892ad243e21b49698aac802b15446108017002a153c02d839300e2006c5de813518e60dbc015934b00e5006e1c9807722da027c04890b1003612ac14e401b80ee0e4c8b6809f0122153c9858b3f00ee0e4c8b6809f0eda4f7c2a780ab003632a432b8c4e8037153c00d8655188d02ae11c8077072645b404f876d27be024432080190a9e3c1c4468b6b17ba075c8fc8843117223743a787ff0d563a6a048c54f182a02445e8409f8a9e302c9a58c15054a2f4203bc3930a9e01dc605809f01762e7204fc54f0e3a08e41b7802b26963054650834b022a312a03bc54f00ee2f445ce8bd50e6a2eb203bc54f00ee3054048ccb30036312a03bd0b10956153c7274071802a005c610805b0a9e01c403b8815196501de00a80171842016c1c9854f00e200fc1d281bd182a0b7c5b793cb0df24fd40a8816302f605fc1718bd911c6239419685170efe1efc3c0894f0ace06b41e6849f055609640888e6a80e301c402d4073895631da038c393102a00fc85882d30a9e4f2c0b1817b02fe0b8c19681ed26822dcc0de92e3200e3a0446282590201016e2a78ec30066153c07b837900e231cc60a86e300b601cc5e8838d00ee359c1a582af093a06f412590811d5a092203bc54f01ee0de465981bd0d322dba039c54f01ee01cc9ef8ca702fa1d8c6594073858a03dc12e405b8a9e03dc038916d071a2f442a780f700b6200c8ea8c150c6e01cc1f093ab189501ce2a780f700b620043f480710dc227540e98de3115d016e9368b6e802f005c31b84bf1842016c05a8073181603d403b81eb26162e2203bd0b11816153c03b934b160a20dc4a3864118b101ce00b8c2100b602ac25f801500e602b4bd488ba80e7005c610805b015602d403986bd0dd602441c3809f019642c406983f50181034e58284bf25ca0fa462e40cb99ca2ecc0e98216813f12fc04f8179092231aa04fc387097e4dac431933522dd024603986eb002e308402d80ab016a12fc08385710122074c5d987a508b6034a048c3930dd61af425f871b29760c5c07296c5291206440a482bf236a2c2c8588bf7172e33941648ee524d901ce00b8c2100b602ac05a84bf0e3601cc66d80cb0dba2ecc0e98091020e0ff45fb8b970dfa0b248b4926c812300641c382d30b5e024404f810e8197339454a80c080e7005c610805b015601cc065410788ea33b205ac0171842016c05580b50196302c25f854f01ea003485889470c823eb40e340f584be0d2a065c0cb01a715d45fb40cba1622c1448e40b5802a4f2c40a815102f645bc0e5886303a621fc5d980ad0e0a) (q (ReplayFast.packedGroup 6 0xed400580a30ae60e84000807306de0aaa055c08d04460cf400c8099009e366c01580a30cbe0e8413a827b063218f41b3408d844659fc19e400d801a4bf4111400d801a013c1da80991f220d2473c800104460cf49c8819701860c1c07f825b1f9900b61168eaa801b088c04c8fe5005600b4055800d13c900b601580a31cfa366c0a0854b005a1abc00c8fdb2b8a55941a2900b011a5814116899d20063f442cf8257009203da04cc04f04460edc1de8111033a068c7d18253013250bc05f4111809e088c00c83b7077a37740d090890a963d72027d167009d018e1748c20809f3ffc111833d03c23f9c80d80a3044615cc0cb8e7f019a0964000829f009e053c8589014809f071480d834305be3c34031820b045a0444226827f1e9a04c4adc804e83c33f9c73f82590446030c00081b1853e4c2c03940eb800203aa08ec0010055035615781f8809300049f588d50efe012406a800f007e1534538915f14f90356024800f007e2a72024c8cb225e0e948368a75074a235c3c088d50efe232c3dc912f11a2211c36c8001037a231c0c1922107920f2c28d85170e86035410d86a3056a5d543f080490e8103f600093ea802f0e14015400f801e005c54e8ac11509005e00781bd000203f448088fd1e0e0e9400b9405118e4fac28d85170efe235c2b3878107920f2c10d86e681fb000418f88dd037a4faca8988cb243e44dc2fd87451559035e06a831f10de159c21380d70f821b649f5934f0d9a23442538847107a175c3c48049a75201240d8400f801e30840de80fd2a2629e207ec0010d9a003a06bc86911ae1a72036d6c3075e0894b0392cb285e088a007c00f007f00fc610800100e601b408e81bd0742078406b838b2a02402480b903301fa1b040c8874d003244ca0f0cc21037a0474036800103c225ec0c0900883c301b461081bd023a00fc0008191201104760d98073184204740ba854d000225ec9f588d70f022de45178925145904760d98073007e3084000933901ad01b6039803f184200042aa811d032200cc3a9806d037a0e847608f6d0232294c6088a30823b04740d980731842000499c8555007e035c610411d803215540398c210e4204743aa83150ea6155400081bd1eaa04641a08a72823b01cc610811d0e964eda08ec0190aaa1c8418a855500e600fc61081bd07423d3408c80d794a60bfc147406d837a0e847ff403f9842000451c803f037a28bc492854d145900fe51c81670626480c1d796c328221554039818d01fa0cbc19e822080430e14036400f80e64c2c54640018042054c00780d7019e003c06b930701ae0ae4007836b023a00fc000411d823a00841be81e11e0e010c54541e19842541408ec02106fa2a345608aac81af0084007837b06fa028414682c12a0a28ca067c0c52d9902de15e91e8804302dc010837b1542003c1b581672d8502debd1800e8043003cbd1854d06f60df401082c1145a1b640f08a2e8043003c1b58167040614f42a6872506f616fc01093f511ba48dc42a975d15c10086b348abb15661b640f08ab4802f124cbae400f816e003c3588020801f30841b88017001e3c1ca828bf6804330841b880b7001e2f4401083c116a9003e00780b7802e09e2007c01706e2033c5fb86d9019e003c05b837106d64afc1808371056607845db40cf802e035c05b800f019e0dc41398be9023a2afc59c42739a7e05b42dc85db06022e8c31986ef2162255206bc6cf016e003c067837101ae34fc0b685db060245545d140d781ae1bb436783710fce1f4c4fa40d78c5a3a5205bc01706e202dc06b8bf3283e237491b88550a9a0c0206bc627016e1b3c1b8801723722344465887f225e4e6c08e92e3167102de1b8801717ee0d2c36c8b771669003e1be8371001e296400b8a5f2eba232c8978182801f0dc41be8a57002e0dc41be8a5f001e293c36c81e114a1003e1b8837d14ae15341b8837d0cce23d400b8a5f11e209cc0079428802f0df41b8801701ae0dc41be801714ae06f452d95130a9a295200bc371002e0c3c180401786d64afc05b837117b60df452c80cf002e0dcc5e7837f02da4f545f1437fa69e0c021b9c54d16fd005e1b98bcf0a9a005c1804373837a159c96c886e81af02ec52740b786fe0dc41878301019e1b641b9848f06d60e1c24b975d1196487c2a680b70c9605b45d88bad01ae44dc15484430bf6120c8e985930b7216ec78843878a9a189c5e48717175d0dce1bf86d906e50dfe1b8830f0602189c1be8a510e2e1534139437386e20c3c180836b0c961c842f3823d2e16199429b844323760aa431388d31196224490f866f0ca644dc5d640cf86e20dec567837106f6033c0de9513014102d612b80b486cf19ec0cb43639df2157c77a435f80563db43a98f6e86a70d3c46e837506a649448a6435d897e1dda1abc15112f50ca68a780a0851f0ca45e2828f06e20d5cbbf8c7286af0acc62181bd06522f141478371068324942a68a1a86770b24584432986760ca42ab833e86770acc0b38329037a0ebc98396c316c60cf4114818d29690cb61a5803b8c4e00ea194c32911ba48dc19d832c867f0c4c90140d7816e488c65a80d703a60f84961433b851e2d8c19f833b2656321219fcc8f051e28dc050433b851e0e0c1be8a80865b48dc9f5828e8653323c9fa8b62863f11dc91b869c8637) (ReplayFast.packedGroup 6 0x1cdc106870327025704059828f035e01ac97c81430a1a3f4c263855503c61cdc381872105360c8400c80f90b2a03ac36540b38a46078c14087368163078c8bd85228153183c06d8030814b060450e409991a24faa042c6b70205017e15c8e3680634a4c15d401f803e59a41c480310146076c11781e701920c5a018c01f2cd205fc1208389003e46640b0808525f60b7c1268347006201c4015818510161e5c40487a7014a59a404c828b045e017a04cc02b0186002c04c8e6f0fbe39ca042c01f05be09341a38389006201c4015818510161e5c052966902c60b4cbaf824123320584171816f02ee23bc02f828b16b9017e7a080b100bd00c600f966902c65d7c1c4803105c605dc17940318712007c018838304824664b348725038a089412d831103ce5224042830b0152519c2d480c4814b116400f975f02a5007e1208389003e02dc0ed80a501664a3c01140b3803e02940e28154814b07bc00f8113014a069c050826f09e20842052c01f022607bc0528275051a04e40938335026a0b0c1d19507024207841878241071202dc14681c504b6088c05986a904ba286a13ac0a503de1bb41d289bb003e0e24033825b016607141118725044a044c12080b7051a1aa4131825da51e115c06283db04e902960f786ed003e0e2412e86d310aa234443f88d323aa18cc392822504b6110c05280670e1a16e4188848f08d109760f786ed003e044c14682e115b628dc59f41ef85ce069e1c480f4803f0e24051825d034e007a0eec0a303de028c9858230803f0974146815301460e240e885a3073230840ee81ef053a08443288629093a1be400f941483bb07740e48231093a42c41ec833083bb4e6c46f887f03ba0bec09a425d81460a340508325024e05f40ee825c864b0e24038811c864309b46a343098ea6399a0e3c26d0055034606680d11d09068e026804b1eb5068621e8520833b0c241b58067049a0abc00581c7249600cc05183a5074208c40d188d70f020f3c0d0819d1ed646847d84309849a0abc00581c7249600cc051836b00ce42e41e3828b06b6204c408880f1dbe3ec43f99237225e06940d1848902fa08c440281ee84d321e4908425f983a097a089c1db0226095a114c0bb0bce0c02075c7210449019e18482bf04d2019c1cc89330a3e03ac11442698e260afc00086d92576378a033c71308420afc000830904d2028c190893301d606f49f58229124a23542aa87370efe019c2b28519168d09a62108309057e024419a8b35058a2c2401f893304d2179c5a34309ad3a0c24376833501220c9432c8712864b0e9421082bf00021b64a10964900e618cc1468ab286130284b4e82bf074a1c4c836830911b90c8605181e2818b42cc06240a38cce028a09ec6670279017602e80c48633199c1964317862e031205bc0b701890c4621280c4806300c406240e781ce0312011c023018904a609480c483a3199c0e84109821203120d3c667034d04ce09980c4861f22b4062406780ce0312183c86701890bce1d980c485e33ccc06242eb8cce2fea16cc93501890af63338eac8577394406242b78d7e031215ac66705b10a4e6fb80c4851f363c062428798c2031213fce0d018909d670a80c484e7199c68f42678c420312049c0930189098642280c484b715cc06242578c26031212ad2bf0189094e94e80c4846b199cb84422d8b9a0312112c5bf0189088eb3280c4843b2254062421ba42e031210ac6890189083e34380c484171a0c06242018cfa03120fcc65f0189078e32e80c483c3196c06241db8c7e03120ebc63d0189075631c80c4838f199c2f241c5857603120e0c68d018906de34a80c4835f1a4c06241ad8d1e03120d5c6970189068e4848328833f1b6c76a40a3814647320c2c0010701033e067828c82d3000460440478c3e011a0aac3af044901be037833e829f08d417940f580020be2062c0c518421b64000872d11aa1dfc07a40d78db2000439688d50efe06f42b2851b0ace235c3c083cb0792086c06b414b87560d4a09ec0a30055045e0ac815506ea0b142fa85f306aa1d7c29a40c5829606bc06281c102b20a1c9da921f10da03d6969834a818b03140a88287029606bc0eb93b510c621fc971834a818b03141d7814e818b053c1cc8287037a0adc0d681c7111e1dfc0eb93cb27ea1be413088df11ca0b0c19786990fe61e04192832706f231f4107811701ea031409e920f0ace109c24f8740829f4f0c130885301ea0de4143814b035e075c0ea832f214a4794408414b8a9a052c0e381d50cb20a1c17594168297052c2aa80a32591052e0ed82f106960a1c0db81190146078c9b788cc828f107c61040b585a60c4201ec2150169007601e801c818f0d8c76440078016053c74c80cd006e051c1b5872f20364dc487c814b22ee3a9c06c90f50a023bac06387950f221e4c3ce90fb28d606140b4819f04023cac0038f7882d338c410a821d041e412487e90610b1e16ac2098dcf09e9053e1b5872f0316406a0a3c2672171050614b941a82631e2c3d49757052504460008f0881d3127424b8148815703a479e4099819a3522046d0fb1dfa06ac7c6404f84aa25fa016c16906da0c02006c00d0132013c11194892d8a02340a380c3005a24bc0888f4b1cda02ac7ed4111876a39e47a38fcd1fb2096c055c32100e50236027808d0156)))) (q (q (ReplayFast.packedGroup 6 0x358c166820480db0b5405180030212054a035c1d5143901a6072883103d1010e07482b4801b4dc4610850f001a010c248854d037a1cfc463829c80b70ae40d640438a9a3084006849100aa010c29e850f0e46072411284a326124f1a006c0550a9a3084287805b001a301c0968c6a801b143c02d8c210a9a00346018855119644bc9fa8f30801b143ca7d805b00aa30842a680430a7e1b3c37693190376159443f80690c663a541cc800d1c2501a64b989750dc9016e02a8c21052212ac0e5404384e6127424b82f50086052202cd5fb01e101562a6805480af07b41f98b4080ab000c610849d092e052401280010006308424e84970292189c39986d911a2119c05181f505920e9c9bf8a0325ce0bac1ab845080a70ec410e403f86ee0122013c3a5074208c2012c027007e0a9c01f8c21037a00940ac89f3042100fe6108027004a5e0403b8b6e804f009401f91671842000c006834704da00ac05780330b96155401385e70051009e006902f1116180c88c854d218e009c19a8d1c807f000c006802522ce30842e580e30aaa00fc174902f11160b4488c403f8006047409b838f007d0096012800322ce028c0068c210b96038c2aa8251205e222c88c84971651010600180a3001a08a4019402580a60ebc0298399008230840de802500ae035c5e8405380820004029805900a9015e02b811080b30c4c034935680a7014c02c801f1669016602980a1008200940f1800f229e232c90f805903ae016c1228267049e110c1b481510a6a2dba02dc63523e5016602980411842003c31a81bd00023cc4195405791aa1dfc44b4053808230840de8001004a014c02acb2d0d9a2ca2029c067067a00040f1801f239a0914049800f2a46242446b8781079e0aa4151806d28ce063414c4041984209241088c33054d009605182ab01460092013c54d08a100960008627004a06f401d8b2908c22d32012cb4f0e2e2d9a011c00302a5008601180a70041008e177802126162d3401086d321625384610402185660084051976100425dc46258021004600040104023837a0c62010c26f0566006c148400d857201c4001c0030a7e000c2aa8721004a0034189802100461d4c122836906ca1adc0c6831500ce0882011d1cd001b000c2aa806b004e1d4c6108023001a153401484530ce500a61748ec504fa37aa011c02700061d4c2aa87212bf6010406c95d7251e070c014809b0102039c011840d041638fc74782088083000c0138c210ea6155403580411d821a12020c1b305d23b140008040804f078c39080270eb61af40298187060e0634905803280a730840018555001a114c70940278a9a000c2aa8c21004e06f400093eb11aa1dfc2b38f490ac9009e001855500c63084012806b0a5e431c7e2805307fe06340c3818b004e446401585331e6a3a7c14e8149055a0a2c6c38495066e1302029cc2100061554035800d08a65692013c3ff031a061c0c5911900563cd474f849f0f690096001855529fe1c84610833d2d8a45dc00680bf28ce009c29d80250e96388a012c1f305f900360018025000615540358053000615543908755062a003400185550a9a0194091405395260ba47628001037a01062a689251bd5003600c80030aaa01ac3a994ff00ce339a001c1e3001a014c02b8c2100d61c84001897b181e019c19e860f1f5e015414d821e80070034029854d184201ac00184d729fe048c03285c300aa016c033400383c600340298057184201ac1d781e300ae0bdc14b8003082a1c0409d400388a6078c02b82970006519c06580370516345406682950a9a1c840de80590d921aec3ac8541056e19a4073901f03aa36c47ef82cf00de0cf4b6282df017e021ca7882591a8a0c1462b804080df06f421c8e8700ce0efc16f81931a8a0c34020c131008101660f1805705161524947803125265b143a680550486019a02bc737152e114c0d44053801a014c0c6820280a7063402986c9030e015c905826c80af061c364920b0c0602e2029c053001a0bdc03587210a921154227818700ae001413695d707323ecc77081a506be1fe403e83f118e1015e35e874d2416071a029c00d03c61d8410986bd030e0634905833d018500360f1805704361d841898175184201ac2a6817f030209ec00681c100a5015e0ba806b00ae01bc0f181670e4201e43ac854518420894099818100fe0a5415b80ad028e016203fc303028e351a03cc06b00de1d34610864d0b8501be903805780d60b7402b80792341015e02b806b05ba03ec2638503023e02040378455040e4a42037c06b05ba03ec0f18737023e01fc19f805722f64bf426387210c020e642818703044a0604037806704da089a037c019024a02941ea826080af078c03582dd098e4bf48bd87f918420854107805700aa15143ae83bf015901ae05885232b8201ac0a79631028605342aa806f181e4a3c26b406f8302085410084c70aaa078c39b870300de008c14a82e480df090c9478167064101ae03785450e42148c381855500d601bc05984c72702008c0b3817b03aa076c3658189234e030e13680b980ce42aa059c5230a8a344a037d37103c601ac1168523098e1554ae0897b181e4f74307928f09ae4674059806f06220642059c165032e0c4405c406b8a46155430f93711a2618440f185230aaa131c30f854902f6) (q (ReplayFast.packedGroup 6 0x3f200bc31d059a0bc4044818d1985001e003800100360e9419c4007802e015c22c800700361cf41d88020802f009c00382650036005c0bc946304dd009e00d86510e8a238c3bf8007074a287c49581590511008e050836d0511005e00d873d000e0ec400b802180360e9439e8e6700f1001e00f8006802f001c00b80cf0512008400d818311ba11dc01197430491008e010801b03062374164810a804315341378017800e0e3c00d83a5273601c4470802b1122217400b8021077e08cc060803502da18a4002402180360e949cd88df10fe008436982768043006c1d280070466005e00f873d0c8e0ccc03486d303b234fa003c01b000e008400b8073053e009c0b597a300460452013c3332a2a237c43f87f3074a2f5c42b86d5232e009c08740238042005c14f801b00e6545446f8467004637e40874023802e01cc010829f0666006ca8a88df10fe1fcc011816b10ae1b548cb802783f65d4c2dc826b01ed008e0108017003601cca8a88dd08ee001c9e581512d8e041a00bc01700e20abc43a800a802f005c1b582af0042001c00d83a50ca21cf4908826911c223942dc88910f02470c2478071001608d401180430a9a156c2e18472804706cc07883cd045602d415f4017800e01c400b80448043001c000804900e201141c2811c800f006c3288021007e006c1d2873d1cce0ec4011809f000e06f402c901a8047006c0108651004602540d8402384be0402010c01b074a1cf401082af0046399c04f800b037a01641d8901a8047008c010801b012a0862011c02100360e940008a49012a0aca010c04901fd006e01c802f071e04f401080270146000410c802304ca006c1524023804e028c00080230bce00be0108027004a028c1d08c2122ce00bc02486d912f100be07f8289055e0ccc2e392e28043009c0178021009206c2010c027007201c4051838f023a008c2f38020805f00948b381fc804f009c01c800103a20e3c0248385153e235c3c08e67055e002c02c8c2110ea0d340829486804f092c01384970395009e1258039004e001401797a3012e3c1a013c24b0072009c2a693cb1e0e054465c9220804f092c0de80271cce0ec487a888b203500e602a80250742011c01d82c90082189c00080910db651c41a7832f28e6067c989965511a21fc440889b5036a06e40cc8049046e17f411d87e9078e00e4191940d115e0aa4158804d0dfa074c0ef81ff15d233643e7800509361dd2020c0550076011c0178091004a03541b6832f0cca01040de90a503ee01d440981510fe61ca402e810f29b2045202ec32f214a205c3bf85f70eae06fa020c665020201042fb828480835d140f5403b80aa011c01d8219054a006c02082648077009400080bb000a017456781bd00762b2202ec00107421b6ca38832f033e234446b80490fd21e0411e978a80af15340024055808e038402a817d03d200bc1ce82c50a9a0fec7834055808e01540028057161e2f8408b854d1e0d015e002854d037a011c0708f072efe00ec5dd40558c4e011c0708c21037a12741954047803e0774000804900e201160ce802a805f0b9c011d5f1005e008c02a852300c601c488c402f804600bc1328285054e098c16383a7008a056c09185110a460d82022c2a7074e0a14002849d0a46011488b82d721e101162888262805f008c0178283000a057410b402f804a001405d82c90dfe13140028447073604640ac8bed047e2cbc43487f106a1008e011855502a5008e03892c8800b011c002807d0392009414e80710666010caf8802f067a430a002c02306020014023807d039200941d0800302720b2c9929372804701f402381c90146008a002c04700fa07240028301005b028c1b59307075e0174036400586d6011c1a3836f005a046c002802f808e07b403e81c9037a011450d80432be2054c2aa897b02ea409a002c23d00fa011c0e486650032011450d87030e42076c0e28225016e4c8403080ed000a132401783db00ba1ef43a9807e808b01f402381c9008a028c18084e303da00940de811904e204e402a805701023d4c813815b0245020602b807d008e072402280a3060207b401282710272015408c84e3057a3b047c1405780fa011c0e4804501460c040f6802504e204e402a8119074206f427195f1140e04ac1848ec10101011602381ed00fa07240018139004a0a741d08d21008a0ccc42c869f0fee4fda023c04700fa073a023c6d9008e000c000872d11a221fc610802525c630541d080d6808f028c180802505920e743138001008e0544266404782a60154043865301460c0401282c9073a000404986d909f62c240b488d100920aa43f480571436303c4bd8add2f0a011a02bc4bd00ad024e0438001037a00ea043c0a3060200945ff82ff180502061d381191ee501fe13f8b7d052501f603f807d00020204465912f010d020636c8080810f3144250407f803e01fa040d2df009101fe03f830100fa020452386470141020603f83011566052c03e407f80fa1cf407a830100fa0e3c03f882700e501fe180807f07520cec03e407f80fa0c042368b3a80fb04d49fa813503da237c43f92e3053901e6af8804321e9013e036833d00ce013c16082b90969013e06c82d500ce0cf403682b91b3e57ec0e18f6b028a05d478f94970282506c0f8905d0516002c027904080df) (ReplayFast.packedGroup 5 0x3c00f854d000a00442ae84e30e46001c01081a10a42255c06e82971c5a00740e684172aca019c82e81a31d0e42fc00990ca804356940058c21035601446748e9d1ab6012c0cc812f006e022c21389cd007a055c7eb401b8002005c122801928ce003c2a6800300221574003860109fe03cc1ac861b01a6075412b40198002005c00780150a9a000c39182b918420da470982db010a0c6c033811f00ca339a00bc001001e1c8c15c80070066005c0548224802f00040038052802b0004008800f0e460ae400381670a8e089401940038002003c001816702e609b417c40038c06003c008854d07fe0634000800705f209b400f804f2836019c1cc801700050046000800f002205d40c6801505f2080c1364015830e06340c7920a8023000400782b900221f6400a81670761005600082b9002238a40078c210a9a005403281430b850056000800f0572308400c80ab0a9a004471487d9000e00542a4860f0c2a006c2e184b3010650b486480011a62019a00dc0012c624f7402d401980020ae40088e29000e00640a182870a590066000800f0a9a0ae40088e290fb2001c61085c300ca0054094807b076250b418b80672191005639186b50d76131c35940118002003c39182b9000e308400c828b006200442a6805f0a921ad435d84c7002a00a489040118022308200ccc211276004696596251e79003e00c80010ab60ae40038021001e0234008831d05b1003e00082b90ab6008400d8ea11dfa57ec003815308b2075cafc87950f4e003c30a8023185a3e340b9816f05f23cdc9b489872191008e0038011063a06da007c00704ce003a010c0010572156c73180072bae026c0fc809d02a6075c29b401b80020ae406f8171027e30b200cc0010572156c92a8c20801f00041d8400380de0432000c019001e001c001801f03b600040f18721004a0e84177828902b20b241ae93b507f608dc302886506d6008c0ca925323aa095415092a9000900666108a950049003e0128019184200040038003001e09bc19992e3118a1e0401690a4801f308400c8a950036205c9838c2100ce003c852401b800220648f1829080333084000800700060bbc00c8a95051100660d8823906b900066108001260e006c00c80a0801f0dac0364001800e000c000801b001e312a00dc02521621b3c8d78110801f5e045db4001801e1b3c00095052b6e001c0018acd0033280c01240018032000418f88112962009200cc0070006006436790b1261e00140eb8077004a00041998abf013247645e5400f8036001c00186d9004a00040de8a030ee22494050800f04a6001200dc00700062f448f1881911aa))) (q (ReplayFast.packedGroup 2 0x3c00a854d000a000c008855d0e4614bc15c8007001635bc27784fd09fe1804006806504ae075406982ec801b308467480c70336023c81190291e26127c077815f0f6e1e8405e400b80020054007854d0006004415c801b001600346758d5a8017000400d82b928ce000c00b824500320a2c00580d1002a) (q (ReplayFast.packedGroup 1 0x4afd97a307621c8c00395d7015207e41838247030e06340358536800b000400780032f4609e41d882b9254e3082001c00f002214f40008017068e) (ReplayFast.packedGroup 0 0x415c800f0022000cbd183b1000a57ec9b48007031a14fc00481e4800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37033 : (runProg 6 (evenMask 217) (s37033,get4 s37033 0) p37033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h87 h91 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37033 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z7445,(R u1 Z4 1)⟩,⟨Z941,Z4692,Z941,Z941⟩,⟨Z1782,(R Z5657 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2732 53),Z6513,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3780,Z7646,(R u68 Z172 68)⟩,⟨(R u87 Z1157 87),(R Z5162 u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u110 Z1968 110),(R Z5800 u112 112),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2899,Z6788,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z430 65),Z4159,(R Z7807 u64 64),(R u65 Z430 65)⟩,⟨Z1322,Z5395,Z1322,Z1322⟩,⟨Z2235,Z5970,Z2235,Z2235⟩,⟨(R u121 Z3036 121),Z7038,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4493,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R Z1525 u14 14),(R Z5495 u91 91),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2572,Z6250,Z2572,Z2572⟩,⟨Z3339,Z7278,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,Z7469,(R u65 Z25 65)⟩,⟨Z992,(R Z4724 u124 124),Z992,Z992⟩,⟨(R u4 Z1831 4),(R (R Z5690 u112 112) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R Z6568 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3827,Z7688,(R u65 Z219 65)⟩,⟨(R u87 Z1178 87),(R Z5180 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2047,(R Z5825 u124 124),Z2047,Z2047⟩,⟨(R u57 Z2920 57),(R (R Z6882 u47 47) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4266,(R (R Z7847 u47 47) u64 64),(R Z543 u91 91)⟩,⟨Z1358,(R Z5415 u124 124),Z1358,Z1358⟩,⟨Z2267,Z6038,Z2267,Z2267⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7129,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4538 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5526,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2634,Z6322,Z2634,Z2634⟩,⟨Z3386,Z7332,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3696,(R Z7521 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z5091 u91 91) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1865,(R Z5721 u103 103),Z1865,Z1865⟩,⟨(R u117 Z2784 117),Z6634,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z334,Z3862,(R Z7720 u47 47),Z334⟩,⟨Z1235,(R (R Z5324 u91 91) u124 124),Z1235,Z1235⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5843 u112 112),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2940 121),Z6937,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4328 u91 91) u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5447 u91 91) u112 112),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u110 Z2326 110),Z6102,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R Z3233 u64 64),Z7183,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 Z778 32),Z4628,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1618 32),Z5553,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2671,(R Z6398 u64 64),Z2671,Z2671⟩,⟨Z3467,(R Z7385 u47 47),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3735,(R Z7604 u64 64),(R u4 Z154 4)⟩,⟨Z1101,(R Z5127 u103 103),Z1101,Z1101⟩,⟨Z1943,(R Z5746 u103 103),Z1943,Z1943⟩,⟨(R u117 Z2843 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3884,(R Z7760 u47 47),(R u68 Z372 68)⟩,⟨Z1289,Z5359,Z1289,Z1289⟩,⟨(R (R u42 Z2162 42) u46 46),Z5859,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z6998 u47 47),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4366 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1495,(R Z5477 u91 91),Z1495,Z1495⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6174,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3263,(R Z7237 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z888,(R Z4660 u112 112),Z888,Z888⟩,⟨Z1712,(R Z5571 u112 112),Z1712,Z1712⟩,⟨Z2704,Z6462,Z2704,Z2704⟩,⟨Z3547,(R Z7422 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3601,(R Z7450 u47 47),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R Z4700 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1799,(R Z5673 u112 112),Z1799,Z1799⟩,⟨(R u117 Z2737 117),(R Z6529 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3787,(R Z7657 u47 47),(R u1 Z176 1)⟩,⟨(R u87 Z1162 87),Z5167,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z1998 u47 47),(R Z5811 u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2903,(R Z6805 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u42 Z450 42),Z4171,(R Z7820 u47 47),(R u42 Z450 42)⟩,⟨Z1329,(R Z5399 u112 112),Z1329,Z1329⟩,⟨Z2239,Z5986,Z2239,Z2239⟩,⟨Z3072,Z7059,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z692 78),(R Z4502 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1534 78),(R Z5499 u91 91),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2582,Z6266,Z2582,Z2582⟩,⟨Z3353,(R Z7286 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7478 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z4732,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z5694,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),(R Z6592 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3831,Z7692,(R Z249 u14 14)⟩,⟨Z1182,Z5188,Z1182,Z1182⟩,⟨Z2055,Z5831,Z2055,Z2055⟩,⟨(R u57 Z2927 57),Z6908,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4290,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1366,(R (R Z5420 u91 91) u103 103),Z1366,Z1366⟩,⟨(R (R Z2292 u106 106) u124 124),Z6054,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7139,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4548 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1566,Z5530,Z1566,Z1566⟩,⟨Z2648,(R Z6340 u47 47),Z2648,Z2648⟩,⟨Z3417,Z7343,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3712,(R Z7538 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5098 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),(R Z5728 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),(R Z6652 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3868,(R (R Z7731 u47 47) u64 64),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),(R Z5329 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R (R Z5847 u112 112) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z6945 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4343 u91 91) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,(R Z5452 u91 91),Z1450,Z1450⟩,⟨Z2347,Z6122,Z2347,Z2347⟩,⟨Z3242,Z7191,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z840 65),Z4636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5559 u112 112),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2677,Z6414,Z2677,Z2677⟩,⟨Z3491,(R (R Z7396 u47 47) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3741,(R Z7620 u47 47),(R u68 Z160 68)⟩,⟨Z1114,Z5132,Z1114,Z1114⟩,⟨(R Z1948 u46 46),(R (R Z5750 u103 103) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2878,(R Z6730 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),(R Z3946 u112 112),Z7770,(R u68 Z379 68)⟩,⟨Z1299,(R (R Z5366 u103 103) u112 112),Z1299,Z1299⟩,⟨(R Z2210 u47 47),Z5864,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7006 u47 47),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z644,(R Z4410 u124 124),Z644,Z644⟩,⟨Z1499,(R Z5482 u91 91),Z1499,Z1499⟩,⟨(R (R Z2479 u47 47) u64 64),Z6197,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7245 u47 47),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z897,(R Z4668 u112 112),Z897,Z897⟩,⟨(R u42 Z1729 42),Z5576,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2716 u124 124),(R Z6489 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3566,Z7428,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,Z7454,(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z4710 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,Z5681,Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z6538,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3799,(R Z7672 u64 64),(R u1 Z187 1)⟩,⟨(R u87 Z1166 87),Z5171,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2032,Z5816,Z2032,Z2032⟩,⟨Z2907,Z6830,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z478 78),(R Z4180 u124 124),(R Z7830 u47 47),(R u78 Z478 78)⟩,⟨Z1336,Z5403,Z1336,Z1336⟩,⟨(R u42 Z2243 42),Z6002,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3076,(R Z7079 u47 47),Z3076,Z3076⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4509,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1544,(R Z5504 u91 91),Z1544,Z1544⟩,⟨Z2602,Z6294,Z2602,Z2602⟩,⟨Z3372,Z7295,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,(R Z7486 u47 47),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z5079,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z5700,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),(R Z6600 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3839,Z7697,(R Z254 u14 14)⟩,⟨(R u32 Z1200 32),(R Z5313 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5835 u124 124),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2931 121),(R Z6916 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4301 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1398,(R Z5425 u91 91),Z1398,Z1398⟩,⟨(R (R Z2316 u46 46) u47 47),Z6070,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3183 u46 46),(R Z7160 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4592,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5536 u103 103),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2661,Z6354,Z2661,Z2661⟩,⟨Z3428,(R Z7352 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3718,(R Z7560 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R Z5104 u103 103),Z1082,Z1082⟩,⟨(R u117 Z1907 117),(R (R Z5734 u103 103) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),(R Z6670 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3876,(R Z7740 u64 64),(R u4 Z351 4)⟩,⟨(R u57 Z1254 57),Z5336,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2131 u106 106),(R (R Z5851 u112 112) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2948 57),Z6972,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z599,(R Z4350 u91 91),Z599,Z599⟩,⟨Z1470,(R (R Z5458 u91 91) u103 103),Z1470,Z1470⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6138,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3246,Z7197,Z3246,Z3246⟩⟩,⟨⟨Z859,(R Z4640 u124 124),Z859,Z859⟩,⟨Z1659,(R Z5563 u124 124),Z1659,Z1659⟩,⟨Z2684,Z6430,Z2684,Z2684⟩,⟨Z3500,Z7401,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3760,Z7633,(R u68 Z164 68)⟩,⟨Z1121,Z5137,Z1121,Z1121⟩,⟨(R u110 Z1952 110),Z5792,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2884 u64 64),(R Z6761 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4133,Z7782,(R u1 Z398 1)⟩,⟨Z1310,(R (R Z5370 u103 103) u124 124),Z1310,Z1310⟩,⟨Z2224,(R Z5869 u124 124),Z2224,Z2224⟩,⟨(R u57 Z3002 57),(R Z7021 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4420,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1504 32),(R Z5486 u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6222 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3317,(R Z7256 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z911,(R Z4672 u112 112),Z911,Z911⟩,⟨(R Z1760 u106 106),Z5582,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2722 53),Z6493,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3574,Z7434,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7459,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z4719,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),Z5686,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),(R Z6558 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3806,(R Z7679 u47 47),(R u65 Z212 65)⟩,⟨(R u87 Z1174 87),(R (R Z5175 u112 112) u124 124),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2039,(R (R Z5820 u112 112) u124 124),Z2039,Z2039⟩,⟨Z2911,(R Z6855 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u15 Z512 15),Z4187,(R Z7836 u64 64),(R u15 Z512 15)⟩,⟨Z1340,Z5408,Z1340,Z1340⟩,⟨(R u42 Z2254 42),Z6022,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7118,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4524 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1553,(R Z5508 u91 91),Z1553,Z1553⟩,⟨Z2609,Z6310,Z2609,Z2609⟩,⟨Z3378,Z7301,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,Z7507,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z5084,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z5704,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2780 117),(R Z6618 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z277,Z3858,(R Z7704 u64 64),Z277⟩,⟨(R u87 Z1211 87),(R Z5319 u91 91),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2082 u112 112),(R Z5839 u112 112),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2936 121),Z6927,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4306,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1413 32),(R Z5430 u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2321 u47 47),(R Z6090 u47 47),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u110 Z3200 110),Z7173,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4612 u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1611 32),(R Z5540 u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2666,Z6378,Z2666,Z2666⟩,⟨Z3460,Z7365,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3724,(R Z7577 u64 64),(R u4 Z144 4)⟩,⟨Z1090,Z5111,Z1090,Z1090⟩,⟨Z1924,(R Z5739 u103 103),Z1924,Z1924⟩,⟨(R u53 Z2820 53),(R Z6685 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3880,(R Z7753 u64 64),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R Z5352 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2151 42),Z5855,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6983,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4355 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1474,(R (R Z5462 u91 91) u103 103),Z1474,Z1474⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6158 u47 47),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3258,(R Z7224 u47 47),Z3258,Z3258⟩⟩,⟨⟨Z879,(R Z4652 u112 112),Z879,Z879⟩,⟨(R u65 Z1694 65),(R Z5567 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2692,Z6450,Z2692,Z2692⟩,⟨Z3530,Z7411,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3764,(R Z7640 u47 47),(R u68 Z168 68)⟩,⟨Z1126,(R (R Z5145 u103 103) u124 124),Z1126,Z1126⟩,⟨(R u110 Z1961 110),(R Z5796 u112 112),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2893,Z6781,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z422 65),(R Z4146 u103 103),(R Z7790 u64 64),(R u65 Z422 65)⟩,⟨Z1315,(R Z5390 u112 112),Z1315,Z1315⟩,⟨Z2230,Z5954,Z2230,Z2230⟩,⟨(R u57 Z3012 57),(R Z7030 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4480,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1511 32),(R (R (R Z5491 u91 91) u112 112) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6234,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3331,(R Z7264 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z916,Z4678,Z916,Z916⟩,⟨(R Z1764 u106 106),Z5586,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2727 53),Z6498,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3581,Z7439,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,Z7446,(R u1 Z8 1)⟩,⟨(R Z942 u23 23),Z4693,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1787,(R (R Z5660 u103 103) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2734 53),Z6514,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3782,Z7647,(R u68 Z173 68)⟩,⟨(R u87 Z1158 87),Z5163,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1973,(R Z5801 u112 112),Z1973,Z1973⟩,⟨Z2900,(R Z6790 u47 47),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z431 65),Z4166,(R Z7811 u64 64),(R u65 Z431 65)⟩,⟨Z1325,Z5396,Z1325,Z1325⟩,⟨Z2236,Z5974,Z2236,Z2236⟩,⟨(R u121 Z3037 121),Z7042,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4498,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1531,(R (R Z5496 u91 91) u124 124),Z1531,Z1531⟩,⟨Z2573,Z6254,Z2573,Z2573⟩,⟨Z3341,(R Z7280 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7473 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4726 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R Z5691 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,Z6570,Z2753,Z2753⟩⟩,⟨⟨Z225,Z3828,Z7689,Z225⟩,⟨(R u87 Z1179 87),(R Z5184 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2050,Z5827,Z2050,Z2050⟩,⟨(R u57 Z2921 57),(R Z6900 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4278,(R Z7848 u64 64),(R (R Z544 u79 79) u91 91)⟩,⟨Z1362,(R Z5416 u124 124),Z1362,Z1362⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6042,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7132,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4540 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 Z1560 32),Z5527,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2635,Z6326,Z2635,Z2635⟩,⟨Z3412,Z7333,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3707,Z7522,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5094 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R (R Z5722 u103 103) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2785 117),(R Z6642 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3863,(R Z7722 u64 64),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R Z5325 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z5844 u112 112) u124 124),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2941 121),Z6940,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4336 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5448 u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u110 Z2328 110),Z6106,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7185 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4629,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1620 32),Z5555,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2672,Z6402,Z2672,Z2672⟩,⟨Z3477,(R Z7387 u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3737,(R Z7611 u64 64),(R u4 Z156 4)⟩,⟨Z1103,Z5129,Z1103,Z1103⟩,⟨(R Z1945 u46 46),(R (R Z5747 u103 103) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z6708 u47 47) u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3885,(R Z7762 u64 64),(R u68 Z373 68)⟩,⟨Z1290,(R Z5360 u124 124),Z1290,Z1290⟩,⟨Z2189,(R Z5860 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2977 121),(R Z7000 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4374,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1496,(R (R Z5478 u91 91) u124 124),Z1496,Z1496⟩,⟨(R (R Z2476 u46 46) u47 47),Z6182,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3292,Z7238,Z3292,Z3292⟩⟩,⟨⟨Z889,(R (R Z4662 u112 112) u124 124),Z889,Z889⟩,⟨(R u42 Z1717 42),Z5573,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R Z2713 u124 124),Z6470,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3550,Z7423,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3602,Z7451,(R u1 Z13 1)⟩,⟨Z970,Z4701,Z970,Z970⟩,⟨Z1805,Z5676,Z1805,Z1805⟩,⟨(R u117 Z2738 117),(R Z6530 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3789,(R Z7659 u64 64),(R u1 Z180 1)⟩,⟨(R u87 Z1163 87),Z5168,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z1999 u47 47),Z5812,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2904,Z6824,Z2904,Z2904⟩⟩,⟨⟨(R u42 Z456 42),Z4175,(R Z7822 u64 64),(R u42 Z456 42)⟩,⟨Z1330,(R (R Z5400 u112 112) u124 124),Z1330,Z1330⟩,⟨Z2240,Z5990,Z2240,Z2240⟩,⟨(R Z3073 u64 64),Z7071,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4503 u124 124),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1535,(R (R Z5500 u91 91) u124 124),Z1535,Z1535⟩,⟨Z2585,Z6270,Z2585,Z2585⟩,⟨Z3355,(R Z7290 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3671,(R Z7480 u47 47),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z5074,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R Z5695 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),Z6594,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3833,(R Z7694 u47 47),(R Z250 u14 14)⟩,⟨(R u32 Z1193 32),(R Z5190 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2056,(R Z5832 u124 124),Z2056,Z2056⟩,⟨(R u57 Z2928 57),Z6911,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4293,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,(R Z5422 u91 91),Z1367,Z1367⟩,⟨(R (R Z2293 u112 112) u124 124),Z6058,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3180 u64 64),(R Z7144 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4549 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1569 15),Z5531,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2649,Z6342,Z2649,Z2649⟩,⟨Z3422,Z7344,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3713,Z7541,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5099 u91 91) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),(R (R Z5729 u103 103) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2789 117),Z6654,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3873,(R Z7732 u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),Z5331,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2125 121),(R Z5848 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),(R Z6958 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4344 u91 91) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1459,(R Z5453 u91 91),Z1459,Z1459⟩,⟨(R u110 Z2382 110),Z6126,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3243,Z7192,Z3243,Z3243⟩⟩,⟨⟨(R u65 Z843 65),(R Z4637 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5560,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2678,Z6418,Z2678,Z2678⟩,⟨Z3493,(R Z7397 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R Z7622 u64 64),(R u68 Z161 68)⟩,⟨Z1115,Z5134,Z1115,Z1115⟩,⟨(R Z1949 u46 46),(R (R Z5751 u103 103) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2880 u64 64),Z6733,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,Z3954,(R Z7775 u64 64),Z387⟩,⟨Z1300,(R Z5367 u103 103),Z1300,Z1300⟩,⟨(R Z2212 u47 47),(R Z5866 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2999,(R Z7008 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z645,Z4416,Z645,Z645⟩,⟨Z1500,(R Z5483 u91 91),Z1500,Z1500⟩,⟨(R (R Z2480 u46 46) u64 64),Z6202,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7247 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z899,(R Z4669 u112 112),Z899,Z899⟩,⟨Z1735,(R Z5578 u124 124),Z1735,Z1735⟩,⟨(R Z2717 u124 124),(R Z6490 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3568,Z7429,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,Z7455,(R u1 Z17 1)⟩,⟨(R u4 Z980 4),(R Z4712 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1816 u103 103),Z5683,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2742 117),Z6546,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3800,Z7673,(R u65 Z202 65)⟩,⟨(R u87 Z1167 87),(R Z5172 u112 112),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2033,(R Z5817 u112 112),Z2033,Z2033⟩,⟨Z2908,Z6831,Z2908,Z2908⟩⟩,⟨⟨(R Z490 u106 106),Z4182,(R (R Z7831 u47 47) u64 64),(R Z490 u106 106)⟩,⟨Z1337,Z5404,Z1337,Z1337⟩,⟨(R u42 Z2245 42),Z6006,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3077 u64 64),(R Z7081 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4511,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u78 Z1545 78),(R Z5505 u91 91),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2606,Z6298,Z2606,Z2606⟩,⟨Z3373,Z7296,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R (R Z7487 u47 47) u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z5080,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z5701,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),Z6602,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3840,Z7698,(R u78 Z262 78)⟩,⟨(R u32 Z1202 32),(R Z5315 u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5836 u124 124),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2932 121),Z6917,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4302 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1401 32),(R Z5427 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6074,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7164 u47 47),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z758,(R Z4596 u112 112),Z758,Z758⟩,⟨(R u32 Z1607 32),(R Z5537 u103 103),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2662,Z6358,Z2662,Z2662⟩,⟨Z3430,(R Z7359 u47 47),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3719,(R Z7566 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1084,Z5106,Z1084,Z1084⟩,⟨(R u117 Z1914 117),(R (R (R Z5735 u103 103) u112 112) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2809 53),(R Z6677 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3877,Z7743,(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),(R Z5337 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2138 42),(R Z5852 u112 112),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z6973,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4352 u91 91),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1471,(R (R Z5459 u91 91) u103 103),Z1471,Z1471⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6142,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3247,(R Z7199 u47 47),Z3247,Z3247⟩⟩,⟨⟨Z864,Z4648,Z864,Z864⟩,⟨(R u1 Z1663 1),Z5564,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2689,Z6442,Z2689,Z2689⟩,⟨Z3505,Z7402,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3761,Z7634,(R u68 Z165 68)⟩,⟨Z1123,(R Z5139 u103 103),Z1123,Z1123⟩,⟨(R u110 Z1955 110),(R Z5793 u124 124),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2885 u64 64),(R Z6763 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4134,(R Z7784 u47 47),(R u65 Z415 65)⟩,⟨Z1311,(R Z5372 u103 103),Z1311,Z1311⟩,⟨Z2225,(R Z5870 u124 124),Z2225,Z2225⟩,⟨(R u57 Z3003 57),(R Z7024 u47 47),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4469 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1505,(R Z5487 u91 91),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6224 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3319,Z7259,Z3319,Z3319⟩⟩,⟨⟨Z913,Z4673,Z913,Z913⟩,⟨Z1761,Z5583,Z1761,Z1761⟩,⟨(R u53 Z2724 53),Z6494,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3575,Z7435,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7460 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z4721 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R Z5687 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),Z6562,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3808,(R Z7681 u64 64),(R u65 Z213 65)⟩,⟨(R u87 Z1175 87),(R Z5176 u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2042,(R Z5821 u112 112),Z2042,Z2042⟩,⟨(R u57 Z2914 57),Z6858,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z517,Z4188,(R Z7840 u47 47),Z517⟩,⟨Z1342,(R Z5409 u124 124),Z1342,Z1342⟩,⟨(R u42 Z2255 42),(R Z6026 u64 64),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7120,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4528 u103 103) u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1554 32),(R Z5521 u103 103),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2611,Z6312,Z2611,Z2611⟩,⟨Z3380,Z7302,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3690,(R Z7511 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5085 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),(R Z5705 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2781 117),Z6622,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z281,Z3859,Z7707,Z281⟩,⟨(R u87 Z1212 87),(R (R Z5320 u91 91) u112 112),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2083,(R (R Z5840 u112 112) u124 124),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z6929 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4314 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1418,(R (R Z5443 u91 91) u103 103),Z1418,Z1418⟩,⟨(R u110 Z2322 110),Z6094,(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3206,Z7177,Z3206,Z3206⟩⟩,⟨⟨(R u15 Z767 15),(R Z4622 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u32 Z1612 32),(R Z5541 u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2667,Z6382,Z2667,Z2667⟩,⟨Z3462,(R Z7367 u47 47),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3729,Z7586,(R u4 Z146 4)⟩,⟨Z1093,(R Z5112 u124 124),Z1093,Z1093⟩,⟨Z1925,(R (R Z5740 u103 103) u124 124),Z1925,Z1925⟩,⟨(R u117 Z2833 117),(R Z6686 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3881,Z7754,(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5355,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u42 Z2157 42) u46 46),Z5856,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 Z2953 57),Z6985,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z618,(R (R Z4358 u91 91) u124 124),Z618,Z618⟩,⟨Z1476,(R (R Z5463 u91 91) u103 103),Z1476,Z1476⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6162,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3259,(R Z7226 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z882,(R Z4653 u112 112),Z882,Z882⟩,⟨(R u65 Z1698 65),(R Z5568 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2693,Z6454,Z2693,Z2693⟩,⟨Z3531,Z7413,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,Z7641,(R u68 Z169 68)⟩,⟨Z1127,(R Z5146 u103 103),Z1127,Z1127⟩,⟨Z1963,(R Z5797 u112 112),Z1963,Z1963⟩,⟨Z2895,Z6782,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z424 65),(R Z4148 u103 103),(R (R Z7795 u47 47) u64 64),(R u65 Z424 65)⟩,⟨Z1316,Z5391,Z1316,Z1316⟩,⟨Z2232,Z5958,Z2232,Z2232⟩,⟨(R u57 Z3013 57),(R Z7034 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4486 u112 112),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 Z1513 32),(R (R Z5492 u91 91) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6238,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3333,(R Z7269 u47 47),Z3333,Z3333⟩⟩,⟨⟨Z917,Z4680,Z917,Z917⟩,⟨Z1765,(R Z5654 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2728 53),Z6502,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3585,(R Z7441 u47 47),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,Z7447,(R u1 Z9 1)⟩,⟨(R u87 Z950 87),Z4696,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1788,(R Z5661 u103 103),Z1788,Z1788⟩,⟨(R u53 Z2735 53),Z6515,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3783,(R Z7649 u47 47),(R u68 Z174 68)⟩,⟨(R u87 Z1160 87),(R Z5165 u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1981,(R Z5804 u124 124),Z1981,Z1981⟩,⟨Z2901,(R Z6792 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z436,Z4167,(R (R Z7816 u47 47) u64 64),Z436⟩,⟨Z1326,(R Z5397 u112 112),Z1326,Z1326⟩,⟨Z2237,Z5978,Z2237,Z2237⟩,⟨(R u121 Z3039 121),Z7048,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4500,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1532 78),(R Z5497 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2576,Z6258,Z2576,Z2576⟩,⟨Z3351,(R Z7282 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7474,(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z4727 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),(R Z5692 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),Z6578,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,Z3829,Z7690,Z228⟩,⟨(R u87 Z1180 87),Z5185,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2052,Z5828,Z2052,Z2052⟩,⟨(R u57 Z2922 57),Z6901,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4282,(R (R Z7852 u47 47) u64 64),(R (R Z545 u79 79) u91 91)⟩,⟨Z1363,Z5417,Z1363,Z1363⟩,⟨(R (R Z2290 u106 106) u112 112),Z6046,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7134 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4542 u103 103) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5528,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2639,Z6330,Z2639,Z2639⟩,⟨Z3413,(R Z7340 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3708,Z7526,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5095 u91 91) u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u53 Z1874 53),(R (R Z5725 u103 103) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),Z6646,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3864,(R Z7724 u47 47),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R Z5326 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R Z5845 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z6941,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4338 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5450 u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u110 Z2330 110),Z6110,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7187 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4632,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1623 32),(R Z5556 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2674,Z6406,Z2674,Z2674⟩,⟨Z3488,(R Z7391 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3738,(R Z7615 u47 47),(R u4 Z157 4)⟩,⟨Z1108,Z5130,Z1108,Z1108⟩,⟨(R Z1946 u46 46),(R Z5748 u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6710 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3886,(R (R Z7767 u47 47) u64 64),(R u68 Z377 68)⟩,⟨Z1294,Z5361,Z1294,Z1294⟩,⟨Z2193,(R Z5861 u124 124),Z2193,Z2193⟩,⟨(R u121 Z2979 121),Z7003,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4380 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1497,(R Z5480 u91 91),Z1497,Z1497⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6186,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7239,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z890,(R (R Z4664 u112 112) u124 124),Z890,Z890⟩,⟨(R u42 Z1720 42),(R Z5574 u124 124),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2714 u124 124),Z6474,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3563,Z7424,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,(R Z7452 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4705,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1813 u103 103),(R Z5677 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2739 117),(R Z6531 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3795,Z7662,(R u1 Z182 1)⟩,⟨(R u87 Z1164 87),(R Z5169 u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2001 u47 47),(R Z5814 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2905,(R Z6828 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R Z461 u14 14),(R Z4178 u124 124),(R Z7824 u47 47),(R Z461 u14 14)⟩,⟨Z1331,(R Z5401 u112 112),Z1331,Z1331⟩,⟨Z2241,Z5994,Z2241,Z2241⟩,⟨(R Z3074 u64 64),Z7073,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4504 u124 124),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1536 78),(R Z5502 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2599,Z6274,Z2599,Z2599⟩,⟨Z3357,(R (R Z7291 u47 47) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z7481,(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z5076,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5698,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z6597 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z251,Z3835,Z7695,Z251⟩,⟨(R u32 Z1196 32),(R Z5191 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2068,Z5833,Z2068,Z2068⟩,⟨(R u57 Z2929 57),Z6912,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4294,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,(R Z5423 u91 91),Z1394,Z1394⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6062,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7149 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4551 u103 103),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u15 Z1572 15),(R Z5534 u103 103),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2659,(R Z6346 u64 64),Z2659,Z2659⟩,⟨Z3424,Z7348,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3715,(R Z7551 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,(R Z5100 u91 91),Z1076,Z1076⟩,⟨(R u117 Z1903 117),(R Z5730 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R Z6662 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z3874,Z7735,(R u4 Z346 4)⟩,⟨(R u57 Z1251 57),Z5332,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2126 121),(R Z5849 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R Z6968 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),(R Z4346 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1464,(R (R Z5456 u91 91) u103 103),Z1464,Z1464⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6130,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3244,Z7193,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z845 65),(R Z4638 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5561,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2680,Z6422,Z2680,Z2680⟩,⟨Z3495,Z7399,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,(R (R Z7631 u47 47) u64 64),(R u68 Z162 68)⟩,⟨Z1116,(R Z5135 u124 124),Z1116,Z1116⟩,⟨(R Z1950 u46 46),(R Z5752 u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2881 u64 64),Z6740,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4126,(R Z7779 u47 47),(R u1 Z389 1)⟩,⟨Z1302,(R Z5368 u103 103),Z1302,Z1302⟩,⟨Z2220,(R Z5867 u124 124),Z2220,Z2220⟩,⟨(R u57 Z3000 57),(R Z7015 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4417,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1501 32),(R Z5484 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2507,Z6210,Z2507,Z2507⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7248,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z901,(R Z4670 u112 112),Z901,Z901⟩,⟨Z1744,Z5579,Z1744,Z1744⟩,⟨(R Z2718 u124 124),(R Z6491 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3570,(R Z7431 u47 47),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,Z7456,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z4713,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1817 u103 103),(R Z5684 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2744 117),Z6549,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3801,(R Z7675 u47 47),(R u65 Z206 65)⟩,⟨(R u87 Z1169 87),(R Z5173 u112 112),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2035,(R Z5818 u112 112),Z2035,Z2035⟩,⟨Z2909,Z6843,Z2909,Z2909⟩⟩,⟨⟨Z493,Z4183,(R Z7832 u64 64),Z493⟩,⟨Z1338,(R Z5405 u124 124),Z1338,Z1338⟩,⟨Z2248,Z6010,Z2248,Z2248⟩,⟨(R Z3078 u64 64),Z7087,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4512,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u78 Z1546 78),(R (R Z5506 u91 91) u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2607,Z6302,Z2607,Z2607⟩,⟨Z3375,Z7298,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R Z7488 u64 64),Z35⟩,⟨(R u68 Z1016 68),(R Z5081 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),(R Z5702 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),Z6606,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3841,Z7699,(R u78 Z268 78)⟩,⟨(R Z1205 u23 23),(R (R Z5316 u91 91) u103 103),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R (R Z2080 u103 103) u112 112),Z5837,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2933 121),Z6923,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4303 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1407 32),(R (R Z5428 u91 91) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6078,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u110 Z3196 110),(R Z7166 u64 64),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4600,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1608 32),(R Z5538 u103 103),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2663,Z6362,Z2663,Z2663⟩,⟨Z3441,(R Z7361 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3721,Z7567,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1087,Z5107,Z1087,Z1087⟩,⟨(R u117 Z1917 117),(R (R Z5736 u103 103) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),(R Z6678 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3878,(R Z7745 u47 47),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),Z5338,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2140 42),Z5853,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2950 57),(R Z6979 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4353 u91 91),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1472,(R (R Z5460 u91 91) u103 103),Z1472,Z1472⟩,⟨Z2439,Z6146,Z2439,Z2439⟩,⟨Z3256,(R Z7201 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z869,(R Z4649 u112 112),Z869,Z869⟩,⟨(R u65 Z1689 65),Z5565,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2690,(R Z6446 u64 64),Z2690,Z2690⟩,⟨Z3512,Z7406,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3762,Z7637,(R u68 Z166 68)⟩,⟨Z1124,(R (R Z5141 u103 103) u112 112),Z1124,Z1124⟩,⟨Z1957,Z5794,Z1957,Z1957⟩,⟨Z2890,Z6770,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z418 65),Z4135,(R Z7786 u64 64),(R u65 Z418 65)⟩,⟨Z1312,(R Z5383 u112 112),Z1312,Z1312⟩,⟨Z2226,Z5871,Z2226,Z2226⟩,⟨(R u57 Z3010 57),(R Z7026 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4471 u103 103),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1507,(R (R Z5488 u91 91) u112 112),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6226,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3321,Z7260,Z3321,Z3321⟩⟩,⟨⟨Z914,Z4674,Z914,Z914⟩,⟨(R Z1762 u106 106),(R Z5584 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2725 53),Z6495,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3578,Z7437,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7467 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z4722 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R Z5688 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),(R Z6565 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3823,(R (R Z7686 u47 47) u64 64),(R u65 Z214 65)⟩,⟨(R u87 Z1176 87),(R Z5177 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2044,(R Z5822 u112 112),Z2044,Z2044⟩,⟨(R u57 Z2917 57),(R Z6873 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z523,(R Z4254 u91 91),(R (R Z7841 u47 47) u64 64),Z523⟩,⟨Z1346,(R Z5412 u124 124),Z1346,Z1346⟩,⟨(R u42 Z2256 42),Z6030,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7123,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4533 u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5524,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2613,Z6314,Z2613,Z2613⟩,⟨Z3382,(R Z7304 u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,Z7512,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5086,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1863 68),(R Z5706 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2782 117),(R Z6626 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z304 u23 23),Z3860,(R Z7711 u64 64),(R Z304 u23 23)⟩,⟨Z1224,(R Z5321 u91 91),Z1224,Z1224⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5841 u112 112),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2938 121),(R Z6931 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4322 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5445 u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u110 Z2323 110),(R Z6098 u64 64),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3211,Z7179,Z3211,Z3211⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4624 u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1614 32),Z5551,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2668,(R Z6390 u47 47),Z2668,Z2668⟩,⟨Z3463,(R Z7369 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3732,(R Z7587 u64 64),(R u4 Z152 4)⟩,⟨Z1098,Z5113,Z1098,Z1098⟩,⟨Z1936,(R Z5742 u103 103),Z1936,Z1936⟩,⟨(R u117 Z2834 117),(R Z6687 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3882,(R Z7756 u47 47),(R u68 Z367 68)⟩,⟨(R Z1282 u91 91),(R Z5356 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z5857 u124 124),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6989 u47 47),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z619,(R Z4362 u91 91),Z619,Z619⟩,⟨Z1485,(R (R Z5474 u91 91) u112 112),Z1485,Z1485⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6166 u64 64),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3260,Z7228,Z3260,Z3260⟩⟩,⟨⟨Z885,(R Z4656 u112 112),Z885,Z885⟩,⟨(R u65 Z1700 65),(R (R Z5569 u112 112) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2695,Z6456,Z2695,Z2695⟩,⟨Z3534,Z7414,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3776,(R Z7642 u64 64),(R u68 Z170 68)⟩,⟨Z1128,(R Z5147 u103 103),Z1128,Z1128⟩,⟨(R u110 Z1964 110),(R Z5798 u112 112),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z2896,Z6783,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z427 65),Z4157,(R Z7796 u64 64),(R u65 Z427 65)⟩,⟨Z1317,Z5393,Z1317,Z1317⟩,⟨Z2233,Z5962,Z2233,Z2233⟩,⟨(R u57 Z3014 57),(R (R Z7035 u47 47) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4488 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1515 32),(R (R Z5493 u91 91) u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6242,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3335,(R Z7275 u47 47),Z3335,Z3335⟩⟩,⟨⟨(R Z938 u23 23),(R Z4682 u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1771,(R Z5655 u103 103),Z1771,Z1771⟩,⟨(R u53 Z2729 53),Z6506,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3589,(R Z7443 u64 64),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3596,Z7448,(R u1 Z10 1)⟩,⟨(R u87 Z956 87),(R Z4697 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1789,(R Z5662 u103 103),Z1789,Z1789⟩,⟨(R u53 Z2736 53),Z6526,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z175,Z3784,(R Z7651 u64 64),Z175⟩,⟨(R u87 Z1161 87),Z5166,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1984,(R Z5808 u124 124),Z1984,Z1984⟩,⟨Z2902,Z6801,Z2902,Z2902⟩⟩,⟨⟨Z440,Z4169,(R Z7817 u64 64),Z440⟩,⟨Z1328,(R Z5398 u112 112),Z1328,Z1328⟩,⟨Z2238,Z5982,Z2238,Z2238⟩,⟨Z3060,Z7053,Z3060,Z3060⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4501 u124 124),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1533,(R Z5498 u91 91),Z1533,Z1533⟩,⟨Z2581,Z6262,Z2581,Z2581⟩,⟨Z3352,(R Z7284 u47 47),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7476 u47 47),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z4728 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z5693,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),Z6582,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z238,Z3830,Z7691,Z238⟩,⟨(R u87 Z1181 87),(R Z5187 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2053,(R Z5829 u124 124),Z2053,Z2053⟩,⟨(R u57 Z2926 57),Z6902,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z546,Z4284,Z546,Z546⟩,⟨Z1364,(R Z5419 u91 91),Z1364,Z1364⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6050,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3158,(R Z7136 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4544 u103 103) u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1565 15),(R Z5529 u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2646,(R Z6338 u47 47),Z2646,Z2646⟩,⟨Z3415,(R Z7342 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7530 u64 64),Z88⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5096 u91 91),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u53 Z1879 53),(R Z5727 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),(R Z6650 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3866,(R Z7726 u64 64),(R u4 Z340 4)⟩,⟨(R u57 Z1244 57),Z5328,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),(R Z5846 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),(R Z6943 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4341 u91 91) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R (R Z5451 u91 91) u124 124),Z1447,Z1447⟩,⟨Z2336,Z6114,Z2336,Z2336⟩,⟨(R Z3237 u47 47),Z7190,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z833,Z4634,Z833,Z833⟩,⟨(R (R u32 Z1628 32) u64 64),Z5557,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2675,Z6410,Z2675,Z2675⟩,⟨Z3489,(R Z7395 u47 47),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3739,(R Z7617 u64 64),(R u4 Z158 4)⟩,⟨Z1113,(R Z5131 u112 112),Z1113,Z1113⟩,⟨Z1947,(R Z5749 u103 103),Z1947,Z1947⟩,⟨Z2859,(R Z6712 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),(R Z3914 u91 91),(R Z7768 u64 64),(R u68 Z378 68)⟩,⟨Z1296,Z5362,Z1296,Z1296⟩,⟨Z2198,(R Z5863 u124 124),Z2198,Z2198⟩,⟨(R u121 Z2981 121),Z7004,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4393 u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1498,(R (R Z5481 u91 91) u112 112),Z1498,Z1498⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6190,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7243,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z895,(R Z4666 u112 112),Z895,Z895⟩,⟨(R u42 Z1726 42),Z5575,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2715,Z6486,Z2715,Z2715⟩,⟨Z3564,Z7425,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,Z7453,(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4708,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1814 u103 103),(R Z5680 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2740 117),Z6534,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3797,(R Z7666 u64 64),(R u1 Z186 1)⟩,⟨(R u87 Z1165 87),Z5170,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2030,(R Z5815 u124 124),Z2030,Z2030⟩,⟨Z2906,Z6829,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z472 78),(R Z4179 u124 124),(R Z7826 u64 64),(R u78 Z472 78)⟩,⟨Z1335,(R Z5402 u112 112),Z1335,Z1335⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨(R Z3075 u64 64),Z7077,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4507,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1543 78),(R (R Z5503 u91 91) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2601,(R Z6284 u47 47),Z2601,Z2601⟩,⟨Z3359,(R Z7292 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,(R Z7482 u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R Z5077 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),(R Z5699 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),(R Z6598 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3837,(R Z7696 u64 64),(R Z253 u14 14)⟩,⟨(R u32 Z1197 32),Z5192,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2072,Z5834,Z2072,Z2072⟩,⟨(R u121 Z2930 121),(R Z6914 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4298,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1395 32),(R (R Z5424 u91 91) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2295,Z6066,Z2295,Z2295⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7157 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4552 u103 103),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u87 Z1594 87),(R (R Z5535 u103 103) u112 112),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2660,Z6350,Z2660,Z2660⟩,⟨Z3427,(R Z7350 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3716,(R Z7556 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1081,Z5103,Z1081,Z1081⟩,⟨(R u117 Z1905 117),(R Z5731 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2807 53),Z6666,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3875,Z7736,(R u4 Z347 4)⟩,⟨(R u57 Z1253 57),(R Z5333 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),(R (R Z5850 u112 112) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),(R Z6970 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4349 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1469,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1469,Z1469⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6134,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3245,Z7196,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z851 65),(R Z4639 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5562,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2681,Z6426,Z2681,Z2681⟩,⟨Z3498,Z7400,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3759,(R Z7632 u64 64),(R u68 Z163 68)⟩,⟨Z1119,Z5136,Z1119,Z1119⟩,⟨Z1951,(R Z5789 u112 112),Z1951,Z1951⟩,⟨(R Z2883 u64 64),(R Z6747 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4130 u91 91),(R Z7781 u64 64),(R u1 Z392 1)⟩,⟨Z1305,(R Z5369 u103 103),Z1305,Z1305⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨(R u57 Z3001 57),(R Z7019 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4419,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1502 32),(R (R Z5485 u91 91) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6214,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7254 u47 47),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z908,(R Z4671 u112 112),Z908,Z908⟩,⟨Z1750,(R Z5581 u124 124),Z1750,Z1750⟩,⟨(R u53 Z2721 53),(R Z6492 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3572,(R Z7433 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z7458 u47 47),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z4715,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,Z5685,Z1818,Z1818⟩,⟨(R u117 Z2745 117),Z6550,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3803,(R Z7677 u64 64),(R u65 Z208 65)⟩,⟨(R u87 Z1172 87),(R Z5174 u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2038,(R Z5819 u112 112),Z2038,Z2038⟩,⟨Z2910,(R Z6847 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u15 Z499 15),Z4185,(R Z7834 u47 47),(R u15 Z499 15)⟩,⟨Z1339,Z5407,Z1339,Z1339⟩,⟨(R u42 Z2253 42),(R Z6018 u47 47),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4520 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1548 u96 96),(R (R Z5507 u91 91) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2608,Z6306,Z2608,Z2608⟩,⟨Z3376,Z7299,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3683,(R Z7500 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z5083,Z1023,Z1023⟩,⟨(R u68 Z1859 68),Z5703,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),Z6610,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3854,Z7700,(R u78 Z274 78)⟩,⟨(R u87 Z1209 87),(R Z5318 u91 91),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5838 u112 112),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2934 121),Z6926,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4304 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1412 32),(R Z5429 u91 91),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2320 u46 46),Z6082,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u110 Z3198 110),(R (R Z7171 u47 47) u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u15 Z765 15),Z4604,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u32 Z1609 32),(R (R Z5539 u103 103) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2665,Z6370,Z2665,Z2665⟩,⟨Z3446,Z7364,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3722,Z7576,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R Z5108 u112 112),Z1088,Z1088⟩,⟨(R Z1919 u103 103),(R (R Z5737 u103 103) u112 112),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2818 53),Z6682,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3879,(R Z7747 u64 64),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),Z5339,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2145 42),(R Z5854 u124 124),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2951 57),(R Z6981 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4354 u91 91),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1473,(R (R (R Z5461 u91 91) u103 103) u124 124),Z1473,Z1473⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6150,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3257,(R Z7212 u47 47),Z3257,Z3257⟩⟩,⟨⟨Z871,(R Z4651 u112 112),Z871,Z871⟩,⟨(R u65 Z1692 65),(R Z5566 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2691,(R Z6448 u64 64),Z2691,Z2691⟩,⟨Z3527,(R Z7410 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3763,Z7638,(R u68 Z167 68)⟩,⟨Z1125,(R Z5144 u103 103),Z1125,Z1125⟩,⟨(R u110 Z1959 110),Z5795,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2892,(R Z6776 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z421 65),Z4142,(R Z7788 u47 47),(R u65 Z421 65)⟩,⟨Z1313,(R Z5387 u124 124),Z1313,Z1313⟩,⟨Z2228,(R Z5872 u124 124),Z2228,Z2228⟩,⟨(R u57 Z3011 57),(R Z7028 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4472 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1509,(R (R Z5490 u91 91) u112 112),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6230 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3325,(R Z7262 u47 47),Z3325,Z3325⟩⟩,⟨⟨Z915,Z4676,Z915,Z915⟩,⟨(R Z1763 u106 106),(R Z5585 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2726 53),Z6497,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3579,Z7438,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7468,(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z4723 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),(R Z5689 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R Z6566 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3826,(R Z7687 u64 64),(R u65 Z218 65)⟩,⟨(R u87 Z1177 87),Z5179,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2045,Z5824,Z2045,Z2045⟩,⟨(R u57 Z2918 57),(R Z6877 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4258,(R Z7842 u64 64),(R (R Z540 u79 79) u91 91)⟩,⟨Z1349,Z5413,Z1349,Z1349⟩,⟨(R u42 Z2258 42),Z6034,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7127 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4536 u103 103),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1557 32),(R Z5525 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2623,Z6318,Z2623,Z2623⟩,⟨Z3385,(R Z7306 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3692,Z7514,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5090 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),Z5707,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2783 117),Z6630,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3861,(R Z7717 u64 64),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1234 u96 96),(R Z5323 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5842 u112 112),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2939 121),Z6933,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4326 u91 91) u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5446 u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u110 Z2325 110),(R Z6100 u64 64),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7182,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4626,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1617 32),(R Z5552 u112 112),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2670,Z6394,Z2670,Z2670⟩,⟨Z3465,(R Z7376 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3733,(R Z7596 u64 64),(R u4 Z153 4)⟩,⟨Z1099,Z5114,Z1099,Z1099⟩,⟨Z1937,(R (R Z5744 u103 103) u124 124),Z1937,Z1937⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6702 u47 47),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3883,(R Z7758 u64 64),(R u68 Z371 68)⟩,⟨Z1288,Z5357,Z1288,Z1288⟩,⟨(R (R u42 Z2161 42) u46 46),Z5858,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 Z2955 57),(R Z6991 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4364 u91 91),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1487,(R Z5475 u91 91),Z1487,Z1487⟩,⟨Z2472,Z6170,Z2472,Z2472⟩,⟨Z3261,(R Z7235 u47 47),Z3261,Z3261⟩⟩,⟨⟨Z887,(R Z4658 u112 112),Z887,Z887⟩,⟨(R u65 Z1703 65),(R Z5570 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2698,Z6458,Z2698,Z2698⟩,⟨Z3546,Z7421,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3778,Z7643,(R u68 Z171 68)⟩,⟨(R u87 Z1156 87),(R Z5158 u112 112),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u110 Z1965 110),(R (R Z5799 u112 112) u124 124),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2897,Z6784,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z428 65),Z4158,(R Z7802 u64 64),(R u65 Z428 65)⟩,⟨Z1319,(R Z5394 u124 124),Z1319,Z1319⟩,⟨Z2234,Z5966,Z2234,Z2234⟩,⟨(R u57 Z3015 57),(R Z7036 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4490,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1518,(R Z5494 u91 91),Z1518,Z1518⟩,⟨Z2560,Z6246,Z2560,Z2560⟩,⟨Z3337,(R Z7277 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z940 u23 23),(R Z4684 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1777,(R (R Z5656 u103 103) u112 112),Z1777,Z1777⟩,⟨(R u53 Z2731 53),Z6510,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3591,Z7444,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37033 ok37033)
