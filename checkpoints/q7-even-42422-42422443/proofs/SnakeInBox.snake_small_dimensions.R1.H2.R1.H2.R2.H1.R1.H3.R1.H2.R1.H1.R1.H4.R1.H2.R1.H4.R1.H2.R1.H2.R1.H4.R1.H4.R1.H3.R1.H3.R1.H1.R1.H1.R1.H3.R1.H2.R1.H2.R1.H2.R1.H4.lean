import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s23694 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 927828393717252126) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 1135002771931463726) (lf 15637749927) (lf 15637749927)) (node (lf 1062962225558880396) (lf 1035944470581657684) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 855762000834707470) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403029131) (lf 963883578881130574) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 1026919678603984948) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 126451891175526) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 8560181045397803286550) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283283) (lf 783713204097630238) (lf 117110136283283) (lf 117110136283283)) (node (lf 499771) (lf 138546787582006) (lf 499771) (lf 499771)) (node (lf 53332690034775) (lf 1044959918455324698) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 1153040264479834172) (lf 3195157) (lf 3195157))) (node (node (lf 52228882882575) (lf 837765192095285294) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412634141899923931268) (lf 1135019264605634636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 7969669056758351577100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227993))) (node (node (node (lf 1597579) (lf 963865983540641799) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 7896044232040197341236) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656582) (lf 9371954913417183887446) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 958547) (lf 693635712783958036) (lf 958547) (lf 958547))) (node (node (lf 81604190059559036492267526) (lf 1144030862645379156) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 1144016568389681206) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068102) (lf 124803965763596) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072701) (lf 846761398649716762) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 1008893184392478750) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341791) (lf 954865381624414266) (lf 4228341791) (lf 4228341791)) (node (lf 69825364418591) (lf 1022424880303865918) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211559) (lf 140750642462788) (lf 3211559) (lf 3211559))) (node (node (lf 10604445840) (lf 8264979110216524578862) (lf 10604445840) (lf 10604445840)) (node (lf 8486466154191170060422) (lf 954876378753957966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 7010555458514021908492) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391845))) (node (node (node (lf 319495) (lf 98964972896308) (lf 319495) (lf 319495)) (node (lf 1062952877965000868) (lf 8265069185507607035956) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 114912858316945) (lf 1035953265466703962) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023603) (lf 7969849205141493235732) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 8053800967) (lf 3288473613) (lf 3288473613)) (node (lf 4228309015) (lf 116554273030198) (lf 4228309015) (lf 4228309015)) (node (lf 119311441764553) (lf 1022435872199081998) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304358887615) (lf 1153024869706203172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1777817) (lf 9298077834343338311710) (lf 1777817) (lf 1777817)) (node (lf 69823216672799) (lf 1144016568389943354) (lf 69823216672799) (lf 69823216672799)) (node (lf 827491) (lf 124808529166416) (lf 827491) (lf 827491)) (node (lf 3473723) (lf 140751984640088) (lf 3473723) (lf 3473723))) (node (node (lf 125905424130211) (lf 8265069182209072152622) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564270279) (lf 1135020364117262414) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 1153029266142167052) (lf 2056429) (lf 2056429)) (lf 3457393))) (node (node (node (lf 1646727) (lf 139646903238710) (lf 1646727) (lf 1646727)) (node (lf 131403519221927) (lf 963869284357554228) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 1026943868396666976) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 7010456384819777716246) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812127763) (lf 138547391594608) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665754) (lf 126450683035702) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389353557) (lf 1022425977131155478) (lf 8389353557) (lf 8389353557)) (node (lf 3547567) (lf 1153025970023153712) (lf 3547567) (lf 3547567))) (node (node (lf 1812111373) (lf 86868935524382) (lf 1812111373) (lf 1812111373)) (node (lf 5033730115) (lf 8265069198701746569292) (lf 5033730115) (lf 5033730115)) (node (lf 8707908163813707907236) (lf 1152999579327774732) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260743)) (node (node (lf 1035920284480454790) (lf 9371909855430677545006) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 963886876006727764) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 6124994650483552600078) (lf 8389501005) (lf 8389501005)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 86870479028254) (lf 155659) (lf 155659)) (node (lf 1044931881915957412) (lf 927840484519755828) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 52232238784583) (lf 1144030862041284692) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911023) (lf 8560181040999756775438) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 1008919575154917454) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1144013269855240244) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1144040757646000230) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 8560262110191096102934) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087049461892) (lf 810734797969588254) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107771) (lf 918836584605384762) (lf 8389107771) (lf 8389107771)) (node (lf 53332690001999) (lf 1022435873675477028) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 7674728344649111994430) (lf 3277079) (lf 3277079))) (node (node (lf 10551960982613777399822) (lf 95663551856686) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 56630151028807) (lf 8486529206778466173004) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642343) (lf 6493947545257412608012) (lf 66528037642343) (lf 66528037642343)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 95665028186119) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684976293) (lf 837768494790950964) (lf 12684976293) (lf 12684976293)) (node (lf 1071971074416623758) (lf 1035945569556414550) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974899) (lf 1153012774004375572) (lf 974899) (lf 974899))) (node (node (lf 113810124972175) (lf 117655261069319) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557072917) (lf 1008918473160097846) (lf 3557072917) (lf 3557072917)) (node (lf 1108003719927611542) (lf 1022398488803180558) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606975724) (lf 1153029267081691162) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1253401) (lf 86869472100382) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 954865383637680186) (lf 8523341879) (lf 8523341879)) (node (lf 105785658228184424664121374) (lf 1044959920871243838) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457327) (lf 1153035867104346182) (lf 3457327) (lf 3457327))) (node (node (lf 123155906756752) (lf 9297996778346138517550) (lf 123155906756752) (lf 123155906756752)) (node (lf 4899528773) (lf 8265105228598277226574) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 8560081960708442816524) (lf 893027) (lf 893027)) (lf 3408231))) (node (node (node (lf 1368199) (lf 102263507337270) (lf 1368199) (lf 1368199)) (node (lf 1062952877964951692) (lf 7896161325630509187124) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 941365585509941392) (lf 1144039658134208602) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859795) (lf 7674728321559367811092) (lf 1859795) (lf 1859795))) (node (node (lf 1187983) (lf 1026943869269082208) (lf 1187983) (lf 1187983)) (node (lf 93696104730988573316399126) (lf 116556286296118) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622493337) (lf 1022401787740766228) (lf 123709622493337) (lf 123709622493337)) (node (lf 1153061709118554302) (lf 8560081975002093977638) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3959644179) (lf 927828390697353246) (lf 3959644179) (lf 3959644179)) (node (lf 140200551768223) (lf 9371954898024021098554) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892579) (lf 1044959922616074328) (lf 1892579) (lf 1892579)) (lf 3375425)) (node (node (lf 15369314469) (lf 9298086850338686091310) (lf 15369314469) (lf 15369314469)) (node (lf 15638012101) (lf 9298185947122674466894) (lf 15638012101) (lf 15638012101)) (node (lf 2056431) (lf 972854491634925580) (lf 2056431) (lf 2056431)) (lf 3424627))) (node (node (node (lf 1646725) (lf 102262634921989) (lf 1646725) (lf 1646725)) (node (lf 131403384938639) (lf 1035926877187555380) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704818709) (lf 123153356292192) (lf 5704818709) (lf 5704818709)) (node (lf 16980549845) (lf 7305658333195195957270) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161191059) (lf 138547391594616) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559963) (lf 139646433181750) (lf 105016045559963) (lf 105016045559963)) (node (lf 1024091) (lf 137998776385558) (lf 1024091) (lf 1024091)) (node (lf 3227913) (lf 1153030368069730352) (lf 3227913) (lf 3227913))) (node (node (lf 499739) (lf 8486529181489698734110) (lf 499739) (lf 499739)) (node (lf 14161600707) (lf 954875277229064268) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 6936642381429482881036) (lf 57731273252903) (lf 57731273252903)) (lf 3490127)) (node (node (lf 2751782949) (lf 95665028546606) (lf 2751782949) (lf 2751782949)) (node (lf 5436448781) (lf 1035944469373599828) (lf 5436448781) (lf 5436448781)) (node (lf 16980484301) (lf 675618015739559950) (lf 16980484301) (lf 16980484301)) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 86870345056286) (lf 548883) (lf 548883)) (node (lf 3959775243) (lf 1008905279020384308) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465414) (lf 1026938369496268886) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712428351662) (lf 140747018584078) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7453250302387237781643) (lf 113258624122958) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840803) (lf 918836583665713206) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038389123694614) (lf 1144052852273938552) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543863466164312) (lf 1153049058022850582) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 84022336846697872777953286) (lf 810734800385507358) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107381) (lf 9371864826031473524794) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938767) (lf 1022424879364341808) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408159) (lf 1153040264614051902) (lf 3408159) (lf 3408159))) (node (node (lf 10671546511) (lf 95665028251694) (lf 10671546511) (lf 10671546511)) (node (lf 98531217821732469624815622) (lf 1035940072535146572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 7674539165976971395084) (lf 66528037642341) (lf 66528037642341)) (lf 3539291))) (node (node (node (lf 565253) (lf 98964972421172) (lf 565253) (lf 565253)) (node (lf 11879620749) (lf 918833286070501428) (lf 11879620749) (lf 11879620749)) (node (lf 62127843434573) (lf 1144031961552912470) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 792714904586289172) (lf 2023669) (lf 2023669))) (node (node (lf 6420178585566483398790) (lf 123154228576346) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 1144026463994478646) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 1022407284896333838) (lf 66526963769431) (lf 66526963769431)) (node (lf 1139548161054703804) (lf 1153035864151556122) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 204821) (lf 7822257243650597011486) (lf 204821) (lf 204821)) (node (lf 34638576148527) (lf 963872582355566650) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018385) (lf 124807723860036) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 1044943972181196870) (lf 3424567) (lf 3424567))) (node (node (lf 11208532131) (lf 918829987535618094) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 963883578008715342) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 7969840193544191967244) (lf 909387) (lf 909387)) (lf 3539303))) (node (node (node (lf 204817) (lf 117653515976709) (lf 204817) (lf 204817)) (node (lf 34637904994319) (lf 8486457135990288580660) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107603027) (lf 8053981274) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 936830092662407188) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 125351842578439) (lf 11879456909) (lf 11879456909)) (node (lf 991287) (lf 1008923970718318646) (lf 991287) (lf 991287)) (node (lf 1008925627905540248) (lf 1022435872601735188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249059068) (lf 891803991993270310) (lf 17249059068) (lf 17249059068))) (node (node (lf 50031738707987) (lf 954849988461625374) (lf 50031738707987) (lf 50031738707987)) (node (lf 139650795946142) (lf 102262635364410) (lf 139650795946142) (lf 139650795946142)) (node (lf 57731139018789) (lf 140753059471464) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 1368103) (lf 954858786031042606) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1144027563506401358) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 5682263785514463297550) (lf 1859755) (lf 1859755)) (lf 3375481))) (node (node (node (lf 1384601) (lf 1135009369605242938) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651726) (lf 1144013269855060020) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307415701) (lf 1035953266674679908) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443416757) (lf 1153018271696814102) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013756563) (lf 139646903238776) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1144037459110920246) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389402701) (lf 1130506870898262042) (lf 8389402701) (lf 8389402701)) (node (lf 3195149) (lf 140749300285488) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 1134993975838441502) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 9298113888429124780108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 7969660049559096819724) (lf 131407277777095) (lf 131407277777095)) (lf 3260753)) (node (node (lf 3288670245) (lf 1008901981559586862) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 1144030862041104468) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 7674539167076483022862) (lf 7584211047) (lf 7584211047)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 95666571755566) (lf 1138823) (lf 1138823)) (node (lf 1400971) (lf 1144013269854765108) (lf 1400971) (lf 1400971)) (node (lf 131405666967751) (lf 1135024762163773526) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992432) (lf 6493947549655459119124) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758505101) (lf 963886877416013908) (lf 13758505101) (lf 13758505101)) (node (lf 12148170899) (lf 1035930175722176566) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1022408384273760268) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 7010555466210603302938) (lf 1007675) (lf 1007675))) (node (node (lf 118207768879251) (lf 927828389891850270) (lf 118207768879251) (lf 118207768879251)) (node (lf 138551150198964) (lf 927843785336537146) (lf 138551150198964) (lf 138551150198964)) (node (lf 52232909873183) (lf 140754334122032) (lf 52232909873183) (lf 52232909873183)) (node (lf 3195173) (lf 7969930296323065118788) (lf 3195173) (lf 3195173))) (node (node (lf 105014032031895) (lf 7600896323561772761134) (lf 105014032031895) (lf 105014032031895)) (node (lf 127008023044291) (lf 1144026463994839116) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608659625) (lf 1153006176397639692) (lf 128108608659625) (lf 128108608659625)) (lf 3318163))) (node (node (node (lf 1613957) (lf 954862082686615559) (lf 1613957) (lf 1613957)) (node (lf 12684927117) (lf 9371864822732938641460) (lf 12684927117) (lf 12684927117)) (node (lf 62128917192781) (lf 1035951066443415642) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 7969840197942238478356) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 7516930055) (lf 1187857) (lf 1187857)) (node (lf 1098981675319574676) (lf 113257214492726) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103972048106303450790821912) (lf 1130507969604599822) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093884496544902398014) (lf 140747823890458) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1253527) (lf 9371783745845017919518) (lf 1253527) (lf 1253527)) (node (lf 69823216705583) (lf 1026922976333479994) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248821465) (lf 1022435875957178438) (lf 17248821465) (lf 17248821465)) (node (lf 3309881) (lf 8560262142076933308496) (lf 3309881) (lf 3309881))) (node (node (lf 1351717) (lf 9371864819434403758126) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 1026933971449757774) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 7674701295563557027852) (lf 614443) (lf 614443)) (lf 3285391))) (node (node (node (lf 79791760605869320014184452) (lf 8926396470) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943849737030778894) (lf 9371900851529957670964) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14295916739) (lf 139646433427546) (lf 14295916739) (lf 14295916739)) (node (lf 8121131061) (lf 1153040261795479572) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027202705) (lf 1144039658738401380) (lf 14027202705) (lf 14027202705)) (node (lf 991257) (lf 1135024762163740726) (lf 991257) (lf 991257)) (node (lf 6510305357) (lf 1130488178931875862) (lf 6510305357) (lf 6510305357)) (node (lf 3162371) (lf 140748629196838) (lf 3162371) (lf 3162371))) (node (node (lf 86871821664394) (lf 8265105202209998159902) (lf 86871821664394) (lf 86871821664394)) (node (lf 499761) (lf 1144016568390189114) (lf 499761) (lf 499761)) (node (lf 134705812644005) (lf 6936615359831718608908) (lf 134705812644005) (lf 134705812644005)) (lf 3342661)) (node (node (lf 127005338443943) (lf 963865983809404974) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893214411) (lf 963886874530332756) (lf 13893214411) (lf 13893214411)) (node (lf 7584194661) (lf 7674512145478718750734) (lf 7584194661) (lf 7584194661)) (lf 3473785))) (node (node (node (lf 1006739467) (lf 112159112429644) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 1008905280631341108) (lf 7583703087) (lf 7583703087)) (node (lf 1098997070630109332) (lf 1144039658134306916) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147479) (lf 1153025968278323222) (lf 8121147479) (lf 8121147479))) (node (node (lf 3556974613) (lf 7600842271570151194654) (lf 3556974613) (lf 3556974613)) (node (lf 9224218816401005428890) (lf 1135033558256894006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 696397) (lf 1022431474957811738) (lf 696397) (lf 696397)) (node (lf 3244303) (lf 1153030368875036732) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870927) (lf 7896017207143898185774) (lf 34636696870927) (lf 34636696870927)) (node (lf 125908377182403) (lf 1008918473160212556) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 5682272791614206427148) (lf 131407143297191) (lf 131407143297191)) (lf 3473751)) (node (node (lf 7046832169) (lf 1035923579323858990) (lf 7046832169) (lf 7046832169)) (node (lf 130305886822541) (lf 1026937270790029396) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 1153012773601722382) (lf 8523735143) (lf 8523735143)) (lf 8926396423))))) (node (node (node (node (node (lf 548869) (lf 954849991347306526) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 1144009971320422446) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027648652) (lf 9298194957620464107604) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449731119) (lf 1153025967741452302) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 963883579015348302) (lf 11476770955) (lf 11476770955)) (node (lf 11879702697) (lf 1026919679140855860) (lf 11879702697) (lf 11879702697)) (node (lf 48934106587207) (lf 1135033558256975974) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 936831192174034966) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136316053) (lf 783713204634501150) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107771) (lf 139646433427510) (lf 8389107771) (lf 8389107771)) (node (lf 53332690034767) (lf 140752723329050) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 1044938474623057980) (lf 3162391) (lf 3162391))) (node (node (lf 52231030431767) (lf 927837185984872494) (lf 52231030431767) (lf 52231030431767)) (node (lf 8412670170696942895236) (lf 1144026463994593356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 675616916227932172) (lf 1908841) (lf 1908841)) (lf 3277145))) (node (node (node (lf 1335443) (lf 963865986829303854) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 837768492777685044) (lf 12550758539) (lf 12550758539)) (node (lf 936862535504150670) (lf 8486529212276024311894) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 958515) (lf 8559982885914686996500) (lf 958515) (lf 958515))) (node (node (lf 81605370651179753903570950) (lf 117656670388310) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4094074917) (lf 927853678659469366) (lf 4094074917) (lf 4094074917)) (node (lf 972895731106496662) (lf 1044959917515800588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020088513050675347516) (lf 1153024869035114522) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 963853893275631750) (lf 1026907583170396190) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341883) (lf 8265096210403906191418) (lf 8523341883) (lf 8523341883)) (node (lf 69825364353055) (lf 1022435875420307518) (lf 69825364353055) (lf 69825364353055)) (node (lf 3227943) (lf 1153049061109858372) (lf 3227943) (lf 3227943))) (node (node (lf 123155906756752) (lf 8412553062806469427246) (lf 123155906756752) (lf 123155906756752)) (node (lf 8486466157489772093574) (lf 9298113889528636407886) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108541313192) (lf 7674638245168773726220) (lf 128108541313192) (lf 128108541313192)) (lf 3424613))) (node (node (node (lf 581639) (lf 98964099989509) (lf 581639) (lf 581639)) (node (lf 1062946280492531852) (lf 927840486801653812) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 123709085573321) (lf 125351842578522) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056419) (lf 855765299369590804) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 9060679770) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 1008922871206674486) (lf 3691307031) (lf 3691307031)) (node (lf 119311441764505) (lf 124804099981326) (lf 119311441764505) (lf 119311441764505)) (node (lf 1153061709118619886) (lf 8560181053094384680996) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1269787) (lf 9371864810638310735902) (lf 1269787) (lf 1269787)) (node (lf 105015911243935) (lf 1008908578629353530) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 1044959922079203408) (lf 843875) (lf 843875)) (node (lf 3506491) (lf 1153049062452035672) (lf 3506491) (lf 3506491))) (node (node (lf 12148056227) (lf 8486430111093989425198) (lf 12148056227) (lf 12148056227)) (node (lf 15638012103) (lf 1144027563506221134) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 8560181039900245147660) (lf 1941707) (lf 1941707)) (lf 3482023))) (node (node (node (lf 1187973) (lf 954865384510095418) (lf 1187973) (lf 1187973)) (node (lf 96218744414351) (lf 9371909858729212428340) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973385285) (lf 1035951067114553440) (lf 5973385285) (lf 5973385285)) (node (lf 7852564533) (lf 693636812295585814) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 139646433361927) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 7516930102) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 745557) (lf 1022431474689376278) (lf 745557) (lf 745557)) (node (lf 3383707) (lf 882802290296651824) (lf 3383707) (lf 3383707))) (node (node (lf 4093861909) (lf 86869472395294) (lf 4093861909) (lf 4093861909)) (node (lf 13356277955) (lf 8412643151291691417676) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 5534689831825006821388) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342663)) (node (node (lf 1035923583082487942) (lf 1008901980485795886) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 963886876543598676) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 6936651389728249266190) (lf 16980484325) (lf 16980484325)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 1008893186875850782) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 954862082686631988) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 1135023662652391508) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 1153030365788028942) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624270987) (lf 1026933973664432206) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 1135006070466347060) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 138546787582064) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 1153040261929697302) (lf 17114783959) (lf 17114783959))) (node (node (lf 954862087250813060) (lf 6862999530218191224862) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 499765) (lf 8265060181606887161914) (lf 499765) (lf 499765)) (node (lf 69825498701911) (lf 124805576376356) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 8560181067388035842110) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 1008901980485500974) (lf 10671579287) (lf 10671579287)) (node (lf 47834057990211) (lf 1026932872743518284) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454243913) (lf 6936669403027247153164) (lf 62129454243913) (lf 62129454243913)) (lf 3440987))) (node (node (node (lf 106501) (lf 95666438078510) (lf 106501) (lf 106501)) (node (lf 11476967565) (lf 9297996781644673400884) (lf 11476967565) (lf 11476967565)) (node (lf 1071970524325265550) (lf 1035945570093285462) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811059) (lf 6936768486617095995412) (lf 811059) (lf 811059))) (node (node (lf 113811198713999) (lf 117656670634070) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025196665124454420) (lf 112157702848566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 1022399588314824718) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 891797394923503642) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1677910037) (lf 1134993975837900830) (lf 1677910037) (lf 1677910037)) (node (lf 4228243487) (lf 9298113878533520130106) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1022425980218163268) (lf 1843297) (lf 1843297)) (node (lf 3522863) (lf 972886377472131142) (lf 3522863) (lf 3522863))) (node (node (lf 15033630864) (lf 9371783754641110941742) (lf 15033630864) (lf 15033630864)) (node (lf 5436416071) (lf 8412679181188222074958) (lf 5436416071) (lf 5436416071)) (node (lf 1007725) (lf 1153018271025725452) (lf 1007725) (lf 1007725)) (lf 3424615))) (node (node (node (lf 1630343) (lf 112159112134710) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 954862083089530932) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 126451354222682) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859763) (lf 7969876226739257507860) (lf 1859763) (lf 1859763))) (node (node (lf 11879456911) (lf 1035951068523839584) (lf 11879456911) (lf 11879456911)) (node (lf 450613) (lf 1135023662652096566) (lf 450613) (lf 450613)) (node (lf 1008925627905638600) (lf 1022424877485293588) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1148555360443678910) (lf 1153018272770555942) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3959644171) (lf 927828392710619166) (lf 3959644171) (lf 3959644171)) (node (lf 105015844126878) (lf 1026922977675739194) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859779) (lf 140752723837016) (lf 1859779) (lf 1859779)) (lf 3408193)) (node (node (lf 125906229469349) (lf 9371873826633658515502) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564335817) (lf 1035941172046774350) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 1153040261258608652) (lf 1958091) (lf 1958091)) (lf 3473779))) (node (node (node (lf 1253521) (lf 102263507845178) (lf 1253521) (lf 1253521)) (node (lf 7010555477762724118670) (lf 98963563429940) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307530437) (lf 1135030259722092640) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549813) (lf 747680007824130070) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 138546787581959) (lf 10403111059) (lf 10403111059)) (node (lf 103916399648939) (lf 123152819290166) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510256205) (lf 1022407285701640218) (lf 6510256205) (lf 6510256205)) (node (lf 3260681) (lf 1153035865627951152) (lf 3260681) (lf 3260681))) (node (node (lf 172045) (lf 1026907584512950302) (lf 172045) (lf 172045)) (node (lf 14161633475) (lf 8265096220299510841420) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 7010429357724455305228) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178833)) (node (node (lf 3288670247) (lf 95665565417518) (lf 3288670247) (lf 3288670247)) (node (lf 5167947789) (lf 116555749474388) (lf 5167947789) (lf 5167947789)) (node (lf 2072813) (lf 1153003977508569102) (lf 2072813) (lf 2072813)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 86870479274014) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433771) (lf 1026919677798301748) (lf 1433771) (lf 1433771)) (node (lf 100949364644900102929465358) (lf 1035945568885227606) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 1153049057485979662) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 113258758340686) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 954865381221548086) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748167) (lf 1022395190134030348) (lf 119311441748167) (lf 119311441748167)) (node (lf 1024123) (lf 7674593216869081333786) (lf 1024123) (lf 1024123))) (node (node (lf 84023517438318590189256710) (lf 810734802398773278) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 139100906021045) (lf 7822347331036307374138) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451415) (lf 1022435874480783408) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490079) (lf 140750239809598) (lf 3490079) (lf 3490079))) (node (node (lf 12819095703) (lf 95665565122606) (lf 12819095703) (lf 12819095703)) (node (lf 127007486189767) (lf 112158240014412) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227529) (lf 7969687071156861091852) (lf 62129454227529) (lf 62129454227529)) (lf 3178845))) (node (node (node (lf 1155205) (lf 837768495663366196) (lf 1155205) (lf 1155205)) (node (lf 15906250917) (lf 8265060178308352278580) (lf 15906250917) (lf 15906250917)) (node (lf 62127843434569) (lf 1135024762164019286) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056437) (lf 1153018271562596372) (lf 2056437) (lf 2056437))) (node (node (lf 7600770206283894702214) (lf 125353251864666) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915996881045) (lf 954876376337989686) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769429) (lf 1022408384407977998) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 972862188216320026) (lf 2089087) (lf 2089087))) (node (node (lf 5972893717) (lf 837756398149779486) (lf 5972893717) (lf 5972893717)) (node (lf 34638576148511) (lf 963872582892437562) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288977) (lf 1044959921273897028) (lf 6510288977) (lf 6510288977)) (node (lf 3473719) (lf 140750776680518) (lf 3473719) (lf 3473719))) (node (node (lf 12013838499) (lf 8265060175009817395246) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 9298122896727891165262) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 846753702068322316) (lf 909355) (lf 909355)) (lf 3359083))) (node (node (node (lf 598033) (lf 117656670355510) (lf 598033) (lf 598033)) (node (lf 34637770711055) (lf 954862084565925940) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 138546787516506) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 1153035863748902932) (lf 8389599349) (lf 8389599349))) (node (node (lf 14026940557) (lf 125353252028516) (lf 14026940557) (lf 14026940557)) (node (lf 434201) (lf 1035945568885194806) (lf 434201) (lf 434201)) (node (lf 1008925627771322520) (lf 124804502634516) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304291885280) (lf 936839988267057190) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 85232590957989897410068490) (lf 954849990474891294) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516157) (lf 1135009369001164858) (lf 516157) (lf 516157)) (node (lf 107598678076773038304280644) (lf 5460875833932270125068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205)) (node (node (lf 56628540203047) (lf 954858786567913518) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 1135020364117508174) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 6493920524759159963662) (lf 2056395) (lf 2056395)) (lf 3408249))) (node (node (node (lf 1646745) (lf 963882479369502796) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715618958) (lf 8412724202890844700724) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704738771093) (lf 9298194966416557129828) (lf 134704738771093) (lf 134704738771093)) (node (lf 2023543) (lf 8560136009401529499670) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 6641611579735509680158) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 125352379449398) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794701) (lf 1130507970409906202) (lf 794701) (lf 794701)) (node (lf 3244301) (lf 1153049059767681072) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 1144001175227400222) (lf 17044242358287) (lf 17044242358287)) (node (lf 97926681115941660810297348) (lf 963882476483821644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 666609716973174796) (lf 131407277777063) (lf 131407277777063)) (lf 3342673)) (node (node (lf 335909) (lf 9298167915131978907694) (lf 335909) (lf 335909)) (node (lf 130306155323589) (lf 9298167936022699835476) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 693632414249074702) (lf 8523751535) (lf 8523751535)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 837765197128482862) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 7527109350565335220276) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 1144031961552732246) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 6936669407425293664276) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 918813498284261508) (lf 116557158760532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 102262098051126) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 1022424876948422668) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 792718203121172506) (lf 2072827) (lf 2072827))) (node (node (lf 118208171548823) (lf 954849988058726430) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 927843785873408058) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 1022424880169648188) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227941) (lf 8560226106682844512324) (lf 3227941) (lf 3227941))) (node (node (lf 855771350710796430) (lf 7822257252446690033710) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023109831) (lf 7896161339924160348238) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108541542600) (lf 6493992581253686394892) (lf 128108541542600) (lf 128108541542600)) (lf 3342687))) (node (node (node (lf 1105927) (lf 98965106933812) (lf 1105927) (lf 1105927)) (node (lf 15906349221) (lf 7822347327737772490804) (lf 15906349221) (lf 15906349221)) (node (lf 101553310987325458780586000) (lf 123152819290202) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 846758100114833428) (lf 2056439) (lf 2056439))) (node (node (lf 1140973581) (lf 9060614234) (lf 1140973581) (lf 1140973581)) (node (lf 1098977826827436180) (lf 113257751363638) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103972048137830297584074776) (lf 1022424877082640398) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14093884496544365527102) (lf 1153049058291286042) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563877015) (lf 918821191442595870) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705567) (lf 102262098313274) (lf 69823216705567) (lf 69823216705567)) (node (lf 17248821457) (lf 124807858077766) (lf 17248821457) (lf 17248821457)) (node (lf 3359035) (lf 1153040265822011472) (lf 3359035) (lf 3359035))) (node (node (lf 10773132748219717271556) (lf 7822347324439237607470) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047159881) (lf 1035941170838716494) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 7969849200743446724620) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375473))) (node (node (node (lf 1187975) (lf 7516635143) (lf 1187975) (lf 1187975)) (node (lf 97318524510375) (lf 963869282344288308) (lf 97318524510375) (lf 97318524510375)) (node (lf 14295916691) (lf 1144052852273938522) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 140747421237268) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 126451354222599) (lf 1204243) (lf 1204243)) (node (lf 11511308763640348606488) (lf 1144031961552699446) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 8389402715) (lf 1130506870629826582) (lf 8389402715) (lf 8389402715)) (node (lf 3195139) (lf 1153049059096592422) (lf 3195139) (lf 3195139))) (node (node (lf 102265185853586) (lf 9298122870339612098590) (lf 102265185853586) (lf 102265185853586)) (node (lf 175926021685296) (lf 9372080998813587701818) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108474179749) (lf 7010402336126691033100) (lf 128108474179749) (lf 128108474179749)) (lf 3162439)) (node (node (lf 127005338427555) (lf 8486466139891008454702) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 8265105231896812109908) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 666610816484802574) (lf 8389533805) (lf 8389533805)) (lf 3187075))) (node (node (node (lf 1812062219) (lf 112157702848519) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688721) (lf 9298167918430513791028) (lf 62125695688721) (lf 62125695688721)) (node (lf 9002984002601856041108) (lf 1135032458745413732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 7674728322658879438870) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704687637) (lf 7895990176750040891422) (lf 5704687637) (lf 5704687637)) (node (lf 9224227823600260169882) (lf 8053981238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1024085) (lf 1022435873004388378) (lf 1024085) (lf 1024085)) (node (lf 3260687) (lf 936852082894962748) (lf 3260687) (lf 3260687))) (node (node (lf 52228882915343) (lf 810743596478529582) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747322053) (lf 1035940071327088716) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805189808295) (lf 6936651388628737638412) (lf 135805189808295) (lf 135805189808295)) (lf 3490135)) (node (node (lf 860201) (lf 9298194936729743179822) (lf 860201) (lf 860201)) (node (lf 1062963875027697860) (lf 1026937271326900308) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927759) (lf 1153018271159943182) (lf 7449927759) (lf 7449927759)) (lf 783713199668314117))))) (node (node (node (node (node (lf 155655) (lf 963857187447488517) (lf 155655) (lf 155655)) (node (lf 15637749925) (lf 9372080992216517935150) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 116556286525524) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 882783598598979598) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 113258623877198) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 9371972909123995729972) (lf 11879702673) (lf 11879702673)) (node (lf 52232775721031) (lf 1144040757645934694) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 1153035863883120662) (lf 7986798647) (lf 7986798647))) (node (node (lf 810731505810817156) (lf 9297942726354516951070) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124085) (lf 1144052852273938486) (lf 4094124085) (lf 4094124085)) (node (lf 69825498701915) (lf 140754333941786) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 140750105591868) (lf 3211543) (lf 3211543))) (node (node (lf 52231030431759) (lf 954858784151748654) (lf 52231030431759) (lf 52231030431759)) (node (lf 8412670172895966150788) (lf 1008918474234003532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 8559964867118130970636) (lf 62129454243941) (lf 62129454243941)) (lf 3342681))) (node (node (node (lf 1597587) (lf 95666437832750) (lf 1597587) (lf 1597587)) (node (lf 11879669925) (lf 8412553066105004310580) (lf 11879669925) (lf 11879669925)) (node (lf 8781587041621250719886) (lf 1026938370838528086) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 1153006176934510612) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590043142) (lf 117656804606038) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 4094074901) (lf 954875276826345526) (lf 4094074901) (lf 4094074901)) (node (lf 1108004270019068054) (lf 140752723214348) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224719037) (lf 855768597904474138) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 963857191877664902) (lf 1035914782559354910) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228309039) (lf 8412670162993851039802) (lf 4228309039) (lf 4228309039)) (node (lf 105784551419033653416149022) (lf 124807321206846) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 936857580453101638) (lf 3260711) (lf 3260711))) (node (node (lf 15033680024) (lf 837765195719196718) (lf 15033680024) (lf 15033680024)) (node (lf 8486466157489704943750) (lf 9371900865823608832078) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108407095464) (lf 7969786150348663422988) (lf 128108407095464) (lf 128108407095464)) (lf 3457381))) (node (node (node (lf 1171591) (lf 98964972961844) (lf 1171591) (lf 1171591)) (node (lf 1062952877965000844) (lf 927840487338524724) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 123709085556937) (lf 125352379449434) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056403) (lf 1153025968144105492) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 138547391594586) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680279) (lf 1035944469373550646) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622509769) (lf 1044959917650018318) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445881521099734106302) (lf 140748494979108) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3959676955) (lf 7822347315643144585246) (lf 3959676955) (lf 3959676955)) (node (lf 140200551866543) (lf 1008908579166224442) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 140752723771472) (lf 811075) (lf 811075)) (node (lf 3522875) (lf 140753058463838) (lf 3522875) (lf 3522875))) (node (node (lf 15369281699) (lf 927837188266770478) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 9298167932724164952142) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 936825694615896076) (lf 1941675) (lf 1941675)) (lf 3359091))) (node (node (node (lf 1253509) (lf 102263507599418) (lf 1253509) (lf 1253509)) (node (lf 105015105904783) (lf 1008905279020679220) (lf 105015105904783) (lf 105015105904783)) (node (lf 5973385237) (lf 1035951067651424352) (lf 5973385237) (lf 5973385237)) (node (lf 7852433461) (lf 1153006177068728342) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403094675) (lf 139647037456496) (lf 10403094675) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 8053801014) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389353549) (lf 1022435872735952918) (lf 8389353549) (lf 8389353549)) (node (lf 3178761) (lf 1153029268558086192) (lf 3178761) (lf 3178761))) (node (node (lf 221205) (lf 1134993975838195742) (lf 221205) (lf 221205)) (node (lf 13624713411) (lf 9298086866831360507980) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 5682263784414951669772) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440975)) (node (node (lf 1035923583015338118) (lf 1026916379263713326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436448837) (lf 9371909876321398472788) (lf 5436448837) (lf 5436448837)) (node (lf 15906676941) (lf 7010438366023221690382) (lf 15906676941) (lf 15906676941)) (lf 3441021)))) (node (node (node (node (lf 548875) (lf 86868935032839) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 963869282075590708) (lf 3959808043) (lf 3959808043)) (node (lf 52232238784527) (lf 1144030862041350228) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718383) (lf 1153035863346249742) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476885643) (lf 1026933973798649934) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 1144013269855305780) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 139646433427568) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 1044917583902130198) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 7527082316872943042590) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 918836586081779770) (lf 8389107765) (lf 8389107765)) (node (lf 53332690001951) (lf 1044959919126413348) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326231) (lf 7969930293024530235454) (lf 3326231) (lf 3326231))) (node (node (lf 10671579279) (lf 1026916379263418414) (lf 10671579279) (lf 10671579279)) (node (lf 56630687948871) (lf 1026932873280389196) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 7231817308207136849932) (lf 62129454243881) (lf 62129454243881)) (lf 3473755))) (node (node (node (lf 172037) (lf 95666572296238) (lf 172037) (lf 172037)) (node (lf 12684976269) (lf 9371783757939645825076) (lf 12684976269) (lf 12684976269)) (node (lf 1712209) (lf 117655798153302) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7674638249566820237332) (lf 679987) (lf 679987))) (node (node (lf 113810124955787) (lf 1144031962022789206) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915996995749) (lf 112158239719478) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287348821) (lf 1022401787338113038) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606975676) (lf 8560181047596826542106) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 204823) (lf 1144001175226859550) (lf 204823) (lf 204823)) (node (lf 8523341871) (lf 9371900854828492554298) (lf 8523341871) (lf 8523341871)) (node (lf 6510338137) (lf 1022431477776384068) (lf 6510338137) (lf 6510338137)) (node (lf 3309873) (lf 8560262136579375169606) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 7600977388355065577518) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 8486466157483194499150) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 7010609501709550452748) (lf 892971) (lf 892971)) (lf 3457383))) (node (node (node (lf 204807) (lf 113258757996598) (lf 204807) (lf 204807)) (node (lf 34637904994343) (lf 8265096207105371308084) (lf 34637904994343) (lf 34637904994343)) (node (lf 1008921229187940496) (lf 126451891093594) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1728691) (lf 882786897133862932) (lf 1728691) (lf 1728691))) (node (node (lf 14026940559) (lf 123154228707424) (lf 14026940559) (lf 14026940559)) (node (lf 3691421737) (lf 1144030862041055286) (lf 3691421737) (lf 3691421737)) (node (lf 1008925627905638552) (lf 1022425976996937748) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304359002337) (lf 1153024869840420902) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 6107389979) (lf 9371873817837565493278) (lf 6107389979) (lf 6107389979)) (node (lf 139650796044462) (lf 9371972912422530613306) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859747) (lf 127558583386206) (lf 1859747) (lf 1859747)) (lf 3473729)) (node (node (lf 15369412773) (lf 7896161322331974303790) (lf 15369412773) (lf 15369412773)) (node (lf 15638077641) (lf 113257751642190) (lf 15638077641) (lf 15638077641)) (node (lf 1958059) (lf 140746884366348) (lf 1958059) (lf 1958059)) (lf 3539315))) (node (node (node (lf 1384593) (lf 102262634921991) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651750) (lf 98964100300852) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 1135030259722158176) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547861) (lf 1153012774138593302) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013723795) (lf 138547525812344) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 123153356161078) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389402709) (lf 1022413882771505178) (lf 8389402709) (lf 8389402709)) (node (lf 3293449) (lf 972874282844225584) (lf 3293449) (lf 3293449))) (node (node (lf 499733) (lf 1035914783767707678) (lf 499733) (lf 499733)) (node (lf 8338874188302428700867) (lf 8412670172889455689804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 7231790286609372577804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211601)) (node (node (lf 335911) (lf 1135002771931217966) (lf 335911) (lf 335911)) (node (lf 114912724082885) (lf 116556286345300) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941709) (lf 6936669404126758780942) (lf 1941709) (lf 1941709)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 1134993976576671774) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 98963563135028) (lf 1400995) (lf 1400995)) (node (lf 100949364644899552838074382) (lf 117655261102166) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 6936651393026784149524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797105876965343236) (lf 1144027563976278094) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 102260621656118) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 1022399588180606988) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040507) (lf 1153012774407028762) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546404981246148614) (lf 9371756724247253647390) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091067) (lf 927843783860142138) (lf 16980091067) (lf 16980091067)) (node (lf 52232909938719) (lf 124806381682736) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522847) (lf 1153049060707205182) (lf 3522847) (lf 3522847))) (node (node (lf 12819095695) (lf 1135002771930923054) (lf 12819095695) (lf 12819095695)) (node (lf 127008023060679) (lf 1135019264605814860) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 693631314737446924) (lf 66527500738633) (lf 66527500738633)) (lf 3244383))) (node (node (node (lf 1220741) (lf 918833288956182580) (lf 1220741) (lf 1220741)) (node (lf 12685025421) (lf 918833287546896436) (lf 12685025421) (lf 12685025421)) (node (lf 62128917192783) (lf 1144031961552978006) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 7010609506107596963860) (lf 2007267) (lf 2007267))) (node (node (lf 7600842263877932630150) (lf 126450683035653) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 846776247694688404) (lf 963883575726948406) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 66526426865737) (lf 1022413881966198798) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529118) (lf 1153040262198132762) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 729113) (lf 837756400163045406) (lf 729113) (lf 729113)) (node (lf 69823216705591) (lf 9298122885732774887482) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441489) (lf 140752723673156) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178809) (lf 1153049061244076102) (lf 3178809) (lf 3178809))) (node (node (lf 11476983971) (lf 918829989548884014) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 9371909873022863589454) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 8560136003903971360780) (lf 811083) (lf 811083)) (lf 3391851))) (node (node (node (lf 598041) (lf 117656804573238) (lf 598041) (lf 598041)) (node (lf 91277957943850287122169894) (lf 954862085102796852) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839151171) (lf 139646433362010) (lf 5839151171) (lf 5839151171)) (node (lf 8121131109) (lf 972858889681436692) (lf 8121131109) (lf 8121131109))) (node (node (lf 1450129) (lf 1135032459349426276) (lf 1450129) (lf 1450129)) (node (lf 991285) (lf 117655261069366) (lf 991285) (lf 991285)) (node (lf 6376087579) (lf 1044959918052671508) (lf 6376087579) (lf 6376087579)) (node (lf 17249059040) (lf 1153035864956862502) (lf 17249059040) (lf 17249059040))) (node (node (lf 102815008776339) (lf 9298113863140357341214) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228358193) (lf 1144016568390123578) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280612) (lf 5682236762817187397644) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227973)) (node (node (lf 88858040197222780681601030) (lf 9298113871936450363438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 1144027563506466894) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 6936642382528994508814) (lf 1663147) (lf 1663147)) (lf 3424633))) (node (node (node (lf 1646761) (lf 112159112249420) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 8486511179185817124916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070630109380) (lf 9371981942711529554020) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523817079) (lf 1153024868766679062) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 783713200205316126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 1135032458745249846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1024097) (lf 1022424877887946778) (lf 1024097) (lf 1024097)) (node (lf 3162383) (lf 1153025970828460092) (lf 3162383) (lf 3162383))) (node (node (lf 34636696870935) (lf 810743594062610478) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747289283) (lf 963882478497087564) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288199) (lf 8559955859918876213260) (lf 135805324288199) (lf 135805324288199)) (lf 3359063)) (node (node (lf 7046766629) (lf 9371954891426951331886) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 9371954912317672259668) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 1153006176531857422) (lf 7584211023) (lf 7584211023)) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 954858784151683077) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 7600896326860307644468) (lf 12550791339) (lf 12550791339)) (node (lf 113813078204559) (lf 1008923972329013334) (lf 113813078204559) (lf 113813078204559)) (node (lf 974965) (lf 7674539170375017906196) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 116556286296069) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 102262634922038) (lf 12550824083) (lf 12550824083)) (node (lf 118211661586583) (lf 1022425976460066828) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 1153018271965249562) (lf 2089211) (lf 2089211))) (node (node (lf 118208171532435) (lf 963857187447685150) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228341815) (lf 9298086856935755857978) (lf 4228341815) (lf 4228341815)) (node (lf 69825364418639) (lf 124807186989116) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309861) (lf 1153035866970128452) (lf 3309861) (lf 3309861))) (node (node (lf 15100797081) (lf 7896044228741662457902) (lf 15100797081) (lf 15100797081)) (node (lf 7896134315035445444742) (lf 954876376740692046) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108541542568) (lf 6494001588452941152268) (lf 128108541542568) (lf 128108541542568)) (lf 3514795))) (node (node (node (lf 122887) (lf 1026919680013271092) (lf 122887) (lf 122887)) (node (lf 15906152589) (lf 7896134304032744914996) (lf 15906152589) (lf 15906152589)) (node (lf 114912858317001) (lf 123153356161114) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023651) (lf 1153024868632461332) (lf 2023651) (lf 2023651))) (node (node (lf 3288473615) (lf 8053800965) (lf 3288473615) (lf 3288473615)) (node (lf 1098981675319459988) (lf 1135020364117164086) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 103972048137830297449857048) (lf 1022425976594284558) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 115457101795695841518534718) (lf 8560081973902582349860) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1253525) (lf 918821192918990878) (lf 1253525) (lf 1253525)) (node (lf 34638307647519) (lf 102262635184186) (lf 34638307647519) (lf 34638307647519)) (node (lf 140752589619408) (lf 140752723689542) (lf 140752589619408) (lf 140752589619408)) (node (lf 3391803) (lf 140751447769168) (lf 3391803) (lf 3391803))) (node (node (lf 10773348921001831055364) (lf 7896134300734210031662) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512069) (lf 113257214591054) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 855760901323079692) (lf 1958125) (lf 1958125)) (lf 3408241))) (node (node (node (lf 1253511) (lf 8926462006) (lf 1253511) (lf 1253511)) (node (lf 105015240155303) (lf 8265105214304626065460) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 8486529217773582450784) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 1153049057888632852) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 126451891093509) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 123151745499190) (lf 1531963) (lf 1531963)) (node (lf 794715) (lf 1130507970141470742) (lf 794715) (lf 794715)) (node (lf 3416479) (lf 846773493277622320) (lf 3416479) (lf 3416479))) (node (node (lf 102265185853578) (lf 9371909846634584522782) (lf 102265185853578) (lf 102265185853578)) (node (lf 1597507) (lf 7896134317226884448332) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 7674485122781442850828) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211591)) (node (node (lf 783718705347707014) (lf 963865985822670894) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758980235) (lf 8412679184486756958292) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 1153002877996924942) (lf 7584194637) (lf 7584194637)) (lf 3219847))) (node (node (node (lf 5033385995) (lf 112159112495180) (lf 5033385995) (lf 5033385995)) (node (lf 7583703081) (lf 9371954894725486215220) (lf 7583703081) (lf 7583703081)) (node (lf 1098995421161226388) (lf 1144039658134372452) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800679) (lf 882787996645490710) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840614172431630340) (lf 783713202621235230) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548349) (lf 138546787516470) (lf 1548349) (lf 1548349)) (node (lf 1024077) (lf 124804905287706) (lf 1024077) (lf 1024077)) (node (lf 3326223) (lf 8560226102284798001212) (lf 3326223) (lf 3326223))) (node (node (lf 52231030431771) (lf 9297969756748374245422) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377247941) (lf 112157702963276) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 7231799293808627335180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178841)) (node (node (lf 11342766245) (lf 1135002771931398190) (lf 11342766245) (lf 11342766245)) (node (lf 936861435992506508) (lf 9371972926716181774420) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927727) (lf 8560136005003482988558) (lf 7449927727) (lf 7449927727)) (lf 810734797835190277))))) (node (node (node (node (node (lf 548871) (lf 963857190736281630) (lf 548871) (lf 548871)) (node (lf 15637815465) (lf 837768490630168628) (lf 15637815465) (lf 15637815465)) (node (lf 44535523139655) (lf 1135023662652325972) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 891790797853736974) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 113258758094926) (lf 10403045515) (lf 10403045515)) (node (lf 97318457376912) (lf 98964100481076) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232775720983) (lf 1135033558257041510) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 972859989193064470) (lf 7986667575) (lf 7986667575))) (node (node (lf 954846693886673028) (lf 9371729702649489375262) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723570860085) (lf 7600977394952135344186) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034719) (lf 1022424878559035428) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227927) (lf 1153049060572987452) (lf 3227927) (lf 3227927))) (node (node (lf 10551960982613777399830) (lf 963865983540707374) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 9298167931624653324364) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1153003977374351372) (lf 66527500755045) (lf 66527500755045)) (lf 3359067))) (node (node (node (lf 1597603) (lf 1026916381478387758) (lf 1597603) (lf 1597603)) (node (lf 12685025451) (lf 837768494254080052) (lf 12685025451) (lf 12685025451)) (node (lf 1071971074416656526) (lf 9298185951520720978006) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974931) (lf 7674593213570546450452) (lf 974931) (lf 974931))) (node (node (lf 96217938927759) (lf 1026938371710943318) (lf 96217938927759) (lf 96217938927759)) (node (lf 7852236853) (lf 112156226453558) (lf 7852236853) (lf 7852236853)) (node (lf 1108004270018969750) (lf 140754333827084) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224653501) (lf 1153025968546758682) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 963857191810515078) (lf 86868935229470) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309023) (lf 954865383100809274) (lf 4228309023) (lf 4228309023)) (node (lf 105785658228184424664186910) (lf 138001460740158) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3309863) (lf 8560226107782356140102) (lf 3309863) (lf 3309863))) (node (node (lf 15033680016) (lf 837765196256067630) (lf 15033680016) (lf 15033680016)) (node (lf 1646665) (lf 963883575995449422) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 792710506539778060) (lf 909421) (lf 909421)) (lf 3359079))) (node (node (node (lf 1237127) (lf 1135006071070359604) (lf 1237127) (lf 1237127)) (node (lf 1062952877562298508) (lf 9371873829932193398836) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 123709085556881) (lf 1135032458745249882) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056371) (lf 7305793440084505690132) (lf 2056371) (lf 2056371))) (node (node (lf 9731956877) (lf 138547525812314) (lf 9731956877) (lf 9731956877)) (node (lf 34638307581975) (lf 116555749425206) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 140752723230734) (lf 123709622493385) (lf 123709622493385)) (node (lf 1153061709118619838) (lf 1153049058962374692) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 6107160603) (lf 7896134291938117009438) (lf 6107160603) (lf 6107160603)) (node (lf 140200551866527) (lf 9298167921729048674362) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876195) (lf 124809066037336) (lf 1876195) (lf 1876195)) (lf 3350935)) (node (node (lf 12148088997) (lf 927837188803641390) (lf 12148088997) (lf 12148088997)) (node (lf 14564270277) (lf 9371954909019137376334) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 1153035863212032012) (lf 1958115) (lf 1958115)) (lf 3391859))) (node (node (node (lf 1384581) (lf 102262098051079) (lf 1384581) (lf 1384581)) (node (lf 105015105872015) (lf 1026919677798596660) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972254741) (lf 9298194964217533874272) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 738672808569372694) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 138546787581957) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124557991190806554) (lf 138546787336246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 745549) (lf 124804636852246) (lf 745549) (lf 745549)) (node (lf 3211529) (lf 8560181059691454447664) (lf 3211529) (lf 3211529))) (node (node (lf 221197) (lf 1144001175227154462) (lf 221197) (lf 221197)) (node (lf 13624729795) (lf 9371873843126332932172) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 6493920523659648335884) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 1384489) (lf 1035923578652672046) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1008922871206723668) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941733) (lf 7305586271203111387150) (lf 1941733) (lf 1941733)) (lf 3473789)))) (node (node (node (node (lf 286739) (lf 86869471903749) (lf 286739) (lf 286739)) (node (lf 3959775267) (lf 98962086740020) (lf 3959775267) (lf 3959775267)) (node (lf 52232104501263) (lf 1008923970718351446) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040714415) (lf 972855591146553358) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 113257214492679) (lf 13624369291) (lf 13624369291)) (node (lf 3959873587) (lf 9372080995515052818484) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1144052852273938544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121032793) (lf 140747555454998) (lf 8121032793) (lf 8121032793))) (node (node (lf 47832447049751) (lf 7822230222052832739358) (lf 47832447049751) (lf 47832447049751)) (node (lf 1024061) (lf 918836586618650682) (lf 1024061) (lf 1024061)) (node (lf 69825498701903) (lf 1022424878693253158) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 936853182406590526) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 1035923578652377134) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 1035940071998275660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 7305604284502109274124) (lf 66527500755017) (lf 66527500755017)) (lf 3490139))) (node (node (node (lf 303109) (lf 1135002771930857477) (lf 303109) (lf 303109)) (node (lf 12685025445) (lf 7896125296833490157620) (lf 12685025445) (lf 12685025445)) (node (lf 53331750412365) (lf 1135024762163953750) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395718072385586) (lf 7969786154746709934100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113811198828687) (lf 1144031962157006934) (lf 113811198828687) (lf 113811198828687)) (node (lf 103915996995733) (lf 1135019264605519926) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526426882133) (lf 1130488178395004942) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153060609606910140) (lf 936833391197290522) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5972893719) (lf 7527109338470707314718) (lf 5972893719) (lf 5972893719)) (node (lf 8523341855) (lf 963872580879171642) (lf 8523341855) (lf 8523341855)) (node (lf 6510338129) (lf 1022435875822960708) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 1153040265150922822) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 7896125293534955274286) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 963883577471844430) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 7674692288364302270476) (lf 909411) (lf 909411)) (lf 3506535))) (node (node (node (lf 139269) (lf 116557158711350) (lf 139269) (lf 139269)) (node (lf 26941189316623) (lf 8412670159695316156468) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 1135033558256894042) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 1153030366190682132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187981) (lf 123154228772960) (lf 1187981) (lf 1187981)) (node (lf 8120623157) (lf 117653784674358) (lf 8120623157) (lf 8120623157)) (node (lf 977398781112287384) (lf 1022431474555158548) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304291885280) (lf 1153025969352065062) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 50031738740763) (lf 7896161313535881281566) (lf 50031738740763) (lf 50031738740763)) (node (lf 139650796044446) (lf 1035930176930496570) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876069) (lf 17181728862) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 8412526037914533249156) (lf 954858784554647598) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 1135020364117442638) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 1153049057351761932) (lf 1859787) (lf 1859787)) (lf 3252619))) (node (node (node (lf 1646737) (lf 102263642062906) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 1135006070466101300) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704738771141) (lf 1144037459111116896) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547829) (lf 792716004097916950) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 139646433427461) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 1135030259721961526) (lf 103916399583387) (lf 103916399583387)) (node (lf 794709) (lf 1022420479841370138) (lf 794709) (lf 794709)) (node (lf 3326217) (lf 1153040263674527792) (lf 3326217) (lf 3326217))) (node (node (lf 499725) (lf 1134993975838375966) (lf 499725) (lf 499725)) (node (lf 1613893) (lf 954875279242330188) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 7674512144379207122956) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244369)) (node (node (lf 7046766631) (lf 1144009971320176686) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 1135023662652145748) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 7010456380421731205134) (lf 1957999) (lf 1957999)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 95666437537838) (lf 1204357) (lf 1204357)) (node (lf 1532075) (lf 1135006070465806388) (lf 1532075) (lf 1532075)) (node (lf 114912858300615) (lf 117655797973078) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488510992464) (lf 1153003977911222292) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758472331) (lf 1144027564110495822) (lf 13758472331) (lf 13758472331)) (node (lf 12148170915) (lf 1008908577555300406) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415303) (lf 1022401787203895308) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007707) (lf 6936768489915630878746) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546408279848181766) (lf 918821190502891550) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16980091061) (lf 8265069188806141919290) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451407) (lf 1044959919931719728) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178789) (lf 8560181070686570725444) (lf 3178789) (lf 3178789))) (node (node (lf 87421577519247) (lf 1144009971319881774) (lf 87421577519247) (lf 87421577519247)) (node (lf 118211393151171) (lf 1135019264605880396) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642313) (lf 8559982881516640485388) (lf 66528037642313) (lf 66528037642313)) (lf 3277151))) (node (node (node (lf 1351813) (lf 954862082686615557) (lf 1351813) (lf 1351813)) (node (lf 15906250893) (lf 918833288083767348) (lf 15906250893) (lf 15906250893)) (node (lf 62127843434513) (lf 9372081014206750490710) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007251) (lf 7674692292762348781588) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581174406) (lf 8926396506) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1098981675319574692) (lf 113255738097718) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103971162662587912732344344) (lf 1022421578547707918) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902529086) (lf 1044919782925385754) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893333) (lf 9297996769550045495326) (lf 10268893333) (lf 10268893333)) (node (lf 34638576082975) (lf 1008908577555562554) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101272273) (lf 1022431477910601798) (lf 15101272273) (lf 15101272273)) (node (lf 3277113) (lf 972891875030270032) (lf 3277113) (lf 3277113))) (node (node (lf 8338730055520019054755) (lf 9298077843139431333934) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 1008919572671840334) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 1153024868095590412) (lf 811051) (lf 811051)) (lf 3457387))) (node (node (node (lf 598057) (lf 125353251864630) (lf 598057) (lf 598057)) (node (lf 91277957943850287122169870) (lf 9298113875234985246772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150867) (lf 138546787582042) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 8560262109091584475156) (lf 8121131093) (lf 8121131093))) (node (node (lf 1712273) (lf 1144039658604183652) (lf 1712273) (lf 1712273)) (node (lf 991273) (lf 117655797940278) (lf 991273) (lf 991273)) (node (lf 104576584825607806998102042) (lf 1022401787874983958) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249042656) (lf 1153040263003439142) (lf 17249042656) (lf 17249042656))) (node (node (lf 102815008776331) (lf 963857187716382750) (lf 102815008776331) (lf 102815008776331)) (node (lf 516145) (lf 1135009369001230394) (lf 516145) (lf 516145)) (node (lf 130307766132933) (lf 6493893502061884063756) (lf 130307766132933) (lf 130307766132933)) (lf 3260741)) (node (node (lf 88859811120685952419553286) (lf 9371900848231422787630) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107553867) (lf 9372081009808703979598) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023323630321834) (lf 7010429358823966933006) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3449251))) (node (node (node (lf 7379454317793767374980) (lf 1026932874152804428) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1008905280094470196) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 1135032458745348196) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 855766398881218582) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 7527055295275178770462) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 126451891093558) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389304397) (lf 1022425977399590938) (lf 8389304397) (lf 8389304397)) (node (lf 3211535) (lf 1153029269363392572) (lf 3211535) (lf 3211535))) (node (node (lf 52228882915351) (lf 7822230230848925761582) (lf 52228882915351) (lf 52228882915351)) (node (lf 125907840311491) (lf 9371909871923351961676) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 1153002877862707212) (lf 128108608413863) (lf 128108608413863)) (lf 3424599)) (node (node (lf 401449) (lf 9371972905825460846638) (lf 401449) (lf 401449)) (node (lf 130306155323533) (lf 8486529211176512684116) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 747675609777618958) (lf 7584210991) (lf 7584210991)) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 963865983540641797) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 7822257255745224917044) (lf 11745452171) (lf 11745452171)) (node (lf 131405532684431) (lf 9298167937122211463254) (lf 131405532684431) (lf 131405532684431)) (node (lf 958563) (lf 7969687075554907602964) (lf 958563) (lf 958563))) (node (node (lf 43433863667727) (lf 116557159006292) (lf 43433863667727) (lf 43433863667727)) (node (lf 837768498751226002) (lf 1135009369000722486) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804116066455) (lf 1022435872064864268) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 7010609509406131847194) (lf 2056379) (lf 2056379))) (node (node (lf 711652314142883974) (lf 86867458834462) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228341807) (lf 7896161328929044070458) (lf 4228341807) (lf 4228341807)) (node (lf 52232641437727) (lf 140754334220348) (lf 52232641437727) (lf 52232641437727)) (node (lf 3162407) (lf 8560262135479863541828) (lf 3162407) (lf 3162407))) (node (node (lf 15100797073) (lf 837765194242801710) (lf 15100797073) (lf 15100797073)) (node (lf 8486430125394151096454) (lf 954876378217087054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 6936768482219049484300) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375461))) (node (node (node (lf 188423) (lf 1035926877187244037) (lf 188423) (lf 188423)) (node (lf 846773498378748044) (lf 927840485325258804) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 123709085573325) (lf 1135030259721961562) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 7674701299961603538964) (lf 2023635) (lf 2023635))) (node (node (lf 5435957263) (lf 8926462042) (lf 5435957263) (lf 5435957263)) (node (lf 4228309031) (lf 1144027563506122806) (lf 4228309031) (lf 4228309031)) (node (lf 123709622509781) (lf 1022431474152505358) (lf 123709622509781) (lf 123709622509781)) (node (lf 141304358953151) (lf 1153018272636338212) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14563877013) (lf 918821193455861790) (lf 14563877013) (lf 14563877013)) (node (lf 69823216672815) (lf 1135009369000984634) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859683) (lf 1022435876628267088) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 1153049061915164752) (lf 3440955) (lf 3440955))) (node (node (lf 88255274414891845003001860) (lf 927837186790375470) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 113257751461966) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 1153025967607234572) (lf 1941731) (lf 1941731)) (lf 3441009))) (node (node (node (lf 1384583) (lf 138547391594550) (lf 1384583) (lf 1384583)) (node (lf 97318524477583) (lf 963869283820683316) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 1026943867859796064) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 6936669408524805292054) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111379) (lf 1135033558256893957) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665770) (lf 125351037190198) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107603021) (lf 1022424877619511318) (lf 6107603021) (lf 6107603021)) (node (lf 3514795) (lf 1153024870511509552) (lf 3514795) (lf 3514795))) (node (node (lf 102264984453258) (lf 1026907583170691102) (lf 102264984453258) (lf 102264984453258)) (node (lf 4765294659) (lf 927853679464792140) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 639588119208902668) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227975)) (node (node (lf 8486285992611741450374) (lf 9298122879135705120814) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 8486466160781729382484) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 5682272792713718054926) (lf 8389501029) (lf 8389501029)) (lf 3375485))) (node (node (node (lf 9597722763) (lf 1135019265209892940) (lf 9597722763) (lf 9597722763)) (node (lf 7583703057) (lf 8486529193584326639668) (lf 7583703057) (lf 7583703057)) (node (lf 1098997070629994644) (lf 9372081021903331885156) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8523800663) (lf 891795195900248086) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108257235091) (lf 8486285987109820284958) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094124085) (lf 139646433361974) (lf 4094124085) (lf 4094124085)) (node (lf 12839492374438240485452) (lf 137999044821018) (lf 12839492374438240485452) (lf 12839492374438240485452)) (node (lf 3178773) (lf 1153035866433257532) (lf 3178773) (lf 3178773))) (node (node (lf 34636696838159) (lf 9371756733043346669614) (lf 34636696838159) (lf 34636696838159)) (node (lf 7822338331541218279556) (lf 112158239834188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 7305586270103599759372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211609)) (node (node (lf 11879653543) (lf 1144009971320356910) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027697804) (lf 1035944470044786772) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523735119) (lf 1153024868229808142) (lf 8523735119) (lf 8523735119)) (lf 86870478733342))))))
set_option maxRecDepth 524288 in
private def p23694 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c0904123808e048a093c047024d04960238124816f011405b40b1808a02c2059c0450165047e023811ea0db00d4085455f8a8e157a2b1c5470ac515fe2a4857e8afb15242be41cf806e073a1c0c03907010dfe01c837e870b00e41c2438380720e0a179c69f05e50bd634f82f485ef1a7c17b42f98d3e0be22b0c5470ac115962a385648d5f1a6c35746ab8d361aaa354c69b0d511b6636c8012a0d702c404490698116175a833cef30d1e3bba832c64f01ea1da2111c5d104460884327906388ba117c01447698ba2173c0488fca882717e42b641a78d2a17fc20986bd034e1da2830c41720bf0d9c1cf505d8096128a82dc54d0ba2073c12150319c06093c76743e180420f8481840ad87c202b40485059828206aa823d04716e2138c5c0505787b2109a82ac01900360562823c4f909ce2fba3a2c7450ea2411a829cf470f3d41462a185fd0d0a074c2b6473b8d261cea827c65b0bbe1a8e34986a2a09b3b041548e3c9f4308348084f53841a3d4a39dc6a31f421cea3b3c7c30ecd412e28986b48927124c3275049853e193a823c7f71fb9411639487409eef3ddc31750439ee21d223d5c7ab0fae1d923d2c7c30f491bd601e87db0dea028a820c5f90ad51ba63e786e900b11b9e02c86e7037540fe3d187d70fc930863be87038fb61c0a3e3c7e30f8e18ba380c7dd0e012f1e06e811297532ea428085030a0a2ed25d4cba9178e14446104ba98a26145c5d4503d976e1474607503b8a16143c5d34f878d3a3e1a81cc13b023d40c61d0842aa05b40b48188a04a06f19f43428b048e631f5c39847c98fae1f2431750358fb61bd2812d035204a306281ac5130a3a2f02819c7ad0e8140c61988b048de31f74378502f8282035403b502d866a0ce44ca502b81ae01da814c30d06062892373c7190dcd409e25e86eb80b21bac3c147818f021f3c3b748d9808a09d238dc7cf0e35235e46b88d900ed0576066807682b7057400e815aa04b145c5d9502385c6407426b447f83e206ea23bc4770c6e11fa810c36906c611d280fc0d7035201cc225501d8e8a1d443c846c58d3a1a2430286c4a0171a1c8054fa38d363e8a7b5c3231ed60b8280dc4dd14f1406606a81a88eef1f5c3bb50178f3a1da2790cf210aa23b1280ac7510e893ea61e584a28f5b1f0c3d647eb8d320cd47d4473b8fd61cec35bc6950d6e18a416f50139ee21f7a808c699063a3ea2807c3211e913eae2a18faaa01b19f42fc86b4a017043c1645009871a15aa803c5850c31401652a900389c629b2800c3d907f53ffe1e480769ffb1bac02c4ffb840a168a39cc7990e71123e229848e9ff312fc7f64ff78d3e0d143644ff58aee16823dbc5f30d6916ee3db85ba8fc31a2c36146dd8dba1f827f9c4310c353fc605784269fdf0df41fd4fed88ae12927f5c6390c9a11e27f4c69f043a0d1430682f30c821b2a7ecc69f09d22a2c18a85eb0b3a3f623c3c7ed0f0d1aee34a86ba9fcf17fc35d4fe58d021ae2266c66908f1132e265807309993f8e22c845b00513f0e34f83470d95129e2538a370bd23f0a253c4e714d9128e253863f09453f8630086950d020cfc35b4fdf87c20f7c0144fdd8d2a19f42fc86b68adf150c2b74fdb8a92181c1cd868d0b013ef61ec8fbc9f6f08040fe855e8f67173c03a820103fa3eda371c6e30f6616ea3c7c5bb0fbe1fb43d946df8dbe1e3a7ecc4e314a93f5e2738a369fab1f8c3c446b18bce1a7c18a86670d613f4e1ee83db00513db67b687889fa300940ac436b8c9e023c1b580f30051097612e82869f9f19a425f84789f9b3ebc3f84fcb8a9615340144fc98cfe147435a4fc78bd21aba7e2c42d084d3f0e7da8a8a9f831f843f187bc9f7f3d1c3dd4fbd8bda3e327ddc5f31f731a5435b4fb78b860f641ef855f0ac219b41bf4fb589d229b27d9c0af043a0d0c1384fb18a8e179c7c6472b9f421faa370c6e10e553ebe3eb87aa9f5b083412a47b58f6a16ea7d5c38d0add3d967b286bc9f530a3c16f4fa7841a0a3c17346b58d2a1ad27d2c42d0c2d3e8e33486a89f431fb43ef47298f861ca27cfc7290f861fca7cec1dd0c1207827cdc03301d20412375c7b90dd515ce1b1839e857b01242b9826103bd0ad615a863905793e6606a81aa81d303a4073864e9f2f0a541794f95877e10642244f938a9215e42eb4f9180960d9c1ec839c9f1f0ef41df83fa9f1b1a7c10b85d69f1703940824f8980960f0c03b4f878d3e0d3a7c2c5490d3a1a243274f83813617b41204f81819e068238cc7dd0e313dfe0fe8049036207827bec04903fe078a3adc7db0eb5111622280768e7b1cf43f1871083130cdc04f81889ef70f3403b4f798fbe1b8c39d87c505be16dc31745a98b5216b431782df1eef1f243eb873e9eeb038c0844f738c1e10aa7b8c7ed0e753dbe34a828f0d020b9c7ab86b69edb1b743f74f6b8c521ada7b4c39700513d9e34a83390c02083435d8f659eae0b8a2aec5470ab93d8e38387cf0df13d863fb8f5f86b61d3e370874e9ebb053c1734187821e061a7adc1cd1eb3151c1be85649e9f0b843118f4e9eaf1fbc7aac7e30e793d4e14682de9ea31a6c3584f4f85c616b43514f4d8792168a7a5c6f50fb61daa3dac7e30f693d2634b814f05c53d1e3f687ea8b3b19a435841a78dbe1fd20d2c1a500d6069a1d2c3670749166e2cd80750b39) (q (ReplayFast.packedGroup 6 0xa1a186c5db0cbe0c34351474d8f461d32892c5c30baa0902891c5eb07ef19ac7a843ef87de0fdc2eb5121826603742448114a23f11ac237864ea23b01b42d1511b8ab60e0a078c0f10c9d44660d981cea22f07f40ee51158ab61692889c471020d44460728106a21f1bec3cb510d93ea145c4f1510b8102026a884c07f018e02ca35bcf471ee21ada883c74b0e923d547a386b6a20b1a6431285bb0e821fcc35b46258c4a18ac881cfb922033d5c16f50ff8106034c04d4f69a0c643cc250811d1ed143f610181ce9fff00e47ff4f658a263d9287dc6610cc6195452a447b8ce23f8c23d50f98d2e1a5462c467b8cf619e456c503fa07e154a87bc62905bd43d603d80a2a1e7418c2524fcd8cfa3f747e687b8a1e3190432684a4a1df083412b47ed877a1fb2876c79b0fe143ae0d781baa1d30cdc10681890e7a0b8a873c13f20d9439610b82f6a1c70a7417c50e18272049205bc0c9016d437e3808704a1bb181c2eb50db8102056286cc08702b107d60fa8ffca1af0a3417f82e0a1ab01ac14344b99ffa1e0c25c4b0d81d60482217cb19085e2c32869c5cd05f51f3e18187cea1a308343ee50cf837215522bec6070d1a0e6c2be50cd879e1692865c5b905cd1aae33586aaa19319dc3e450c7842609c2862c2130bad430e1018286a0fb19bc83e422384460be2493c6c70d921904493509d887e0f64303909ca17f1794337855c93f318044fc50a3826e047a850c1cd0abd408e7e6905085eb0a5417a4f8d8b0615fa7adc66d1eb53e0e37486f89edf17541224aeb851e0b82555c13b0249249e2e682f28a0f249c81190bf1556141c3668f6e8a0f249c5558aeb0a0e2b8a555c9271f1a2bfc1978ae3214242fc57d86750d721fbc7aa84e7155617a42ce82fd20de2a6c16a8f829f1b42fc81186cd21450dae36086bf06d63e32850d0a115c5430603781a8a17f2bf485ec4e915c542ee2dc84d6a173115c23c50b786ea11d285ac06b089942ce0a282e0a1630a5415c509b8a46426a857c139023d42b60e690ab8bce1592854c60f0bad429e174834ea14b085c17950a395d61374571509f842e3e5a811cae32046427a850c4e3158d427e57184e915fa3f942738aaaa13b0e6c210509b865e3f9a84cc6890c0a1b0a84bc7510edd425600f829ea12712ac348472b8e561a8a848c3630739423e351901305c1423630286890b0215f410085a4a047408c2748afca047138c811508b88ae11d23acc3710eb20162844c7cd0d221dd43e850878f8e1fba842c21d04e9420e04380b09ebb3d74012839ea1031b9439381d4843709c4139821b03c141fe0748104a0fb073415b507b86fa11d237bc0130ded41e638186daa0ef19b42ae4fef887e0f642f28feea0eb021c0595073887e0f6421050718c1a1f82835c60d0d91416e2f2866d06fa15727b7cf6f15fd41062f18fa2a04719a456350098c161f827f2c5e90d513e9e33385e30d513e6e103859e9f070c4c50a4f6f8a362b8a7b5c0eb023d3d7625184a108be047a7a9c20d05cd3d3e10385a2978f182c36147658eca1ddc24644238b96108a3f6c36307411f8e34c8f6a8fbb1a6481147db808a41aa3ebc54720b50f8600c83e08fab04f47cd45ab80663e0a2d4c5ab0b511f3e3498f4e8f9b1a0c80447cb8d323d723e2c3351edd104e2a184128f871a647a947c1807e2f1a3dcc543208111fe017847e8f4f0cc47d347a18d2a3f92085c03302150b8e34c82e28aa715042a9456b8a8615aa0dec02f037906fe01781be837700bc0dd437180620dc21b9c03106e502560158094822b00fc08a4113807e044a08bc03f022d044601f811081fb00b407e40a1807a0282051c03d0145029601e80a483ab01040ea41d78082075a1c8c04307210e3e021838e8d731a5435c456d8a8615b23cec7e30f411bb63f686ec8eeb1fb43d347718fda1dd23abc7b90ead1c963dc87248df71ee437d47618f721dc23afc7b90ec11d563e787548e471f3c39147078f9e1c1a3a8c7cf0ebd1c563a887148ef71e743bd47138f3a1c4a2ddc7c30b751e8e3e187c08f371f5c3ea472f8fae1cba3ccc7d70f451d1e3a3879a8eb31d1c3ac47858e8e1e123b9c7470ee51d8e3a387628e5b1e6439647278f321c9a38ec7990e39004e3ee80128ea71f743a9470f8fba1c3a36cc7db0db11c7e3ed871e8c5f1f3431746ef8f9618ba376c7c50c5d016637780588dcb1bb402c46db8dca0162009c6db00253d9619c86010d2a05341068f64a0df146c19d814f05c218b434a82e30b7218a42d986bd0f131fbc3f1878909ad3f9e34a8fe685bf1a6416f42e78d320b9a170c69905c10b9634c82e48d7b1a5435e44d78d2e135a2aac5410aa9417e025905ea0c3012c8305039808e40e27fbc60d1fed1f8634e87e0857b07fc15e4f9d80923e722cec69b0b393ede2a38fb68f67019c3d94573809615ca7d9c60f1f653f1e34d8fc69f9317fc7e44f978d3e3e5a7c5c0351f15077602481dc83bf01240ef41e1809207820f2c04903c90e8602583a0873f012c1cf439d80960e721d1c04b07450e9602583a48d8f1a7436346c98d3a1b22361c69d0d851b2e34e86ca83c701240f142fb8d3e0bea356c69b0d59026e019809a836f15340db436d8a960db2084c0350211041e01a8106820b00d408240b5808a02d22c0c5490b013dd601a8f748243) (ReplayFast.packedGroup 6 0x342469f8cd107ca15442348b6ca337350c2998d48a33302a421351978a8e15242cd47d780c601b406980d90fad46561e28380a07b29b41658ae498c300d463046858c6a17ac34283170c92151c2a69193168a40f40d58071027a073c23c84ef0a92151c2cd8c0517f6295460085851a1b34341548cd4a327018c03281aaa3230f1406983f50899455e3f78f5505c12a5e1918a96a07b2d1482c4c6f8fe23f72634c6b3175240f2632cd3b1a8e12246734a9786522a5a630c0e5183b02047e5459f8a8e152403980710b3d2d1603680d5019e1f5a3f1c06d03551a163428c688ddf053486b4685987a15242a3859b18ca31842c28315168a0c5c53c82fd029a34040ad86ef183a1524632854718c216142cd8d010be218f432487e31f5e31bc694819909520e1c2b5868515d931be18e8aec8fc7152463285f10c7a171c39f87f10fc631ba377c28d0d32151c63086630a92319431e85c70a7e114c34186ef0f92144c39f8c6f98de435c18d86ca8ddf1524632868308a616142f885d90d2e18d42a085eb0f921bbc3df87a50aaa06e48ab8315168a05348c851578ba217ac8ab8240a3231e2c39f84d70b720b9417e8f50a31f199c7a8518d8be619d47dc50a18cde42827fac3c31fe91bae37584b6a12f0edc2988409071e425c21d518b8b7a171413851898bce15728c3c0e302093fd61008ff4a30b0d8c1c147838eae1e0a24fc3c1099d127624e849f0c9d460e0718137024546063348fe4a2ff0a6c11082f2a2fb1594102855ca2f710e421a89aca2f317b412351498caa45228bbc0cf07fd45d60649082a2e7011c022819aa2e3035482c516f88a6135a8b6c6811f710fde18983f6a2d70c4c35551698e561ad23e6c5430f99459e36b9008a11317d42a18589211145963f387a30c2d458e1cd868d0941412e33f904aa2c3179c122515f8b221a428aec14f1cc9456e80a87f71f713d663368f588fa71f4c34851599f7216cc16f515784ee18628aac6cd1f4544e62f986750b2244e47dc5001887e40027adc5ed1eb5454e32082b6a2a3451c3f9514f865e3d847dc514d8bb613a418786a30ca627aa3dec64105f11e763ce87bca297115c26851498b22154a3e9c79d0fa5433e3d290cea28f1e8c30c43078cbe0c1c351514586fa11f2850c5e72141450e19a8984a2733efc30b512b832640e208cc023003a046487950dd855206ea86ac3a1073a3e4486e506781de03b43274f4380fe031c04d910901623cee1ec860f10553b5e3b186fc9d2b18241364aa188ce26d606e80fc8807100c2e183fc93330a6c11082f88e5b04f408346f58bce157a2abc02b01861b6a1f9c55707e60e02286c5c50baa0ffa214c7630e19108e21184288997010c01f8e7e895b181436542818dca1cb41404325865a0c7c1928aa0887b01c486a400f8222003c0ea43698a56132c4cc84ad087a0da484c89b500de01b405c80d5019e03242d18ed71e8609e413e86151e76371c706802b00f200f41dd868f026a277436d850d0a121bd24dac999095a10f41b490990a5626d474a81ab00e2168c1438f431dae185413c8f3b1e52121434789dc9d2b42641d183a10c1600841b386c9084e065405849b58a563a524ccc3690a5644fa256c43d06d214ac2568141227a01bc03a83cf035244ac80f82871de112b6256843d06d2266479e8f41087214ac89a8ed704f226d425889ae933314ac265d01f034912b621e83690a5612b41258279227e44e476b44ad887a0da429591430996069480f906713323cf47a08435137a12b44dd51438a560694833901f226a17b484c89991de23cf489584350b3626f44e3866d06fa159425881c91e82450c82c50678c160f648335143a13214ac03780c9227a168c76b912b1332415e3059056a28318c431f8478a27f050489e913380de06aa833c427032a1b2280fc60d06921b227a1cf3f0a623d0a797c5bd0b960ffa76bcef11dde3a2e2988eea887b0da484c852b203e182c5e386c90c6218fc21e8349034920ae2f690c4887b419c13c843d01ae14ac415913d1e8220b4038813903c6261c7458ed70a020b0c4c4482d8a5606aa415c0d700e60efc1e581a91e5e3d040c9898709163a2a21ec0d70a5610f474a844c887b10f406b852b226612ac06b8987096212b4416882b13a601dc09e8478930f261c16889dca0cf035c295913f227a44d40d281ab1de23bbc0c980711ce2078c2d19067090e3b2c1618ad6a27f01d41e683bf0796078c1438ef31dd23bbc8338ecb1de215a42428c2aa27b050426851298b0a30aa80fc0d70a563ea62258e9580e606aa4ccc9990a0214244df499993b2140c4de43698a56402434586c706d2407c06b819308960efc7d44369a25209e413b87e10b9a16f434586c720e2402484c852b1d2a3cf41b4852b034a064c74289990a063dfc4c4913185863b5274ad12904f209dc3f085cd0b7a1a2c363907120124264295843506d226660d28347031e064c4cc8f7f130626fc0a68e6505863a521b4c243019e069482c81ab0326128c252807306d20e7a895cf3d0c2a3d12894c68b0d8e41c4804852b226244a48958eef22770f2c06b844aa26341c489891398a5644d289bc0eb207144d606a8287226701c40d551319de244be2978eeaa25b033c82c512b8a5612ac80f80d70326112c1df84a2a2530364225912780ea))) (q (ReplayFast.packedGroup 6 0x133a91bc5e91ea147c61e491f0a10701fc88490758c1e02c20cbc19720ea183c8415075832e41d2834c03f025e1ba20dec1ef0aa206bc0de421f843e09a483452358b86109a919c55b039d48c6298840d087548be0fd81350dd148b67a5843aa45717342ea842aa453035c0d5508da11a166a132c2650bad489e2de85cd0481489606b9058a44704fc2694f7b840e3dea046c08f011a175a910c0d70899487e2b88419073d44860699120a43b0a5c01451178362445a815c13920551e0e3c1837097870a5c14c8fde976b09e430c495d8a961524324863d09420efc1cf494d976a25744a6851112cd2ed65e18bb50a32306a5e1c51f0a2a2f0a90dc13d03411d5e23b84750ce23e2a139d1bd01c21d5a135c2730b9a09aa12bc5f704ad463e2f1918ea4333e5c33592178b8a3d4290ac7ef1eaa2baa909c5ed07f50ff61fe83ff0bca4612908c54b0a8e0e0a721c0c920e936f66de816b1c852fce26e8bf2a41f2f9c27d8c3ea1131a0c2579088a2d3194c8b44f37812e086404847c5841a1f12795ce0f1e6e102c7954bf389d2138c5f9520d87620d7c20491d2a417108c3f6910f1f22181c21340f386fe443c1b28420810b0e7404283a081e303cc07852098b363d662f28f588fc701c43f152078bca157a8f0c35f23c1481620491e0a40714bc26a8524a40301c403681a0a3ff0fbc04d51fd880a0e728fdc3c100ed47e603d91c0a3ef0efc20d839ca3eb0f8c21d512187ea026a7b1c171034111ee0b881a284930504269423f847e1714124401b803a006c00b802308f51d5e7b1811086e7119c1af91210eae0dca8f9c141236d47c62ad85a0a3df06347a147838f0612da8f6c57703c147ae1e48382a3d346240e751e7819e026a8f2c02506ba0484240838ea21f0d8c1de837e8a5302fc206852f09aa028c8878528a3c71a2c8d851e187560e3a8efc141019206a28eec5c30855476e03c80bb014547661e0839ca3af03ac09151d580fe031c04d51d389160e3a7c4c2051f11474621d876f0ed61d5481a8371001a028a8e7c60b0d9147361e5853709a116ae04085aa853f005c00d8076836706cc14f51cb802a006403b51c981d2041a8e3c3ab081210ea8e2c36507011d66021835f0eb10216303857e8107020c04285d6a387156c1c0511b8792446a8e0c40b014546fe0b9824f014146f60b990f4a227039488951bb8cd21ab28dcc457095146de01980cf00ed46d61e58535089946ce1d4835f071e0dc43a9875ca363182c36551af85fe0c7c3e151ad8ca61a8a891c3172245411e82384fb09d213f45b4441d883a107c2eb51ab8912044a8d4c3c30aee417a88ac3c9222907d6017812f007e0eec0fa51a7804202d2860c141218244f20dfc1e9035e06fa8d2c06b00de133a7bdc0d91ef5468e01883b31ff9468603d80a0a33f090412380d10135307666a8c1ca33b011402d8275050d2fde2c48bf69a8704ac06e8110972316145c84d239a4634cc1d88d42a327031c03f80b0a30f00dc0198246a1fb151c2a690fca27301cc89951298a8e15246169129184943ee09b80e3020d43e609e80cf035512f62f584bd0c6a3d42694c031005e341a691c3b9076a34b2373c1af0dcd338e01680311995335600c805b013531be5ee8106985301fc05a4c238e12044a5a2c5470a92308c615859118511a162ec91388a7f10242428b9a897b1a1431a85eb097a14e435444bd8bd618d43428d17062e2d1429583150c7a19242a3854918de34fc09a8c5f0d9a166c6a1853f0d1e0eec230847908ea12f409e87d70efa04140d08ce3094a1c0c06d81710fda335268bc53b0d5131be31a85eb18de1aa2689c1391947064c0d04b4580c62d12637c6850a560c5418b863d0c92151c2a486350bd61b342cd8c6f08c211e423a8035027a1f5c5a28f8b020a12940d080db0fda05c465181351a020edc66a870d0f0a12dc25e84870d1e3532680c5c70b9e10b42108ce719c210242428ba709aa335a66ac113090e122469d4ca38b8e173c21684210c7a19242528d4719ca33ec69c84d50812122c5d34c6f950614fc668816502d633ec64f815b046a063c68983571a4514fe2a485470b360bf429f8a8319aa05940b58d011946056c11a818f1a2e0d5c6944a83827a41b229fc53f0a921a3c8c38a8321f631bc2718c4c98df43e42c28c51150e2d446468451051a0c8c33e87c918dd2a0e87c853f0a8e15245a58c711506311463e828d029a199422883230cfa3ddc17051878a8e1524602909797f616146004d49825e121c686c113184212da684c485212d318e072810894e702ec7fe47d7826e461a342c5eb062e1a143eb8a730a8e15242a69193168a06ac0398071027a073c2d08d0d14eb0b445084a738fae1a1418b85470a9229d42c38a7294eb0b5453a4c5f8c6a31762f586a897bf317c5ef8c5c98bf161c2c48c5e97bf16446314a7385aa29ca5eec01d01351d5e3ab870896db026c00e81048faf17ac18b8b6d0fae1a1432485470a9215342a5863520b206ac0398071027204f40e785a108f20e0c8cd8d09096212cc5ef8a4917ba161c6864d099a1235228cdc63d0c921292684c6490c6a11e42a38d2f1a1233442a882a908d2293a5b6c685062e151c2a4854d0bd6464c5a29059035601cc038813d039e16842e786490a8e152c31a847907060fec8cd868f1a5e) (q (ReplayFast.packedGroup 6 0x3db482553299eae4632993c5490b3635428f3c08123cd440e19c8601041a440a3cfcf710f3d1b8e30183d30dc54bbe1eb92eea64b1734122532386ee0db22b7c5f90add4c8636b86c4948317642dd4a33946629dc2188a40a63f1a2c32742ad855a193a98ec6d70d8d44162ff83d32209048609b8120a2b30cb48ac42938cd61ab2148c0af04d506ee14982910db21c5c0dd531b861e0c045a345af8d2a16ba925c5a724954c3634c8f55261945663008fb88c5f17cc2ed872a8b5f16bc31787c9202a1fc48ac45af8b6e16ba4d0c32d13414c667808ef708ce38f298bc07901760252989c4a5094611741cf49f5863e27d2893c06f224d4c0698984e326014c562f486aaa627138c27d9123187d4c467828dff030239d2987c21705f54c3631587c6a6171a2c7e1530986420b8a83cd07902254c1e1a491b0a59f02349675305a2461b5a981d059028201bc269530185aa299297fc31521494bf60a081a8a18b17ac25e90c4a51309e494452fb8d164bca2b2c5e30ac94be613c85f70c354bde01c80370ac94bd634584a094eb0b5453a52f38c1a0d243654a0785aa0b4450350c98a8617ec1eb85ba9ef3150c86445a986061a4c18e828f0d0e16a47bc86a2a5e33dc431552d5828a4b52315c5b70c560b7a947c43f251d0bde10e834305ed4bbe30185baa5db01240258580a5d71754121472583aa1c9438452e984f20d6a951c5f125454b9e2708b3aa5cb01d40ef52e3870e15ba970c58321422d2a2b6c5f10b1219dc2b6529989f64a6296dc14d06024b6a964c54325914b7e0a68c58a5bb03a40845049804a009c82452dba5aa2c1296cc14d25af0c7c10682e2a5ab0c7457552af841a0c7c95752d38b720b8a968c18f03414b3e078815ea59b10c430b4967829a259a931c57f24c61602965c34909594b2634187c89f1b1ca43d182550c3207447c652c785a22bf214bc5832141070e14b81c2a58b0c7418f8994a5871814344857ea583182c95052bf8d321e2c3c887c9202a16dc17352bd878e0dfa95dc14f0fb9070e10a81c2a5430f6495052b985a2141a95bc3d70fb909961ec826525414ace1688aaea55f051495992aea56b109c1e885baa5671d2c7aa82e2935310fc1ec83fe926f26a449b831f120926a6190832b13514abe195835aa5334abc94c52b192de09e448252af8d9a4ab627192a6a55725c4168892aa553085c14a831105f1427e188909ea54f315c776c2d115cd3b8e77684631dc54a961eb84d69fe717d47f952a38b121862950c43f084d4a7e32086ca98ef322c63b858719054a762c88c86a5370fc41fc85d6a5334a543685297887a49ea94ad12324f14a4e18a82170bd60be431c8f50a523020c04d519fa06a48f2123d19f0102091a3cec5d90b2244ac3ce8618a51f0f647f8528d8b7a172c1fd528b8bd2400290bd21705f14a262fb8618a50f463c3684fd180423f4292fc34324bd4a1602c87730875158e2af8563077a0d8c2f2837ea50701bc03981a0a5030b5462c527f89c6306a93cd279151a0b2c581439980960e64014526fa4de2c041658a8aa4fb10b420147758eea1eea93dc0d5034131d62c48c74811f023c04083fea4f30b541688a188abb443c2ae83c324e549de62c8bd50a2230d293ac29b248e0bea939d17d0b461572938ca6f05962b9a937c2d105aa285a936c4e315cd3d362af8f4d0ac942262f3822f0abe15941e48f4e820f01c408382ba8caf195c844526b8f5a15ba934c6750cfe2f8a7f8c60f1fe1499e194916ca4cb08741a182faa19f164432a85d922a2463413b87f3219e0902931c3c30b4949863948732a2a718c48a9525f843a3e5a92ec27922a102a605484228243038c090525b8b222ed292cc6811e8e3dc47dc85b32021495e2ef865b0aa92ed62fb8bb4a4ab17b42004447806e00d415a41c3838606da222c4470889494e1ac9150a4a3085c120524fa48e26628a8c5f30bb246342c89150a49b0c0c106904f20264042925c3030d461f7c7b883230d0240442d9872aa4831f7c2d992408c4f146c0a786bb0d7216cc2d886270fb949261e1839ca00f09e48035247803e008c0ac52458c0209e47b086baa48743b48c6472b8e563ee291fc58520a148ce146830521652fde2c88bf6a4630c0491f42238d3e088a3c1c3b30f051d661d48758a33b017c8ce47eb8d021faa917c3b7246146fe1dd922e976b176c5da427382e609ca294c07b0a510dce1d68372a2d319d48b450a380f646fa08cc0650231189607190a28b5f16bc312516d8be645b2815c047205547e605f91f8a38302fc8e051ab825e46aa60ec03318392a860978aa0a1bb07cc86e51f1840a47c290fc20524650fce1e683f2a4330f0c90f51ed862648628e6c14123993cde1ee8f368037040400d5113827e444a88ac2052229470e1e491c2a29308048f650eb83d243aa895c5d922911f362fd87cc81db03b489544138cfa104a3e0c12b0f811ee633e87b88f4f1a643d3410b827a042a841c0c72105461609e9110a15b0ef48c24c29818e30a2256c689095919be33790aca2b717a42ce5091877a4242830c3bf20c115ce1de857284eb183c05782748fd70cd48ad87eaa43b0a6490e52419ee20b7a355c3170d552b0e1688ac2a47f0c8c0a6915b05c509b6109826c8b4f169c2d69102a47b0edc06286daa47719b42b152398796) (ReplayFast.packedGroup 6 0x102c7084f959b8e3ac40b08e529f13161454c4c8d8c0a1a249764c8b99160d4c64585db0be646343f98359228d322e2ed937923591d3613c874d25f1320601b8f8898a3011c02584a8985b17b48004c05890a12247474bcd877e3e5422484170bad1ec602591fa8dc3180c18e81d318c61ea43d88f550dc23e841ac8fac86db0f641ba836c972717ac7a84b51a016498412c4afb98a213743d04a878602189a0c4c3210a32062214dc5fd05351e863d08a788c3b180430e45b18cfe16c23d0cc0516a231440a68a87064613a46458afb0e86405436f87f725a630b42738b931fba1e846408517213a2f3257dc32321ae432a543cc8d18a22bec9d98b9309d2322c3669315150d4ece2738c50950f0b2c5434c05a766322c628936509c63012865d123150d1e863d08afa85cf144c22985b121960b9c3f785b30d794ece2748c50a54b114c9524c638d06318a2d7c44f0cfe16ba3a2c323029a1d1486b52d38646144c33f84530602053426b85b125a529062a08a40a5e3032c14351018d321a8c3f387df25e24e423c7c5410bbe1e3c827473b8a92151c2d0461d8e76187431191008c3b3ee430e873aa7630cd48b65233864248ca924c5db0d4543de36f87f50f22405419190f68b0316042bf836724910a6e1988fa103a6411412a42218536088417d50e38cd60ae21bcc37908f93eae36a918098c717ec7d54c3d8212318c8714aed8bd61abe36a86ae94f330f453c82cb15d941f6188829520f931b60408028987b30f48918c6c987b13a461e456f8ade1eac20a5241864645ae2d3916b24821a8a8ccc441233107f63358037006a0aea083c1fd020d1d363a6835aa027404c9a75373a5324262335c66b26e54ebe36b9098a75b0b4448f53ab85a22b629d4c2d1159d4e5e36b83689ea742649cb47118c5a135a0c4c14f07ae06243888fd51eaa135c3168f52a74f166c7834f9786123e5a966c5f525991b8e34c86e2a74b17541fd53a39dca154475f4b0585a22c12721c18d1c854e8694c86c2a48719d49214fa59f4a3fc29bec2d1156d490e921915e86ab177c33a85f30b224de4827937d06aa494a9bcc5f30fce1f7c3d18f470c320d5c8c652cd8b224b325cec4e9173919ae27d866a8ce314dc29c8f3c8cd719c4168866b24da4de29cfc2d115f14e7633a8303209e1f7c7a383230d714e6e2f9860113a143b633a932d21da457a9ccc15b2216085c122499393260cd44d3494b8a2e252a87bc6bb0d7216cc87b539584ee09c29c8c20d25dd19c69ca867109f64e42199c68706653f9e28b8fe68ef31de42484629861205143958629211d25b62c2896ca72b4e543358c56a72f166c7a253958cd619c427184e918154e4e2f986baa72313a45f6538f8b0a1f329c6c27906060c7c8278f5f9ebe1fa23e2c6810f894e2e94c86d6a4c7445c0e39262a7130e5c2545387a2b23d5c96b5385868e1b1a9c1c279255f0c04957537d8bb216449be538186822a729bfc5f50bee272a9bec6190f3a1efc231879b22bd425e5fc8c050b0e2ffa5fbcbf7212d4dee3f387a317694dce9b993798cd619c49bbcc0b26eb0b4456553738ce24dc6274936f97da0b445604c7b8b12161463d536d8c1610829b5c3c107414da613c8ff2a2fb0dbc23a44458cda0df4201917d08894d9e2f59154a48b0e8421547b78a1619fc3db4fe5865a49125a7c6cd1fc92a6654c82d1169d1c8e876904a8dcf1d9c20a41e983d21b9a007c7070e46003a9b2c31526954d8e09e8f8aa6c34a647f2535fa5324c02854c21d21514d7607b847ca6b711dc22c83808b5b0c0c2d6501187aa16ea2d4c4530b5116b67aa86dd202216b435146278676189a993c547264d49d61109274a4bb0cb492e522f817e48ba294c17b0a51428e05e90a28233017408c524b8cfe492a2b7c67d0add4d6634586c6a18b1a6c86253578a7245c21b5c69f06d540ce03685a498f3161c63c45b793be27ec1c689c888a33e84819845085cb1e2c3c887c9202a16dc172535589f2138c518535389c630629a8c07326a14bde0da81e4950316242c38a808bc7178c97b535180d611229a7c20d05bd3fce2ee8ff2a69b1aac538534b8bd61672575c30115d54d261b18380a1973d547ea90caa31319b48c453478872177430d50938cda416c1be8583212611d2686c12f1a194d1621b8410820719c423a847906f6040a9a1c47908fa131c1c050cba196135a90fc1b1243d4d062e58400a2bf19548af50518d36414299fc3c708f9040e0818076a67b0dbc23e533b897e14f2355c5eb0d554cc63079330a0df183c8634627a0de3d5c31345b1a02a1fdc3a186df08a6144c35e85b109ad4ce625293378d1a15ca99ac5890f99458e22b9162a667115c25f926a95d705345755331815e09ba8b1c4bf22c54cbe2599300a57f17fc28b86bca49717fc28e86bc8f8b0a3c19a924a84671a341ca84a0844b089411985d68bcb18043e243778bca3f4c1bb8028a2c3085c8b0526b8d1a12921bbc37707f545ae2d3872aa0a3183c8624f97828a423a199c51506653dde2de8f2f08020f14225436d872e0db23bcd26b0ef11e9e2c487a720664142371c20d0dc51f4e2c887d322551f2e1898f970b8a45aa2dac29720a111460e9856c86670ccc147869908a2053c95f84d70b7216d47bb87caa57f0ccc147814f257d4cb633a87b6a657)))) (q (q (ReplayFast.packedGroup 6 0x20489084270ae6165431e881903ae19242a480930b8e173c04e80812242109c2b984a9019e12f444386f3028216dc4ae8c7525a21b2a2dbc63d03ae192425484bd019e334c69d816d1a3a08d49688d15013a171c2e885491a4a09c412885b709d226fa4aec67f0a92024c2b986f3095618f432484a90a8e40942898bb90cb62efc3e98bbc910f171c2e7809d084e2e9c2748bb29033024c2e786490a8e16fc2a5863525da48441c0847907fe1cde29b92248e6b31d431e86490a9215cc2548ba9207631a2390ccd302d632822cac5951a82102c69d47199a8a353c2988d4a8de731943798485090e3382379cd39091633922a9c13923ad075e02380eb03ad04de06781a2812b0f1c23c408f8c92151c2a5863508f247aa03cc0930aa601e407293b7007a02742e385cf0a8e15242a58d471a82109c29983b7017e15cc69d840b011e0e0460e83c91942353401583e9087646fc3b7408f827a3e2c07285bf011e057c0ac818f213d01e69db803d0a8e15242a583c507020f8c1fa81370ae6351c6508d3b005601e405d816f027a0eb468e8f8b0566342c09a81f30dd21bcc04a41378a8e152c1e28381013a10fc22093b70c7a171c2e786490a9204dc215455381ca024c31e85c70b9e19242a98c610102012c82a8c512242057c21085951f86220c443851318e9154e04993b70a8e16fc2a4854b0e320f14908838103d226a42b9895d085a18f42e385470b7e152431a853b1a2e1b0c63a902509d21c845de8bbb177217642f885850aa6185a390c40f1a7904de3f684a5026e1c7e0c581a28e33173c04993b7013a171c2df8549084e0ffc2b9859505461c5c296852f1a7d1c5e5b084e7176d0a8e324863d0a92024c2b984a105451656206840f1a6d0a8e2a580930a8e0e141518b5f09fa12f45e042a38b7e139c2748b5d16ca144c8aa8c74837f13a45af4093837e0a8c04941bf812606fc31a864908ea16fc2e783fb097a411a163c2c710310ae62a3854917bd08be27484dd09ce2e1a060c4f309ea2e02049c09319ea03040b38c9a81b3303c27a8c188183030487c8cca8127173c3248d310182332c31e85c701ca06bc0498c9b18c20204023804b20aa31440af8cdf08563f0c06c8ba91149024e0608ccb035e024c11785cf0b7e100465d8d310b8e34b421393bf0a5e10345b0422f81ae0304665822f027e06aa117c0c11996192431a8475230907a609e9228835f011464240df896e4cbc25d40c1818205ac64d80cf0b9e16fc0df81ae8183030468881e902d6326c06780c11a2204c42a4854d034a05c40c78193032a33d466f8cbb1a62037c06c81130e1206ac37d807103c2428c68741e986ae3482060c5490a9a03049e28d0e83af15342a5803318d906fe29d8d34835f0fec0b2816b19ea442c64d40d9890215242a58487091634bc9b58d2a8183030406a80d90586337c09c81bf034103660d791971a6634d434780d8837f064c0c88d2127a232ea0d7c1af1a66151c2a48af7279e2bca0d7c0d50182092c1038286818334d4060813501b34d5c69740c1a32e34cc06081bf01b207b40208547035e08bc11890fd1a3612f464d82a100561b6c7fe871f0e6e075c16d8587061e2bd20d7c0411a0e34a40d79080837f06fc1618cdf01c643aa06cc1ed0a8e15241d38d350b2a337c1618f9b0b2a337c02a8053074e34cc69193c7075e036429a8d2b0896101420d8d3119760604052800f0df106fe15c81bf0586337c6658d07055204c46718041018207a42cac5470a920e9c2ca8f9b1a6516561d393c7075e4ee469542b98c9618d411782b921f906fe665813119c607b40e880411a0e06bc15481d50e421c7c38c8735037e0b6c06091970db6165469942a38a7234d2060c1ed0172030468381af0e2e3444151871f27aa075466f82bf0272328c6904717817a0d5c0628cbb1a4234b469a81950a760692151c7170182341c80c8cbb01760a8c64d50eb85860afc66f8d210272064c08f42a3846a43ac1518d1aa0331c5c0608d07035e02e42e8864b008a12f487590dd05420a8c6658d1b027a321417dc3190342065417d40c1a03234440608359193608e468d50198c9618d4117823121fa346c64d82b906a6030c05d8d351a4234b465d813d0a76065480c53d583da0b0c0ea53d3865226029e8c5490a9a092c12981e51a1d3d867b08fdca79f161c2c28afa98eb12f43688c749f8318647e09248a79b13a45744c758a8e15242cd8c74a78b07fc0f048d9a78a01242e385d1068623649e2c64b27894f2e064921a990b00d42a6854b010e03940144c7985d20c624b3c14512cd31d66a88c750a8e152457d8c7919094f2623c9210a78f0ed41dd8d2e837f341c0df8d0ea78b4f049324acd959a0b4460653c38a561b529e0c15502ae3f2a39dc2070e754efe64d83e91a594ef636e904e8eb71d6c1c753bb87ea0e029dcc5490a9612641d053b788e24ed28bec1390341154e3df87990c9218d432d917d0aa531d62a48c74a76b0f1c9084c7598ea16442c28c8898eb151c2a48c7518f94ece31e86490a7212829bcc0c903414bb62e786490a8e16fc2a58635078a0f1c1ff8479070949869308a789f9f115c7e75261a6022fd20aec3cb02b948d627a8bf309de2fba8fdd30114f147762de9234a28f16f48ee50cb887e108a800ce0d081e3ca27d6cf3d1e66) (q (ReplayFast.packedGroup 6 0x175c05991a91d1a001c265836707a200ec3fc888f009a0e541d281db095a216c01488e3066a219c1f6c155053a49921cac03d0082010c1ca92fb11b6238c2fd856e809b1fe41b3803b20be0e742bd81d903b601dc0a090f2800f00f46f480411cd6132c003804d19d2339c30a8e831d1e0efc20d844908960f8c29585351d0e15e413182690bae3e441f684811cfa118c3c145798836167c05a857907ba02242eb46f3808239ac01e8de904be07fc97845a1883611222cfc0cd077e106c8d3839e8b2b00ac01e8a728a9b3e7486381dc8a7f0cbc19089aa88f7439c33591c888db1a6c34f8318884b11b4239864e85f712ac0ebc42d0a7906be02c836f0c6a192423a84bd020748d45f9920e81eb0bcc0af409586be0e3a049c7250221023e1d78ffc80f30edc21d8781096d016604980f500b2040c064863d0b8e06840ca86cb097a1b4202cc09300b203d40478079035e075c0d580951952171c32485470c6a14ec29c8cbf198211e466192a108ca42b465e93b30a7d075e324863500e605049e440798a924edc66080790fda32f417d8485198501e60d7813d276e1524212857300f2075c29d919b0e3e1652212c63d0c92128217dccc5035e04f42e385cf0a8e15243f68cbd035614ec65f8425198644a45a284090b0e2eaa15cc4fb26a506be2a3854b00de1c5a047c0f500b2024c2a3854b079247ac1c08461035e0ae4047873505f604f466081ab034214ac29d81710326063c65f8079195632b41db86f3070b038468642fb87921cec65a8357196d023e049805901ea06bc04782b987921cec65a854b0a8e0e042e385d10c96152431a93b70a7232a439a85a123e2080465882bb04de0aa41c282b9031e059465642b9996632dc12682bf12e906be07a80930792151c2a583810072173c2df80c9057206bc17d81410a720ffc38c81a885f7024c15c808f035f032402283c90e76151c2a5838123d600e42e785d10c9616fc2a6813d035e3ffc1ff820500fe12f4120802902020bea15cc0c901ea14ec2cf81aa81eb0164049847b01ea14f408185470a960ae41e483810e6a06aa38bc735070111ee04983c52422192407a863508f2075c66381af194a059c68140f5807218f42e385d1276e025439a871703ae14dc3908385008a06440c680f50d8611ec0568fca8e6b173c2df80d722ed1c662a6854b008a01fc38c4721995205ac649471b883615ca38bd3b7012a4ed401c85c70b9e16fc2a4854d0a960ffc38b84bf0fda1084663804500fe442438cc0f500511c5e06781410a9a152c663804500fe00a40d180f58c92192c0c8818d01e90ae66a88719057229e223fc0d703410e1608181a2812b19242a3854b0c6a0e1404a838083e3033c90d40db819e05040d040798b8e173c2a4847e80b301e4049805901b503e602e81aa81b7027401c85cf0a8e16fc2a4854b0e2e15cc08181f100c20e9c1e283c725da1da41ff80db01c60e1423091330a561bcc38d8cf719f233f420580f88e37059c64a8c9f02e634320f8c5cf0a8e16fc2a5838107fe035c0f886db8a6e416223dc7350e4107c62df85cf0a8e152c1c083ff01ae484423081030a921c5c2b98649007a027401c863508f207c402f81e70ed2036c071871b19f6325c67b8cd7075a00ac05d812f09121b6c37587030a5611ec8d5471b81ae059c64a8c9d193e05cc24483ad105a34320f8c649242218d423c85bf0b9e151c2a5838107fe035c23081030a921c5c2b98039205607c403b919b0e3601240b38c95193a327c64c84890586215238dc03d19f6325c67b8cd7075a00ac05d816f025e122467788a50566137467581f30dd5040e01c86490a8e152c039807100ba01ac0a0921102060e0238bc5cf0b8e02742ca842a81b3137406c45958ba2173c04880390c7a192432586430a8e16fc2a4854d0a9618d402583bd0fda1da41c083ff087e11042ca81a3023a3da49db90648b2b050408c4059813a024c2e385cf0a92075c02c847f884e15ca02cc07900b10a8e1518bb709d22f12081c10303e10a8e27a84dd178107c6324863506f611e409e829f020906fe0f881bf16c907c627384fd178101662e7809303ae171c04e84250b2a18f432487a100b24edc25080f903e20f8c38b847f09aa14bc1518bb68e2f34dc69c853105461c5a0f8c6490c7a12842e785c7013a10940f88d371a7220647a5922e83e307c423fcd3f090a13545d341f182f602fc8fc86fd0ee614bc8e340f98c9218f425085cf0b8e02742128cfb19ee12145d384e9097a2eca02cc0930f42075c2ca80cf007a151c2a58887078e05041c083e312ba33dc67c8cc9017e14bc1d5816d087633bc3b7876b0ee61c6c81a80591ec6470202cc02d001608d411c8ced19d607c423f80f900b125760bd8165199e333405f852f075648b48fc48878c6a18f432484a108f2221c668816519f5221e2e785c7013a10944438cf719f23324232853e910f173c2e3809d084a059426a8ccd090a2e9a3d0ccfd0f42059466947a199fa05a468e8d3b03ae35041d580bf0c7a19242ca85470a964edc2508d470a66206437e877308760f8c1c083c90f41206605f90f5237a05c40908d008f4335346a08d470a6608d468a86150d1e1e822cac1d70a9210142b985948b6f192431a847883af151c2a583c5277501e604e80930b8e173c2a480791032) (ReplayFast.packedGroup 6 0xcc0324067a6f60c32031cf1504a63b6a01bc2d515f500ce12f801500c600cc01b8067050e08fa12fc31704d109662de86a8847b083414d40cb83a6318a059c3390f8502ae2ec832d0c02401c7df8fdc814f0c14044408b82c23a72044c28d220501a60a68824809b0ce4106861c806b0b4442b4015802a0d0405540158426005401a80ab0ca619d40198037007217cc2ed804d0486461c13b82fd24921cac3f387a30c32160c2c885610652215a026c069002a00d405585ed0bce0d54034803509ee21da01ac035014e02cc045823d05aa022400a8033006e20f441a82130bda090c026884104ee032c419423d81660c5c22340b3811600540198037007223a443f821322f217b412188e104ee02cc423866f0622235443880cb86464542059c2cb10bd02ae01a80a7913e138c45f408b89f201a601a826680cb0b3c4744035806a022c03280150d66019c03480ab01661b442d280cb09ca029a065c03300723c8c1f58dce816700dc01c80b2815700dc01c80ab016719b485540ab806a022c00a8367116e322c46240a791aa16444704035806a00e423b84ab0112022c00a80a7116622dc9b2924306462192053c4e700c9022e03284e7117d01960658015006a00cc01b803900ce01a4032887d1eb2029c46940658196005401b80390156019443b8089247621fc2c188790ca617cc33a8035007211dc04584ab10e61a44391887480cb1acc0328063006a00cc01b803900ce01a47ac84770806022c216843f114e02cc33840ab8196005401a8033006e00e403380690a9e08f4053c4770806022c29a843f0b4a029c7908f44814f1acc05380aa847b19542a080150cea0c9c25584bf047a1f448af8878847b21cc00a86951e8e1dc443a823d08a6123c35c86ed058a212a065c25f01960964168884a8197097c131854f01960d9c131854f04b20054359806300ce01a42d2844d0daa00cc01c8dcf1e460f9c79f4395852a07f2065c26304be005426c832709560e5406590ed11990e56032806904c6097c26c832709a212ac32a80150cea153c03383950d221f643e887ad1e8e0e9446585a50af90e9600a900d1fba1ee4209851b06360e1c0e8801710150e562c185870afa232a193c035007211da12fc25914f221f412f84f111d1098e193826311910c9e19382638cda098a193c25910ee13c446a825f8cd2098a12cc0150d6609643698259064e0b3c12f8327006e3d641ca88c90b2223321cac25f064e00dc7ac84db06cf22dc2c888b2864f0964193425f84b2097c193ca7911d2136c45f425f806e019c0348f590b4a3b1c01a8e5d04be0aa4420866b04c5097e12c832704c619ac12f432799160052131c065006a00e4034832684b3019401a8033007201a4334918108ee11f420184570a6a134200ac01504c60962193c477229611f20c3c327030d09a61b3884505962172131c60d00ca00d401c806908ee098c361826904c618343618035007214e423b436785a20b5441843338c9a11f2134c4d108ae11f433486d684c700d401c81a98c6218fc23e4015802a096200bc0af245609d200ac2630352005c00a815e8353098c0d4826910c6213c032801720e2407c09188991006043c8ae889a84d309a4435885d20e2407c4558811066623a427088be8667022446988bf0cc20cca134c06500d241c426782d1006a00cc42984af1d6a39640b08dca8353098c133826910d6217494c88cf0352233c30686d709d621f41ec90c483532244032806300d214ac269844b15f610d4295806500c60c741b3834903510d9e01a80391e123c342338e3e84d309a41a0c2d110b109a6133935f04ce019c03484ed068216942a782688683099c276806500d214ac26984b3006a00e413485911cae11a478f42cf85a2217a134c2d110ae022442f426384c6099e42782d1113d098e12c834520d63fa418a938a809b0c54026425f90be211c16788e884b323c41688860847b21cc28988748197032c458850f1109087e1cf84a88197141428b88888167235c28e888a8157228c28e8884814f029c28985111129029e45685171101022e01a8039097e11da044c6670bc5013610985eb230d001e0448d83000e010473584cb0bda179c7fa8e8d01160efc0538e83009a21ea045c0070bce17b401e8de909964d2473e808b1d0603342d0408b8996010473580070bce3fd474685ed0112360c02683e710f502260458007007a37a40208e6b099630a420d8e830bda08f42f38e671fea3a34026808911a1029e1df83bd1d060f9c73e408b807a37a40208e6b04ce39dc12f83571cdd02262a88e7d00770ef49a44007807a37a40208e6b099633a4673800700de0334741803b04c6099c13480a7015639dc2eb91a920be3a34256804d0a0e238c1a0880c807700f46f48007018e032c03680411cd6007e0ee9117036a090a003c03d1bd2010473584cb19d2339c003801f083a06d401d81dc809b1bcc30a8e6e8077132c0208e6b007615dc7468ce9007a37a4003801f073615ec673841d0416107c3ed841b1d0607fc7378615105222a442d8687009a238c0ca91b0809b00f4020833f0c0209647cf86bc8077132c0208e6b000e33a401e8de9003e339c97b841c803f02d4010801f0112022c7c992e5073d001e01e8de9008239ac2658ce919ce098c12f826704d2087c20e8e6f1cee))) (q (q (ReplayFast.packedGroup 6 0x225602180411cd12246020803d1bc1012602481ff00ed072e43c81cb0075223e02480769117196c2d443af91163cfc1d78f2891170ee41d58f34856b080c15a4889891646ca443c203057522162ed86531f81220671985d382ca3a722e0c5c10ba60ffa43fd04f0cb640fa2fcc66b0bf23e142d14829a2f620a44d9487d87ea470a43dc3ab1e5921e602583bd00ed21de07081771a9121d635c85c70d950f5622983d490e700f46f3487181ba0452416d2f30169023e021808e8a0320b4280486b95d2219e1688c5890cb4df45df4863881647e476b809490c30664312485f83261892158c66b0562193a42ec1ed03f607dc76443d587aa4aea004c24f0011123e207848e90b7065405b48598756102424748579aba37640b08df08ab7103c2ad485590aa0fa41f28dc090ab3c741f58dc690a73eb420684091c151e1e0f981f71d7d09ce6ee8e4f1cb6103c6ee8e251c2e38a409682728117022c6d5409f83a6147c1c6809e8787166c1e1857324e51dce0a787871ee242ec7a4459f8ee6167a427c3151f8d212e10988498a8e179c2eb42ad8cd60ab2399ca7909ba258a373d0231fc1180e07290da813f027c301900b16a21ccc2dc86e6802b011400a455b8176123a152c12d01ba0a9407e42bd8756474a112c0e1076e0e14997800a81a70fd406983c5027a448466a8077004207248ca41b183620af402483c90ab6089438b91c4888f0a3417f865f088d211e87b92d28f730c7c17f87b885cf0534173484592ce24e2421c6810cfa19fc569484186620ce45584273858609ca41fc83f1ae605946ca483f82ce05ac710483da2e6066c0648076906b01241008076906703c4327909502bd20c62fb85f50be2270a416c82d0a0a142c52d482d94ca144c52e450194fa29c42808a62905327c421889c0885f1904179406580ca10bc5a1406580ca2c2c21a8b06904f3a7475888258c2a3aea40dc0af2315206640c89f5169120664d08339066a262a14fd1cb053e057a40bc131026a3952408c66b052a0c4c90b42e3841a0ce4171480d851a0bfc16f480b8b12019a3ccc57325e91956327847506de01622aad2152761120e33c8faf0f363de42b584830d2106e632a87990aaa06e415b45af8cca0a342d7480380e642d22fcc205057512ee99f8478845f0c8c7dc8f5721ad08ae2fc85f313f105761bf83810cda11e2049c3f506fd020e069822b010647fa007c22f16f20f8c27e815c801704bc25d8c2100d100260f5800f0df20284004800b01251fe61a3892685c318b417047dba51642b411d47d98d9a45542de86c28f870c7c3e147d3841a0c0c2fb82790bb63e343a087e7269e1f1e31192488f870c0c88047b986b6410c3e147b18d2e40423d5c3c501a611223c7c3c508911d163a284e911791d163c788e70f56227445e85eb26ca448c8aa886910861d1447747ab89c622f23d0c19d033e01da3c7c78f11be1e84891883e8f430b5446e478f89d222d2000c009000202fc3c0cf830145009e0f181e500ea009c1cf47658d060e342fd851107ae114c3b2841082bb08bc0608c3e802b00540ae4773802a23623b8c01527811da600a87b0888b00542224377802a0dda1ccc01507311d6600a902a8e7700545e14735802a4872392c0151ef51c8e00a8f68844700541114721802a418a1b5c01506d51c7e00a87688e3300547ef4717802a3f4a379c0151fc500a600a802880ef005403b46ed8d3e056a19fc993067e0ce454e46d38c924cf402c46b98d3a4c7a2a0c5410cc60a2c3e34111825a044203cc12f0912102c03c4671881a14bc0c0843b1e96476a0ddc02f037500e61db803888f704fc23d46618d261e3a173c67f05cd18762ec92cc8c331acc9d045e3a6022b0a2d0c6972721041e33581068a6b176429a425f8862097a2cfc69f2151030626e80c08b03172c2c0457b87b2466222ec6b326e502561d4809486db11741b645798be64dfa2b7c66b21610ade33582b6800f00fc0034561831a45d219bc33725d106ee14681ba84cb183c13245518b963dda29ac5f1200d13de2fa934489e319543e944ed8d2e4bba275c32924b11386018875889b701248ce44cb863a2baa259c015079e081c81744af83161892247c181025603742458367184500e629880388557179c336837d1eb206e40e282ab26ba113600a837d08b63f8c7e980970801111e33f924088734cb4829912a884b35f41f48e7a883f122479544139cfe102c741423b887e41cc21190831e5d08a611d822908390aee33582ba87a704fc212847a874b00cc62b84e7172d00ce27e8032872b230c27488ec86cf1bec3af80a3001a0e3a1aac12f0a5a1baa11bc09b046e020a1a0c06f22390c9e33c85f5071a16242b587ab08210b3e057860f06864212162c11d09510a6e329865d17d909a64a884fb12c9099e28e852312ad098e1d883b91e2d097e1e985f5082107f6010802502bd01a6097811280cb10e42188b16807304cc243818101be30843e040358582350a019c4e916fd005600a8035006600e4413403380ca005401a881b102e0a3c0fe80330606177c32d8069211d00e613480390cdd07f60328015006a206c18e8816806b00d4032886b05a2212201ac03304d200e4181831f0cde097c0fe8289269e40543f4904f0069097e01c82690cde234c019924d10b901961ca82688067) (ReplayFast.packedGroup 6 0x270c0b3882680c70ebc052809111b203448e7806281a3034409d8ca280c7236484c83a3239a02942a98123040a0f8c1d7813b008e024436386c920d6116c318864115563df42de928d18521aa40b883c709a2133c8db852b20b6080c443823500c50ebe8e6812311b2426410280a5116a22aa091c0a50122033c09d8bdd02450e561e78f4e84d309a427184e912a9029604880cf028202940d042ad90a640047d640a591b202440678141055a407c84c80a5124a249c8e684cf050e0f1c94686c9031e22aa139c7651dfd06a65d184e31781029646c80911586033c0a082ad07c6407c0b89099230209cc0c786c7239e18c4320863f0352473410283a309760df489e852b072a08d411882870092221c3fc806393ea29cc1d78853017e10ec3b59035014a018c459904d116d0e5646c8273031e1b1c318863f097644f429582ad03520df41b79099239e0e8c10291cd0ce602448c08ac307c6407c0b889a1005a21cc1d7848f072a079c446812b0abe3a42247c3af1c1a3ca47428f3d1dd602f4247488d90a64a14374c0bf018a37ea1cac4ab03c647cc1bc839510a613c4446427391b20ab48c0809115860f8c80f909903360d1c8e682050402416c1d180cf028244b429584c711560a1c024823503ce0ad41d78a7313f2214c05f8273005a1ba2539ce13116637fa374c87304e610ec3b781310dd10de61bc8a72855b024446c80cf055a407c84c8927239a233488588aa855b024446c82ad1587407c0ca91cf18510ab646c9099239a22a41d18091055a4d9c067910b16c227e2455c9a102ca209a156d12d012322ac0a0927b0122236484c8205055922ae8e688d9203e426404882051e5e100c28686c30d920f1c3188641068e44f45a7819f167e0a1c4438203063245e22fcc4fd09ce2b9a2afc6151ce1156e3188c5c88d746940d0445b96921b1a048d1cd0282024446c9099034249ec1a08b3e8123024446c901f119a426449382ada39a2cfa048c8d9055a02443fc901f213247340c786c70d9218c431f81a9097644f40cf81fd0702116c7a788ab244d116e2de8b3f2186157a156c8d9012246ec46c9099239a0ab446c9099074620fc0df8f9515861024727409191b2024484c82ada39e08068e68195115102d65ae86690631024646c80b503521b1c0c788d9016a06a436185cb0b9a16f43638193203e216c19991cd21320e8c156866b08fa1aa4048845b04010ab60d486c70d860d1c2de8fa3063102d68e6814111b242641d1901f078e11ac237913d033e2de41568195016a1b1c0108641268617e485042ad8d56426434e855b1e9e17e432082ad0d85156e8508381004a048c2ad4b79a39a050446c909907462d741a3938516a21b2432091d705de05540ab85bd0d52390c100c2010ab7156c5b0c853037d2cfe59f89c296bb317418c4b51868e4e145a4c6c90c82434a2adc3af1d0a371c7298f291e7a156c70642bd88120af25a2c5371e5d2d0e82290ee867b133c91c833c86f344c4742433d878e100a100c3cf0b46423449388ab00be08040db8378813f0cf404f4b3f82d62682102c3cf124e168c1029208963b100c2f48fa707fe0f6c1c14b178bda08b42eb4aeb82d605b46c54ac382c63a8c0b78d9882c705840b18db6950317b412244e19de63cfc79a8f231d2204b406284e094ff16f49a04a7d81ae033c7974a739dd63b547428a731c19002605e800894e702f4096800894bb3a4c0b28e2693f3394c0b28eb0857f39e415f8e6c86a70d4c77049f59dfe22cc79f493b927613f449d84e712c9039e08280e711bd27c623983d2938736ac6e786151b8d26867198e5d0c2a394a4c9ce3308d23b924b6d3a31de525069239055010f056438c8086927304b449c493b928213a449d43fb8b7e173c1fd496b93a60b444c248db8d3a03c446d92ce92d329544aec2cb15912546892842692730b0c0044873807e21ca492c0751249225642e88950dd1249e1e785a3124b01c426748cda24e10f426742ad8b7a17342e382ad04850f4e46683d291e3179c93948ef8d3a15243448f85119b0abc46648ed8bda26a2060c92305a225aa007c0c1001d23a61ec92548ecb0c04187876491c70acc12148e1924a161449148df9f16237a1b2d11f238a0d9488c83dd0e69237e987831891bb25c427489628ba316fc2e8824491b70d1c0ac48d98a7244fa46bd213013523562e18f6e91a716f499243798de60de2468c8b1074a13f4467c5910b122e221d1c3c10745233609f907e91970b2c55d48c98bda0ffa462c6151b2d22de45b8a4486f319b41bc80288deb19b437a48c38b864baa45fc46b105a0e0245bca810b2229fa3dcc2790f7122d609d91d6916722c481483031f1122c663d929d18e522b632f92488ecb2a6459a8b1d0eca2cfa455c3cf1ff5164e0168031005635b2131c59304c63c9c1d48f1a90e7010c43948a988460f0444f4087810e109a453ca7514f1165e453896b0b1225a2131c3ab04c5164e2c985970b1631c2369c6350da5229e2c8896c866718e419948a3805a00c472445c58b8a4e92416c54b2091031e063807f105a4422136c0c700fe442405a834904d9224601f88908acb168c2cd82050ac9227e305842707bf108c1ef83a0912b00fc44a421b895a183410d489da3c61a2c25685730951226e0f981fb1d79226601d836321a9)) (q (ReplayFast.packedGroup 6 0x44616081108f731bcc85b80288d9f1b3c782478997b62fd42898be68af70374686444194f21104274857a8f0f0b4455447718c7e11d23b2c60f109501be03790328e3f2b6c1688c348deb4acc5cb46d396ae28042f28b008d8f2cdc2738b0a8d2b17cc99584d68c8f45644cf4629851a0bfc986461994b60b5460b45e3842a00a22e2c789257d170636f84d68b2f13a459b457f89ba13d4953457b85a22b722b2c2d115d1154657d82d115fd152e75c8dcd02c2396a29fc2d115e114364f890e689c313742798b7c898726e44208b1089270d5c789448f85a20b54504446f960a3242220c2d115dd0ffe022804b08450f6e1a3935887a71a5433e908720190ebe1948a94872b0c7c9a74391851e0a345074379872e00a2032d17100c9087e2bf821e86d719a426942518ca629b2126c46b138105e6818824d04a237e2045c08b1c6505d61b5837902ea05e46f543799bea05fc732436b9c0639e40b98ea686cb0d7c1d4839086ab05c40d2434184f208f219fc0cf25f9019603281a484bb07fc12e432b8d2e4322178c5df10fd099e28b826685db1a2c30c42c5825626d2151c12b10e108c60fb889a826f04f409b4093878a024a0fec3db26450736178836a837f00fc1aa4199839a498a09fc33b0c5102a67708e9d02fa3bc2048c32b0a7d019689680a9001e06640328737260604fc238847309821a6c62f83d30d1a1594048413f8dae11cc26084570d36416436a805b01921a2c47783af07a6124c2a5871f073e0b12054c73700ca04fc20183c708e2134a032c065260606640df84c12442130c0d5806d001e3e9c05441bf80ca4c0c22b8199067a1cdc82c806d015343340484065833206fc032905901520e6c0fe40658332416436a8065095a07f61a0823080cb4c0c36a868b25e6115c247847d20b203240fe8199037e13040c9834723720d8c1cf82310aee20fc15182ed260a0192176ca5d10ae093c716816b1b450a8e15189b309ce278a151c4f309ba26c20fed303037e1b4c2608457080614342e0833d20b21b5436b806d00b61a2c35383ff06ca090a0dfd13b037e110482c4199831a44b498181990cd2138462e41998332003c19f905883334c0c26084e105461a2c9ac909905d206648dc81fd073d0a8e15191130e6e100c00742a3a606130422b84e1054601b406b8b3f0b4a0cf400742a382e21384981818b031e130422584c308ae003c2a884030a1a09c423782a3167e0e5415688350096125c1bc82ed0a5e103440c8e028abf178c53c455b9dc20b0473844e1831e050424784e1230a3e2c22b82af0daa1a2c43a44e1891e063c0c5930308ae11f444e86d48927108c25d8492898f137427984ef16d112ee2e785c7084d123e35286d685db1a7c17687710c9d11ae235850f0a0a26fa235c9ef0a06272a22dc3d924250f3e2ea81b70e310ebe323864b07a500267478e5b1c223c4c7788ed902560b0400440658a5e28cc41487b900c906a60d484fb17390e8e78983571de10e5672d816b1b990cfe53e857a867b19b48a24331867e0cf45ac833116050cf619f8a02850b471401d8f72814b233c0524273a4ee09cc28b8513176109ce5df851d182d09be0e486f484db13d426e89ec84c70a141418076846314e49ab8737225a08c41318d9102d63872131c26302d6386430a8e2284c723146c442318462059c0b28d6e846305940b38d670c2a35d2102d12d107d080676e8f030c2a3bea0f0c4dd09e62a9a0dfc0d72369048e0b28aea81a3156c5e340a597222e32031c0a500c623648e7813f2132473410093791151029606888d9014a048c031813f08d5048e80f88cc81a3048c03181f111b2018c2388123239a44b429580a508c242641ca83a3095605c45618231231208d49b387f901a20f8c94686c30d92454c0c78263055a29cc13980bf08761dbc3b58755206a028c87a800d06e23aa2068c0d10247018c05280d511b242641ca813f0342018c46c901f08e2473423980a521320e8c09f81bf1f16063c0c686c90b7a1aa483b909f024506fe06a9099035646249b3840311a23aec46881671b9d048e2018855055a2a8c4d68b0716c649345b240a591b2018c09f80a52472426449382052222209c0df83e3099e0f1c49283a30d66042c396928d0b8a19ac98a90bf2552008c36481e1063609b413790fb055a048c27d81a8840b06fc031813f014a0cf20dfc0a5234a018c09f8c6f00c604fc05288d9247246140df9046814b029410281f100c50816031847308e2236484c8205079e23c42cd4205a39a029403188d92306407c614847308e2118484c83a30d6603441f1918120b64a34364831b068e063c4138123855a048c1028f291d0a3cf44448f1c840b08147a285291c25081630a81691dbd048e17e8b5d0566081445881230bb613a43a689be840b1e1c270412391621854274896d177103468e688d9203e30a484c83a3225a4d9c09140a5a39a236484c8063027e029486084c708e611c447881a121320d044e180c9024205bc0b388271f16056c84f82e91e0e4c442cb40a591b202942de86c9031e03420dfd0991f4e166c04840d191b202948e690990122179c2cd40a5814a018c068847114fe236484c84730d520e8c8e6818d02470ab40df40d191b21b240c780a591b24264031847108e602948e68090814b0f3c939859a8123) (ReplayFast.packedGroup 6 0x17c42c4856d0ad607441c380168e9b0c242ed804d229a1f7c7a385f30cfe0c8c7dc47278cea029a13ac0af1112084c221827508460744971471189d22fc462a938d09fa31247f78b828dcb27ac57286e118991aee1808691a1ee1c4435d4677a35a29b2309d2d914051686518883b14da3d6484981c50fb9165e33f8b5f1eca26b2248c99505a22802203c2d1132d0a6e3a0839480830a6c0208925080e2f3c6178c5311661e4480a84cb15f910ce18092d8880f101c1a484ad092205c42d0859708664cd43d48fd511663bb2219cc4f08662be22d0cbd305a22af22cbc8e718ae08446434407880e12469d58c32880f05c4248840713da2724417821113f5101e18f8406892312b418d8407132a27b44e48433918a132a203c301041a101c1688ae705ca2af2203cbd318ae0b96229814d0b2d0756229814d0a224342020c29b05ca25b44d085db061207541a484ad0c2646b43f387df0f5a3dc421985f5080e15b416880410921101e60984cb15a5075618485a11062101c3098677103e20840ea89da8cef176c8d687e70f46194c18f827922024a8c609461389d2305a2d0c6050d121f2427489d8892321440ea443385a22ad2203c831176226f44678bac85cb0b941c4c4e906572cf41688a9485cb14fc14d83090922407c84c843315f60cac33c8653217a0e2414782e5080d10ce80f81710b4242642ed806306121d14219831d09d214f44f5842d0e99124624885ad95f613a42d4c2d115c513de3708ae289230c2403184f70ca649243f387ad0b420d2425685a9266a0b4424845a989d24df22d0c3090ca649243ef8f710fce1e8c2ed85a10c2616b496c85a91305184e184865324921fa43a787e70f5a13a499a89e7063e4ba22d6c9bf1776162494445a18c0a1a2416884e90f92262227bc6b302e213dc1a492f3095a18c431f8745086616842748c4d0b5a4e2c6228bed20f60e9227bc17109ee1d142d084e9189a27ac37084328b4313a45df44f78c0a1a2427487c913d512462748ae088672b9455d821115ed105627489ea880f1b844f4438989d2312a195c4e9177907ae56389d10dc22ffa0eac5430d26176c32985890cee492444287e70fca1eb43d1879b0ada15ac30b869103d60e2421b8407026a1b942dd8727041a083c16881d484230e342fd86830a86114c28883d711661e343c587670f5a1ddc20a841109ee1f3424684910c2610cc2c690690b420cac37c82110141192e325853c8b5b196c9c785ad0f51192e0cf878e85370a6c3258c1b09d230da325c955183240945d985ff166a2b6419a86810c961af24d0c4e9182925b62748b2e92ab13a4493d3a9182d0a6e14d892717ae2d6c62d88b30f22405496d46e39ee20c7c31586e2927313a45a0492789d221aa478cbd505a22afa14dc29b11e224965ab82d1153d23c6180902521ee4b4c953429b85360c1c2ed85f311c61fbc36e830f09d246b459e48e3a0963f2458a430789d22cea14dc30706460c2433f84e9053618bc4714307860e0c8c184867f09d223bc57d8bbd0a3a4e7462184fd1eb62df2477c5db0be61cac32d8653188a3d6c1d24307861219fc18384e906460e44507865f22d5238e27d8bea91bf059471d48c5a03a22ce28888d89137177488246878612176c7dd804d0fde1b748a6465988a60534288865911b10c1e34382d1051e0c24275833509d2169c3ef830714d90b96229814d0a220b923eec5ed08990b9617288d88fa7197432d8b248f930c7c3e9462985a22b422cbc511256d15161688a788a7f14fc53c912314e914fe3ee853f0a8a0d1c2cb909f0c51165e2cb8a790a7e15141a388c50f92427c44d47c991be0c322cbc53f0a8a0d1c99045458a7e15145a38aef2636165c4f98349118a30fc0a688b30f224054265459794f231ac22893af18cd151629f859706924c6c3ee88c514f24c8447144558a8a11543e448e38bb6194c35188df8fce1eb446f4597a636165c3ee8a790ca6176c35187df1ee223ba46fc4e911bd22ce45988e291df13a44f18fa115b922ce4598c1e91c7307c61f92a51789116622c90b6916f02fc91690f48b3f0f642cf46c789ce2daa29fc6c70a7e0c5457646c78a7e1b1c3c4d09f031e4aa23c3cf011cea121c78246c7916e13a4314caef059629ea29fc53f0c5247ec59146298a7e498429f91fb17b62f9c3c48301108d113e22786288a7f14fc2208fab0d8d14fe29f844111c61e1c18b915a8f0f29e41688add09ce1e1a471ca7905a2238a32cc28d0cb20b92471cadd15a22a5c50885b1829a16c437741b98b2206e2172c69905c9237e6078c39266a2eda46cc14d2549214e42993a68c973d5c265463d8c7a192a241c4830fc9233e13c88cd8b12221229fc53f14f10b8e19c932905c5231636b91ce916730fc2888bc48fbb22cc6354665863e1f72314c6650c5122de53282cb15b922d618a90e4911302bc44448b389d230ea44dc4e914c907660ec8e94911b0c545c946bb8646455c35d48898c1e098c863487f81f6268243acf6d25a521ce2458ef890e302f449c485782d6369a42ace9f1c6a05846d6485397be29e2425c8e311bd210661d84e7170920a616a82cb125117469ad84cc85631744158823e904f00b40158d688c9718d432586490ca909be01d826f10f103c62a3866d01e120667008ea502e639da1e4c3c91069))))) (q (q (q (ReplayFast.packedGroup 6 0x282c139c2d51591083e4e78bd915821b845f441998d9a426480f86ab0602066416889c706822f2a0ccca0905aa2aea0a5c64b08e9010600d80412246052c0cc927f17c9066619c81988297052c171820f09c61862107c5ff041d052e0a5825f09c6069a12fca3b149602862ff80a0834f29b41688a0e8297052c0d384e304e619fc191825f249509ce16a8bbe834f0a341738bea8297052c38f8301034d066652c8c0d17e22e9418283ce829717cc0cc814b01421862107c0a117b1052e13984e30296083c53642738a3a19fc2f9838b11661b7c3fa827287172fb416a8a4a83330b8c180819885c72e6c2718ba684e70c8c35e425f889e1fba122c54307a5083e18283230b5d010600d80410aa2448c57d8675041e17fc1918fb90fde3f5416a8a6b1166297a107cbbd175e290c19185b08083006c020912326960bf438f81a791e221ac0d382d10cf2196450c41a791661e4480a84cb1605010600d9123008102860a683d70a2e1aea020c01b0a7e01040b885f326960bf405081a7041e11449d4420f982e09cc0a682e2834f2e9c5d88a3d029a0132050d34b05fa066428e8fc90fde3f5446c80a102970b440a4c2d5141d028628e8fc90fde3f5446c8f550fe61e8c3f8867f26960bf42f9846104961a6453688c1117a0c8c146822f0b4e20340a581490b72083c0508b7f034e311482d8f5906fa160c11c927d0c2d069e45e88c114da1a8433184550db21e4c27f40a19f921fcc3d187670a3a19fc218825f1fe6069c1c5827f0dee02820ccc5f303324df40eac875209506661398847177d02ce2738b74814f19d43408ad6808302cc02080a7048a066427189e8833326ec4e789cd11661b7c3fa91432495029e02080b3014e30240cc81d5262a0ce627182e5a50229c20eac19918120c0421084df25024d32053c041016618041068afb0cea029c0ea84e305c907569188bea83334a646044041816615e402081d5033209164f784e313ad0666180819883ab0754180833908860f8418f936105aa19ac1224443841a1a645d28be507ae22cc3c68791148240545fe918f05fa4b6219ccbf118b24d8416a866b14e107561808339041a441c97440b381660c0457d844317a227fc6188c5507ae0752221c3010cea110c4e289e90bfe11461eb8517029a1a42221c20d0c02029c91882e5a24629aa0eac31f03a902ce020915b05fa02cc17289cb13c2280c4f786790cb2448c4bf42e5a2b60bf41f082d5063e448c122c20d048a29c41728a6287c308341398bd5186a316496f831f08a64ada059d15b05fa02cc0ccc3e122460662171c3d70d210666191918d0fde3f5416a897925a625ea059d15b05fa0f8c2bc820d06721adc3e880b30cea0b8c0539103029a188c33a91230b42497453340b3a2460662020c30100820c1c05989b909ce27ba059d123016510861068b6717062ddc0a6845307ae144433243cf8cf21962020c579079e0f848918675008210840a6842b85aa25ea210c22f09ce25ea020c041135d0f8613989c713ba27ac87b88d8879f0ce41069123033219d417180a7029a28fc44d8a3083330ce413993931ece1fbc0a68f55235e29b2059c1990bba091421880b2848b0b54523419985aa28e2059c6e30f764be2026c675045d01062cb8fc90fde3f547aa88b3136202cc518401b809a249402680410a7e11bc359801b203e4a3c0cc929917de139c5b84199a03e14ec979863f0c620d2425680af084622a43f68474803714fc237804d00360c0422e84510dea49b200dc04d008211bc29f860b08b64b140cc83010e22018c0cf801b088614ec8e78bc7032a063c318863f22820f8423a809b0fda451c215922b238a09141c9cdb704bb059c751424586320acc8448242803706740cf845b0c160ffc00d8195031a47548d886310c8218fc8a084750fda10841228dad02ce3a7a122c5d50b860c64159884b02023df41e7401b87fe182c34e842723ba108c44f84bb0baa4a443f68075224e078c12283190036070c38c41998c16116c34e854921321a2464684ad033e14ec0ca842723ba108c94883930f42097446a83190332230a12ec25d040e4b0a388cc5309ce2e5237ac2d114022bec1a08c8688a3302c4ea8acb18061144603445d88ba4dda369cdbf02d63912237c53f00820134237467b916231da237c46f251e4a9c27386f485cf0c8c173446f88de4a9c248820d029a1804369867b2461013629f8041009a1c4422dc60b087e4b04839845b0fda06542564711806613f427482d1154d0c1e5cc84e718b10a5e2748a94809b013449c804d008214fc14b84fb15990a5e14b928f09fa13a45c14297852e13a44f7429788c21c42026c0410a7e01341838297251e13ae274844789fa2df214bc9a10cfe0c2414b8623220613a44f4429786121f1485e404d808214fc223804d052e13ec58f42978cfe13ac2b58fbb0fe61fbc3d186dd052e0c3c92442978cba197c3e98a1f13360a5c5da456b865a4f4a026c447009a1d34275d28f208d111e223896d09d61fbc36e830f0ad513ae33f85f31f76412c1d744478612013433f84e9064618bc477844704a10136184804d0fbe13ac2748ace809b176c184804d229a13a427e928f16e5191e33a867f166515b632e8653165107460e89159133915ae82784e909fa2ce47f78b0883a319fc8258646802f) (q (ReplayFast.packedGroup 6 0x460426e84ef071502d605a91ba85c713742778a4a859f13742778bec83a314fc00d81d1068e1b348e740d98a560362155c4f509ba29ba145c4f309ba2e0a13ac4dd14b509461be8f59047223a2117cef11db238444388e8e843b114c34a41eb90ae38c20ead293062a063c5c9863925fd074600d80cb068e427c0cc41b989ce26da0ccd26f09d202ca068c5430bfa1ec2065c0670f12006a053c0250e59019e93792790a7e006c03384e9014d02ce17181a6814f0c3c0538a6b0bb603443f786dd0ced029e187865f0166029c0f5862f182902ce01b867f0cbe0c3c2ed85f3061a18bc3f3831b0f46032c10e83ed1f660b3c307827709b6186c2168ff10e32076c05940d1a4ce283a065c32d06522622059c8430be6176c94780af03321f9c3d687a30c3610b41ef807304ea032a033c01b01660d1c84f926f0166006c1a3909f003602cc0338fe9068e13a449382fd095a06e40e88693147e2efc5dd8ab70cbe0c342f885890516120a033c53f003602cc2748927068e427c1a384ad01a2019c3fc82fd0372074681e865324921f9c3d6933501970b8c5344067868e12b4359830f0196019c0dcc03714d5019e2ed80670fce1a8c186825080cf1eb43d181b9266a279c534929900ce496c5f4858320b631020dcca6d13d6313494c80670a6a2fb42c1905b1889032e1a384ad03321f9c3d687a303722b8c4f480cb189506e60dc81d1266a4da44f341d1a6d227aa0dccb7f266a2dea068c4ad147e26fc5df8bbb10162ef2059c01b016607440ea40b381a202cc368801b03aa08bc61b8bd70a220f5c6478453052a0c4483e92a918fe050c2ec84d7192206e43c5422fa04a08bc61789df065a0c4483e8f05184e494c619422f88a619fc11783d7213e4aa418d81430b8908be4e48bcf065a0c4483e8f051792494c5e941d5a4de034627480b38da2006c059927103a249c462d902518b627b41968c53062241f47828c4724a6315a059c0b301a107461a1909e81a3219c9e640b380361b4405980d1061e427c188907d06363c14117851d0fde4ef460840d1861e427c83e831b06860342059c2e50da2075417d831b061e08bc3f786dd209e07443f8872f0166296c4528acf1822197c27d828b05562f62059c30f045e1fbc36e851d05ce02cc53542e7861e0b9c117c5ff1f9208bc7dc42fb8c320754187851d05f6283c1948f1285f73f24173c7ef0dba22b41658ae285c70b5481e41d5861e28fc5d38bbd0cfe197c0ea422f8d022b3a0f5c329159d03465d389bf177218042ef865b01a107563178329156d074627e8b7f05aa28c20ccc447061a13f451840d18cfe1caa059c5f30bb60c348b48a6c803714fc00d80b301561b343558a07153a0b2c51440ab8166010400d853f0bd603443558fa305ce02ac2718b2c8157066405540d1865603440ccd28f2246139c17140d181562d645aa89ab253217dc13c8b2d06724a2c7f7836f0f3a2d32055c0ab2246138c06840aba24602ac57d82d5144d02ae9a591230c8e17ac25e869b0be607443f987a509ce0b8c1ec928b13523fbc1b78b170c0e2a64055912b01ff0b5451240ab934e02ac5a540d196520b5450f40b38a7e010400d80b30d9a0342059c0b30e3e006c07f84e3016614fc020801b01fe066489181d5251e4a2c1b782d5151229644bf8fef0bee09e43ce8a8483ab0b442738ab0833303fc18085eb08a631d434c869b181a4d2c8918a8d051a0c1c94783d913523fbc3098b1718fa1cfc303866325923222059c01b01fe138c29f801b008202cc07f814d03aa07ac9479123045e4e6c0cc422fa24617ac4d483d9251e12f433a80ff029a1a6c9a58301162e4e1c2f7822f12f107ae07f81d505a203fc8918ad50cea05342f9822f09ce28ba059c53f003602cc02041d58602144c42340b381fe17ac25e814d0d362bec2f9912301660f644d481d517c629849a5822f162e19f43038c2a816702cc0a6867f09ce08bc51b41d78b522bea0ccca4924d208ba0a5cda102ce3a6207fd123207a0b4489181488083006c29f804101fe1b3480f90991532052c0cc8b191662269454d85fb071a0f5c288868308a6074c63187af202e1dec20882fb0919066659d814b8d9a426454c8063029606642718b1f16262ca428883d703ae0c9a0ccd09915322c545978b3d0cae2c820a5c6cd0cd21f648c0863f029503fe02080ff0332138c59481c585a22a4a0ccc041065503fe02080ff15f60b4454d40ff803601040cc830503d6456c1e7801b22b6010407f8b3305aa0c5c51040ff8082145c00d86970a7e114c07f915b062e281a07fc6470bea1ad43f7886f22b617a418b8a2907a62d2c7ac837d0472071422284010e2e113407f833c87a7150454e43cf96b20b5418b8a2c8673139c58841eb89ce07ac5874305833217d45a08b2f167a238c3f983051612456c18b82d514450c163d1861d1672463c18b82e7952a0b2c51142e395220b2c50d41eb85a22a420cccb1b162a139c583915b05aa0c5c50e4041803614fc02086cd203e4d9c0cc82e303d6138c366909913d2305427b8c4a83d742640f58be085c706645cf84e310c9083e1688ab883331b3484c901f02e2066410784e305c60b443728c1685c72b945708657159d083e10786ab029a0b8c17383050f4e273440e8210860b1d141088be285cf294416a8c0085c7) (ReplayFast.packedGroup 6 0x448423a40658946012c1114027864a3b7a004c01f00ce05c400492fb213240249ac83db0326065418c8026801300240c7801f24f2229c0598505074500260048067063211b43f1801f04123bc475c84931a9e12040b88193032a0d0c747822f025a03840ee81e3222e044c0d6868d1d8a1c2c032871d21ba396a004c7e301f2007c0338171064e0814196818b031e4d8c0c6815702aa45fc852854d0c8209ac1e78008865b0c9c10287e3003e05c417b899921ca07740c98195041208ba193c2090d9d0c960c78324804f081473a8dff1dbe3c1443880cd1d9a103c0138ef8864b0d5c77a426584ca3baa142c4190c2108a631b86450c7e192422b92dc80130024114817982f23b8476582531bf509967748dfb1dca218c74e42238f7a088a032c0650a1a3fb2126c4570caa11d499b84a2845702cc26e88a684530934235910c844f0dac85c41c1812e070419e4223894a0dac3268222843f15fc2204209816649e428288a6829719d4340832c8047087c1988325080d007e00f806706661f5c54180230daa115c29c836b064e128a011c01f0daa11b403383331506115c09e87d7003e14e40cf82fb06d6128c23a863d0d1a1b441de88790ae61a9c011819526ca0d34132905104260a0c99887b30509008e00f83330fae019c54186d10d4e14e425182fb0d1a115c1b584750ae611b431e9363033610741138333150611b429c863d003e1f5c03386d10d4e128c17d868d08ae0dac23a857326c6066c20e820b027a041401180af03ca067c43c83870ce64d94114822d041226a42c183d3029649e41158fcd153248c419c43d38662087c2b284e709850f3e014872127110de61ff837908450ed629881088667007c19986d48717063c0c580f509490dae318863709490cf638b92128673279c13c8c4a8667007c03386d11f9e09d605984e303c3078413a432d8cfa2bda0e0c04b221e0ef41b188790ae60e0c1bb859903810b8e17180b286570cac56084e915950cae27d926c864f1b4423a918f246e00ea0e0c1c1240d0b9e4ca84e9131103d6326845f01e90b8e066851724f10336173848f1195031e06680c6859f0b8c1678f39076a3c6218bc43b05c70edc1714307a44e254217dcff900c9031e20d80c685c70ec41dc8f1e859f0ecc1dd8f1a851700b40188e4c82c3385472f81611af509ce25e8306843f0c8c2b542158ae21842102c30b051506ce27180b282330b444c840f5810203d2084c3b70dd5040e25f8fea80cb41b408490e70231007e033868b0d3a007c8f1860b031e06540c9810303661b3407c827300ca4c0c25184a50c92081417d84171e6e175c10a8722840b415c2639355149901961398457094a167403283168367040c033801f23c6064c10f410380ce007c8f18193032a040c10281b284e717a417d91dc840b1b3434584570cd2129439b91dd20ae0c147a840c7877e112a00fc01f04e61b3406382e3114d031e13986cd2272019c0638193031e0d1c00f868b0d3a115c33491b9105a12941cf81410a9241fc23e8205059e01945358a430a0629da167c66922b6463c45f4273818e064c00f8067043f1a2c3598259059d031e00f80670d1612b4365821f0d9a1f8c89c827315064c0c989818b0eb2031c797883f01660b9c28193550d8d09ce10f80670d9a1f8c89c868b0d96171c2de869d08ae19a4139832703161d64063859d099a3cbc182c06506090c9e34e868b0d96171c334827308ae227423e421f80ce12b400f86b3043e0b3e9c58a5709d2292a10fc68b04b21f5c36b85390659007e00f81b38166138c0f0401f83660d1c0c7819302061b3489c87e300ce4bec89a86c10d161a7422b866923721294416912d073e15247c28273059e1a9c0328333003e087c88a90cd1eb20c162708840859f0c2c16783048207019c34586b304b2040c94c81e084b33fe436b41b383660c9c3668259031622d2167c0b305aa0b2c53c85031575096603384ad22721a2c989814126ca134a0d9c0670d161b2c2e385cd0b7a4bec34e83270d9a44d43f1913904b21a94195818b023a031c12181b30c9e115c16a82cf14f10cae256868b26260cac1244259a272019c97d87e3226a1a2c19c818b0fae031c185825886731a2c25693130282134c1b5832b8d161b2c2e3869d08ae46e4252883302820f0441e432780ce1a2c36585cb0b7a12b4359931d0a720c9c3eb832b065b115c3cc847686574e2c16a8968864f128c9898ff91f1e411a18bca15061b0b4457d4307842e17ac46988d50bad0c167508e3b02c236ca063c0cf018e06ac09c819a85cf123c522425984b20d5c42a42e596a2006a155c6cd033109ce09e907e84b338ac6cf81611d2d07562db929b08ed019e033819903aa14fc00d86cd068e4e14364863104b10786165827283ab1374059406783aa019c0f082aa85170c041878a2a83c3075403382cb09ea137457341d583c2075405540f980b603e213aca5505a2282a0f0c1e1060a0a2a0f0c1e104ea078417284dd14d50b9629581e10a020b9426e87b70fe61e8c2f9897b1fca09e417e93471462456c17142e58f6e1fcc3d181e105ca13741a185f3141e0ca41738fb304ee4d1c51885e90b3d0b9e2958501147e10d41738f0e83c30b2c0f0830585ca17a429583150d5d0bee401922885cf035c7d442e5a7860b9405a84c685cb))) (q (ReplayFast.packedGroup 6 0x112c79380c51dce49ec0b885391e5a04d479880ad0a5600fc0708877090e044400580ab0e060b5c2ab8dc2846304f42258f27018a3b9c93d8f310a7202b4796852b032a064c7048e81035e21dc0558dc281873cc479a85391e5a12bc74084871e6a4d8c1598ec303e600bc2578e81025a00fc8c284610a56112c7938109018a030c77382351b85031629c80ad1e5a3cc413b80c5089e3ab42579363230a3a04159846104623b0c0178004889f14e40568f2d1e6214ac0b38dc303e202ac43b8e81032611361ab8f0a815707c429c852b08c24a6408590fb0d660c4425180aa889714ec0f4411982322bea1a1c34320710cde18192490fd21d3c19b41c183821f02223c04720b911161a18126879f115c33483ce88870c048594441863e2d0c1ca42e19ee2053c19082e10ee50a6e181820d0f86187c31184ed053510f61b680ca8873194c33a862e885f3d5436e87c7072910ae1a3909e87ff0abc3eb43e188a614543b9437b8cd214e462e436d80122044055404d887e013499d91810a560db421f933b0a7a13249bc814c86db074406542f3827a0bca026c04d087e0ffc25f836d08ae0f644648099012e0dec004866b22461cd41e786d086f707c40d082f38272089a026c2f3009a3fbc368928b06de0f842159365133e2674289837a88574d944d543e1a6ca26921bdc9a30872269a1bac52b03a10bce960843f0a560f6446481d1232505367f7843f07b208ec21391dd1f1e17242e683e125190246319864508f101360268091027f448c0044091860204fc026843f07b24db49608c2d06f60dd4048413f809a0b747f7852b027e26544c8898d185a0dbc00d82f10b0a0bca09fc13f085627f4502902d029a1552215c4e9027f10fc02683ff05ba3fbc29583d913da279432d8c2d1192025c1ba80090612006c335873508ae0f3c4c487c513dd02460ca84ad23c60e82026c8ed23264b0409f82dd1fde30b41b7804d120e28144f789f713fe448c501897f012244ac3cf86ee809b0134210c9ed224610ac4f5404d829a2a1c48089050be6448c481804d11e504fe274843f07b204fc9609193119104fe4f788fd1fde279432d85df13d217cc09f42198432178a1b3c0bf08160d9a20cc5190a362f52142c967050a2d0215fd0cb20ea41ca133c94d057e253413385130a36251a19dc419128a14444a7422384460cec9c08934875f0c8c1d7441d93120b444f544198a2a14645cd441780da080c9cc4103828e040a208ceab1cc6122475943fb93da09e462943ef979e09e44e443ed88ae4bd215fc267057d016602c8b1687c3016444c43df80b2236a0d8c0590361020e02c808287b7016494d423780b208da1e9c05923dd0f3e02c86b88773016423d43a380b22f321c9c0591f79023602c808c8717016479d438780b247221bcc05909390d0e02c9066867b01647a1433980b2435219ac05910550cce02c83ee839b01640e640e980b203a2196c0590fa90c9e02c85d6864b0164327430d828e146c1978ea4860b0c3428342f7938e0b444c142f3a13a4a3c4c742eb85a224b2171d2c715f50886316822085834eb44b142bf974e14844a44087a48e021a142c147108909d69c58c0684df4e2c564422fa716302a111c935066a24a210ec513043906fe137910e835f0fa40d74005890e06fa000c005000108863418778835f030c3384079817e01e2052d181163901660d780a500b20dbc2e785bf0c6a08847a8912d227e10041824221835e1cdc052805906de0fec00741af835e0296052805906de0fec29d85370441029602c822f0a7214dc11180a4845f12f411740a5a64e15242a380a517164f3c5c74229897e411a110c6430c7a01641108228845f190c31e904684534c9c2a3854917ee151c2a4909684470f946a2422188c6352a0f7c50b0a1e220a0eec46701f9070686f82c482af0b0415f412391a608fc46a8fb1039d046e414890905a2244a081c14d126903d676782c31cf1039e78085331dfd03560918d6902ce386a056c3b9076e21ea047c06d00e22db2033c935029a258a032c4dd09ea2592013c1ef011d007e2f489a88013007c00485eb1f4609d2004c067003e03541ed8065004e1f5c08e80470012062c0c88193261e088432080e7046a0bac05682e30a9502b605683790a6e1c8a073c0d5004e064c0c590e481ab007c013818b06321f5c104406580ce0024013811b1f31009e033802700ca08aa013c00901aa007c033813d0356039c06a813d03564d8c033801f004e08140ee8222804f085c17b82f9087a0a74082400980ce0024013831901ea009c033801f00120194073c31907b611b40ce8a8304520bec07384bf0c62190434683430a7a128c23a824d20c20a1421f8fb1007503d63eb818b03264c3c081827480cb019425f827480cb019c1138274804f007c01387d703160822013c009003e009c07a806526c60556117816f02da35da032c067003e082454184bf042e019207ac067033e067400f81dd042e0c9425f87370412063c0c6815702aa479c8bf82f301ea0de431c864118a207042544209841205a40b68e24864b085c032818f085e0e2a013c01f040a009c111822f9b6e05ac71e4223803e4d8c1c94027840a007c0138067003e00240ce81dd040a082675181651c79078e1fa910e83bb2a0c11482fb020a12fc318801d0a7a) (q (ReplayFast.packedGroup 6 0x121c097803f012600e404681ab236e46140f480b91b561184775802b0769037e0218e7102e2003406f8eeb001a07a40b440df890e14c4112408d80ae063c0218e71090e04bc0b8800d0072156c08b870d0f0a07a474580de8073063c770818d1bf6010c73884870956024c0068e3301ba00e477580d7011a01dc44784471d9609ac129882281d7010c738812d02e2044c2458ef081c705c49018ee908123bc2054c00d2321024e00687e2811b38cc1d383cb078a0efc7778ee51dd204cc1af840f090a0e3c3ae870103ba022e15080088087003409c80870356010c0c580cf0115021e00681a48087010c1ff8edf10be0d4a021cd19095e3a740718139001a1f5c33590af230606ac0f4817103220de477880cf1dd637ec77482ad1b5614bc1f483ab116d0036021800d026a3bba02ac2f5075e21aa006c0f31d3a010c028800d1ce214ac29b8eeb1de201540b881911bf614a420690f50d661bf43a39203090210f202ac0f31d3a3bc426a85371dd6010c02a8129001a39c429580870152023424084bf09323ba4204852512921e5411d875123c2479495e8ee4811b010c094800d024a39c2043c043001a39c4076808d0242021a046c043001a39c468c84bf09361254192866b1eea021e0988e3280870434777800d1ce2057c25f8043031643ec4404043821a3bbc29b8eeb1de20034738815f09323ba420483ab00861314023852b011a135474e84af010e38cc721802d0dd2028c94281e723e6024a046c10d1dde0034738808d226e3a72043c0eb008e108c0648197010d02360868eef0a6e3bac778800d1ce2057c24c8ee908120eac26284bf090204ec0d4920312921e5411d875123c202320d4c143001a39c40868eef02be125424d84bf1a3202a407683250cd63dd40b4415f801a39c42a98e9d02be05a60b28e3282bf00348c18e70821b0034738810d1c66460c255853d001a39c40868e33095e3a7477884d502d2059c31287d721f63b7c6d581930cd6115c770935908ea0fd43558311074a0ebc2b24153879a20d2086c1651d3a03ce00680111ce1028e1f183e9021902368f2837f1dc901fe00d80cb0f960022008c0eb031642ba006c0110a7a0234719813d001a3a740088eeb0a563bc40b38dab019e028c77483c10ed2054c079848102be01fc8ea415f9d3a37ec29486b3087a068203fc3c11f2201fc46b8471093d054e7758d19080a10346fd91d5067a30a40ca821303b215cc82f921281e705dc07092030f2a1e5c38387610df6044c02a8051237a10ec6fd83e323a9028e0bb80e10756102424592030f2a1e5c383876106ce044c6fd805123ea4752046c5d3001b0044775800d1dca02346fd86e9014603cc719815f1de214f442c8ee9212212fc0d48fa7215903ce0068ee5002203ca051c011001a3b940518e3301e7444c29e40a3802202346fd80a3001a3b9468c816b1b56033c8f3823107e20fe42138ef1219614f42e68181077a0d8c43c8339090212fc0e090ad03920aa475f408d831a032490d8e331a320232051c00d1dca004468c8461230a38cc2328eef078e028c0c683d30ac2390c30780f307b20ff411d40a388c246147198ef100223bac6fd86e910b23ba40068ee508c2461471984651dde0f1c00883630146120490591d8814711848c28e331de237ec0c080111dd6103429587c10e1a1d1c2718524801b0dbc0a9899302a638cc68c800d011b0f4c049400d80223bac0af808d076214ac6fd86e908761dbc3b58755206a0dc400680a303023bc20afc4051c8637ec2068ef082a73bc48c2846100223bac04683b10a56104c6fd86e9030210348e8408d87c60f9c08640118a56035c29b8ef11dde04bc243808d1dca118c1d982b310ee38cc74e83551a1a00443c183e307d604368f38daa811b023471981651d3a0e14049c16b1b5502361b683630a6e3bbc77880d7021a14ac09e8879011a104c38d91f71d3a078c34688771ff20eec85685991de5023606b8ef106aa04f41b683630a6e3bbc243810d0a5634646fd808d1d3a038426a807b00d21c1438681a102d2059c004870f0e8e3b7c6d5866b02a61494157809305ba1014126801a811b0db406b813d10f2079c1b1804b0a6e3bbc7788d19230a03949b18461070a36ac01580bb000a0eec77983f319020f2490c808d00521cd40db82b705de057a1c2c3f523cd0db677885371dde121c09780d70a563ba41d682b31c660d541b69185082611846fd8d0d096e103c008875b0ef90db606b8ef10a5614dc7778ee9075a0acc7198355021a128c2438e9d01c213541c280690e1a1d1c29389570d660db415c441381ca063486c435582e2486a159c4871a3205941598e9d030205ac6fd83d31b55078e2308eef08c63b9487d853d094646140f18e9d05cb059c6d542b388ca15ea152c4650dd503de1aa813901ee39c42558ef10a5a121c2af82270a7e2562118c1391ce20504777813d1c6637ec77884650302121c0e087c105521c1475f8701054a08e476f40c58102427c0af40c3882637a2056c465096d02ae24584851d11002e09e800b1d5a030c7cc81a51dce063c226402f85ca10f2005cf35027a002c0d580cf02ce370a005c44b1e4e04f429c80c51e623cb40568ee7026a49ec0b8800b1d021f5c0c882b31c123b0c01e80bf00f6103401781f30f01002e1188f0b027a) (ReplayFast.packedGroup 6 0x65613c832f05aa25dc5278213062a433a0afd14f123504ee5b782d1154904de181842e81f30c84147844281d717c418188cc818709e400640198032057a055c019043102a600c87a080ef00643dc40618032098a02fc0190965017600c837680b700648db404b80321c92023c0190de500a600c80288077006403b400b8016246c271891e801700644948045125619a400586cd012600ec48e83cf05aa242405480ea80770114495891f0c161a7433c84b109b2245c1ec85e922b6094449184f106de0164200400b808a24ac804918100c624748209099178e46ec470859b010e45048708f53007602ac005404589d2247a020c42b00110066061801903b21b3407c4019803203e40e681dd100e00243358045009606ac21180c30d3604ea00cc0c30d36011402581ab084607740e6805b0032017c0208801001219ac02e80f8808306ac0258045055a078c00480c3008a012c0d5842303ba0184023852b008204dc189934a808f078c03088e503ba07340cb81c9008d01860ee81cd00c206540cb84dd11750656004866b01861a6c022804b0356108c0ee813b80b6006402f805c80c3011402581ab0a3a002433580c30d36108c0ee805b0032017c023805d8a560104189923724be026c1438272808f07740e6805d00c2065c2688046818707740e681950186032c0db40c3839a06dc0ee8195008a012c0d58423001201040d4909e808f06ac0258045008e10d409d80c2839314ac022804b0356108c0ee81cd039222bc284889683bb03e4223853903b3012c0d5804508460ab444982d11099065627a81948357017402d81ab03b214dc22341d980ba016c0d081dd03b2017402d81ab001214ac8f6801a83c7073440982d10ffd07760f181dc83cf45948d641e383b2017402d805f00c200248b9909f053d07760e681b683b3076402e805b25a1076602e805b0096011c07c852b0a6e14ec251802f034106de0db8814839b017402d8f62839307bc0cb41b789d220220d4c3470081065e29f8092832b137446341699e823014799413f8b1e162c57d413b883e3c9209bd29911410496187830116ad045e16880d185960432057c13f002d02761818ac717fe27449268fa117f21d0416587ad0b6a294a00bc01705c616b400bc1250276182c08b80d1013a02bc3598137203e0d2497d801727160b445fd8be311162fb209bc60b022e03440ca809d84f20272099c3d9026d02be099827902d209dc05781958d6606541b4900903a106569c5896a815f182c80f8349260e02bc40d84ad0dae09c431892c10aba48aa0b4c13304ee19b40b48349015e206c10d8fb7052105a6099827902d21b5c1b4818b8a8a262a0b4c52b027704ec0e8413382660c6c8e786d723c60dd200bc6b3239e4e2c8d8867301a2176c08b86990c1609bc0b48017130904ce08b80d106063d7c0994169930a4b2c56241338bb60c0c3518623235a182c34e8133041621241ec83a482670b7c7b8874906b5027618185db0d3217dc106831f02661a8c30f862308820e5404e87410f4616ec97c83d11f8904ce10685f70d321f9c3ef87290f463dc412b92f90c56027421692b481a304940e886b30c161f84068916705da062c8f1813302d2115c97a803b08ea19ac937418b897e05a69ba822e82bf19ac39a832481a3034430587e10d6604ec168822e8277478c30587e10d16064c12c40d18c161f8435980d10dae4e2c09d40d1822e4bec4ca820d0c161f8457386d705da2b2c7f78433155e1d042ee80d082772be48b18aca826f17b419341338c16065495041258a564e5a090c5ed0671047e91f87750a69045e08b8389022e249200bc0171f5e1efc057811f2546082c9ca411f8a8617c42c480170f523ebc3da87bf07a23e9208bc60b068e473c98583750dad044694183a0821b3ed454580f7094e1aa4334900481ef29b407b8fd9145103de5368fd71f6a2a2c536900314aa456c17e80f7151a1b3480d40f781ee29b2079c3d701e503de3138009122503ce181814f05c20c843ef87cf24921d0c31085c081db128c1b584572672422a075c68b23621cec828834a81c731644b18bbf21361fbc7aa831522462cf49198a6c81bf0c040a292d50e7a061a054c313249e17ac84f92a920aa0732051c34309362aaa04ad0130d45024e2a28920811b04e40c98625023e0a6487140878c621dc2021c359001900e629f8136801b00340434015855e0c92006cef1008639c404980391dde05040468e9d001a37ec02280c9002a1da403b8eeb1dd20f1c2458ee5241a1d443ca80e2801b00e47778141008639c4049800d012a12042458ee90ed2035c897853e812b027404680391dde05c404a83cb078e0f041324095811a3a7401c8eef012602548f982e4812b02340218e711d3a03840b8804b1dd2103c04a870901d5025637d875f23b647e404a8dab1dd602a4772408d80723bbc0a080431ce2024c006818d1bf60234775840d01be38cc8c2911308c2028c2978ee50a7e0ec424084c1035e46cc6d58ee9009646da06fc18d1bf60234775840d0dd2063c77080391dde010c738809302e2037442c8ee900960f048f98dab23b61be43838110811b063c770818d1bf600e47778141008639c404980d70796223c03b8ecb04d6094c1634039801a00e409e80f71c6500e6006913901f2037c74e80431ce2)))) (q (q (ReplayFast.packedGroup 6 0x3bfc0098ea3230a003c02a852b0a6e46ec3c3804f00a3063c00d87f900fd013e4ad84e912ad009e0098ea300aa104c988401380aa39d400981771e09004e02a8e7501c200e477f80d700261b6c02a8e751e021e1c034401380263c0401c87371dfd004e38280131bfe009c77b83b308c6013c02a8e750a5621dc782404f8ea600e477f81671b6e475406383e303ba3be2013c0391dfe07340e4401380aa39d407080391dfe035c09e807b004e013c05d80bd1b6e3b7c02580131dee0f141fa91210076023c01090a10701004e01c8eff027a012c783870b0e3a1c1406b80551cea004c76680511df20efc01d8203037a3b02028c5690375004e01c8eff01ae04f402a8e75007e347c02481ff077e3be41af81bb0026159c0d681df04c2096c1998236804f01ec02a8e75025e1c2437d870501c200e477f80d7027a00fc8d0824b00a23b7c0258f0703ea3b04101803b078a0efc77b8ef900620d7c0dd80270026159c76681ad03bd014602a8e75025e1bec01c8eff01ae04f401f90a31d9a054c78383bb03f207d48d185951d823bdc0698db6807303946ff80511d46015473a81730072003c78284d50a5e14a43598197005e03140a691bb12750396782852f00a23a8c0078d1f02ce00bc19e8db6818b003c09e80551cea347c3968a8307724dbc0128293028621cc15c403980a23a8c0e4842d01ce003c29e803880a310b4007813d00aa3c142978051018a1e1c29e89590346032498840c580a2180c6db8f05230a015473a84711dee0ec40d784131bfd0146782852f01ca46149b1842d001e015473a853f031e063429e8dff08e23bdc1d881af018a36da007c051001e044c9b1821b2309044e0288ef7001e3c041d980551cea3a8c782811308c621da089c00f1e023c1429585310395003e08984730d5a12fc028800f039707a477f400f897e003c216912d0805044e0288ef70902015473a91851d4603840e583c107963be477f8f0502ee48343b1870d025a044a0e5cd1f0772461475180511dee120409e80551cea125c2698f051df214dc0bb835f1dfe0af420487510f2a480a028c48100aa39d40e5847122263a8c07081ef0a5614dc77f8f0502ee086424b8ef90812480c3ca87970ea21c1c3b0920502260d7402892bd07c6471a10cc1cb1a3e11c41dc41ef839611c41e392228397072c02a84a306d63c1478086ad0a5a43e46db81671d464614076839b001e0df442941cb80aa128c1de83631a3e072c6db80cf0a7a0fd487f83810bce0e8a0e5c25d027a0154251853d01ae4d8c8c280ed1ff210fc0e591528393059c6db4143878207249b5405583de0864782814309aa082431287d703263bd49ac8054843719ac84542198aa6460c10441ef80223a8a0d8c1f31d82347c0f681f703f63b3476f8f070362009490f911b03620a6408090e283c70eb41d98ef906c63bda0eec35f07520dc20ecc68b1ff107361fa91d483931a3426741bba35610a42448364836b0d8c90c83f3229215dc0da9061064d026640c809902f605dc6f240999bde0604730406180c2084c2f68a81048202640e3803a813f027c087851f071a08820dbc53d26a211fa04ac60b072501f682787df1ee24b5c3f387a50cb60c7c2ef8095041a17f42c382d70cc20bc492b807d06c206ea0d9d24f039d028605084448357045c05984e7155905360a6826681432aac3129140806f448c050803714a5069e10b8247249e105c0e740a1a6de139c05041958a2a1042085c4f909ce4dba07dc7910e2a061a07bc023087102264d382d11301016622985130489007e94a801f0daa1aac115401f8112448c004834f01ee456c00f815b02360c340d3800902b60b5402c40f7a2460f8c0d980a081c70b5449440b585a22422044c69b01ee18e497f866b00120d441c5831522b6085c61e83e3016a043404480fb0616046c06685231c7502d607b863925fe19ac18d8667062a456c10b83e30bd6433c05084e305aa299a039c7d705f5016600482fd021a038c111810300b23ae4271853b0a723abc75983b727261fbc3fb8f550e9e1bbc436886916360d6c1eb843703ee0b4c10e84b880b310644a5401f8d360c5400f815b0bd60f6404c80590c0e08d411c843f224602d435280731e9a01c40d04073a246007c21f8315046a1a6c1ec80590c0e056c05a86a5003e08b404b80990bd61a6c06d81f1034201cc09c82bf0fb6089c8108338816b02d47d3859b021622aa0afc9430012243449f892f0e4e23da050c0a103c103de18a92368143022409d931501421b3456640a18abe13749b7408982761acc04486d5262a08aa044c13b01ee4c54050810d109e0222050c13b01ee213c09d80f71f4e4c542958089143e20e441b8a4f06464544342924304fe09f416c83b701424a1207bc13b0d36057c04480f72246287c0ca89770716097a0cac6750be609e41808009229e243a07bd12301ed022609d819505aa2ca417f81ab13a602248d7867d24d24054600909d0fee2e847f3936e83571a6c1c58ba1014302849b7419585420c8c19780091261057e2f985e907ee1ac40ca81ab0cea00240db82cb0616057a0dbca4f121e0cbc8a841ab832a17a41fb85f301ee00241858953065e453c1ad8f6124d21d24600909d1e8e426c5d041958d6217a41fb819512ba03da0cac5e907ee00240ca82d5121d) (q (ReplayFast.packedGroup 6 0x203c16a87fc805b0edc94284f9021100061db840d007a2c346b18181090e00044029078800b05940168007001249ec941920100b6068405c80c901ae0204015840d007a069429c852b026200c46c48d9303ee11941db86eb000a4a1424084851af20f8c0478d8f024e0d8c077815c806305b4004927b2506480402d8081034a14e401a8465006100d60b6800924f64a0c900805b0342032404080070056069429c803503f607dc0f681f31b3e36746d48d9b214e487c6d08477030a024201ac009034a3f44376813102da00b4003927b2506480402d81a10172032406b80810056103401e85390a5600d45868061076e1bac0029027250a12146bf868f07c60f941ce83a11b0a109403786070aea0dfc078894080c3069429c80951b0100d601e852b09020424018cdb11b4a429c1ab8dba805700240158d531aae05940b68d551ab2429c1ab8d5a805700240b7816702d637546e88dd3214e0d5c6eb40078012069429c80810342035c06480b92506480402d927b000e00c40158d5f02d6376a018ce5102d63712015c03d03d607dc40b883f0a5600240158d731b9200b40b68465076e48f401886eb0e06429c2408dbd161a360c0bf8034805707ac004883f02de00c48538060800f00240d285390342035c06480b92506480402d852b24f64d8c3eb810520da118404280071abe059c6f94007804a00240038d8301063652003c0070056059c74d8eb303ee04d41db86eb090201e2042ceaf02ce371203cc0070056059c1f48eb31cc601e409a83b70109031e004808120da0d3c9b286d0817b03b413340af8706456c1c04097830a046a040c009034a0aac04040958302046a042d28523fa3aaa041c1730235020600481a5010602043eb906d03b202ba041c0090342035c29e81a48103002494181a101ae49ec90090990b46016c59f830480e336bc0b58e3680cf019c102406186ae36f202ec3570da5010e0bc805f11e900c671d816b1b65000e014800325520022014c21700060be43208067019e06840a092010d3e18e4954832d13324a4c7f58029039e49442f690468053085c00182f90c72019c34f92a90c820cb406781a102823fac949864d053a4a0c90081a51332179c12080310106411c04b843f07ea00a493991e903fa182430282148063411c04b805c8007031c03380cf031e000c10b85ab0c0615bc021928700e1000e063818f00ce010c7e881a50a76033c0d081410252180c2b7928323ce17b41f18d13042e16ac34f83d301021acc7f480950d821afc366911707b601841ef889100e215641b5854f010a033401880031dc60782018cddb1bd2383c7028df71c0e0b0c1b94003817a034c016803100060a2c4518e4b1a12391a069c0bd059e217429588950ede038412780dd05024a64069820081c3038418b840b081a3b42070c0cd1da50376127830b061e25f2069c33b26dd033608d80cd0a3202ca063c06721ca427c8528081053a00240ac40c595f621fc08640bf982a13a46174071a40206ca033c07100ce1b44021c043001d02ee187800e80e3085c54088d511a602ec1a380710c821a2c35f868905f23fa42b081a5250602bc7e89245036d01c646980bb042e08fc8b080bf05f20d1c06288611ed615bc038924f0245031646986c300ce02ec10b86d7068e08fc8b08a81017e0be47e88fe9222e14e429d8561250648042d2838125860b3c062867b11a213aa062c0c51e063bf47398db5035e37f2062c16f06b236a205fc347052a480488c40bba53e4292057c063060902b62f586a90cd2042a048c90f05aa254a047cd8d07ca3642045c1a525060dec2e8407f8a3203ca013c637004d01ee0e881a8801702bc005406982820bca033c69f04e5018604881d480bf055c07a4057a73e321a025c05f009614f202acf110d1e3c52029c0670206051459e40518bda1a7496089a9002e0cf2027c5f70be227ea01fc4bf01d900e631d86450949009e31f8457070d004e064819122f9003e013803900a6004c78080551cea003c71e80dd02563c143c3931100d21c343c2852d015900e60078e3d1a3e00e41e981651d4500e60078154804f009c0098f010a5a3c12013c01300aa1e1c01380131e02015473a800f1c7a04ac016803f054a004c78080551cea003c71e812b03623bdc98c84b70efa1dfc381870105460b34550402780263c0402a8e75001e38f406e812b00ae0edc1d983bb075a078c77f8ef71e0e3be401381150e161c1439c87010072413416284b505b500e643e8154804f015473a8d1f058606d4766401380aa39d40078d1f1e0a004c98881771d460f4c0aa401380aa39d40078e3d004e1bfc38187c10902004c295820900a200e2013c0551cea003c71e80dd025600e401380130072067c78285371dfe05040078e3d08d23bdc1e3803b09f608240aa8009031a479c14982b51bfe01840e3800d060e10341f740398282003c7c081548027003c71e80391d46004c19f8162802700240a080551cea3c1401c8ea302ee004c0078e3d05420704240848b1df20f0426840399e0a004c39b8eff001e38f402a8e75007205c40a0818d1bfe02fc42c8ef90782002415081c10902134201cd1df1e0a1cdc77f8055262214bc0494027811603f2009c00f1c7a009c1e38012804f1184124401388d23bda007c0391dfe04f491480270072) (ReplayFast.packedGroup 6 0x2bec42d820f0016083457d8005097e131429b87e10bde16f484c900920e20bf41eb804d01520c64963866b038e0ab433082d10786158c02e404d8016062406d804d168a0a6c2f0893c80e3002c00284bf213241c417e831b00ea01c4956937480e3002c03c808900e2138c20e407585fa0c6c03a841500f34ba43a586dd026e15b49244075801628045ab8c8706822c02037c00b04d101b6541872d0cd603a2033cd0502ce329a01ec00b007901862fb8279011a0c3c442405181b2002e891800b045500de0e392268067005c57d400b8066002c35580b2806700cc33480368067002c62e401f80ea01b4224400b800a002c2a8800b003e448c16a80328017002c00fcafb000a448c00f81aa80170b54005934b2246014452984e314d5014602882d10016463c89185eb0646017492e90cf05aa084c4ba40518016463c89185eb00a22e4c31c85eb231e085c97f831b219e0b4402e4051801203fc92e80890426433c16a80508017448c0048061140e0bf416a80b50c4e002a028c32300a10186352888c80a30cbc485404d98a62d4c4b789fd03122f3a01ec6d1000a1b5a00bc0170e6500c649f84e712c5005e00b810d2246237200bc2a1002e25cc0188962802f258c00b803c805b0c4405d4017802e448c0864017802e258c150802c808f0fd43d54035a50648042d14033801600142748a8f003e139c51c400b941e00244888a6b000a29c493387ef1eaa002c07c8a228017001453580090da2007c01a40058d9a0184033800515f64ae4295808a800b005c16886cd00c2019c0408017010a001416a8032800b1b3403080670102021403c869d0cd60014050815b001624ac56c8ae7028a01340ca821320424a0c2738121155d002e00b808d00c21b340338081010a01e433580050ca60c0c2ed91ad0fce1f7c3d687a31ee22ed4005806f008a011c02884e909fa2a9a023c3210606011c55a83e1156d011e19085db0d3a01fc2188989159e2a9c7cb860d0f9a0cd41448ae107ba1a242c08f8503b6011a005c5b30bea0244005891881230514984408d8b061644850805c8067285c48486530bb60c847cb84e90721005e033807900c21b3400b86cd00c2019c040808d0bb600cc328866b021a0a3408b892906423e5a019c06100ce01e400286cd010202342748ae512c6249c06f851f006601445df408d80f22c040428971024a051496a926f0e8619ac38980051866315c28a81868103019c03086cd0a560204045c01b097e005a042c079002f005c34e852b0012006c335868b08ae07641f690b9211615cc00a808d0959020603380610d3a021457d8935153a01e4165810d0cd600140508b33167a014c0878080810b018436682d1052e2a7a041c4e91265019e359929900c21b3403393711655019e03380830d664a64366869d010a141c48d8acb0bb6194c18186a3066e1f7c4c28f710c1a4dbc181807f201e2acc272820b026604ea042c2d100cf1b343598067045d020e359929900c21b34295808501162bec5648b29010630041a0809113a5022e030852b0116024697d801a81170214359929900c21b340e28071013a09d2038c2d1158a2b2c0388984810b1b34359929900c212b430286890692022c0e286b30d9a018494c86050d1212b41a4808b26ea0b44042408f8a56006a045cafb165208bc3e489d2810b2b1c3e4898481072ca4181822e810314540ad8e62800b00140ec4079897e018a026c6cd009a277c9c18c2e809b0184366893706021acc94c8079009a083495783fb07de09e428a805107aa2e52026c9d5139227b402681b880f301840ad81450d9a147c8748ea10a764a0c900929713fa27544f684e706323abc74d89b71eb618542d28eb680e309e4075406f8bb6079a030c061213e0aaa033d29926e101863668061033100a61a3929705d200a2030c347052a4aa417490e3027a49ec1888028802b19ac00a405d80c2448c02e406194260b54579405d95ea13a456f403789c600da018c009006200f62748970806b17ac94983150d62069a018c0090062139c49f403195f61acc00f402d801202b449f84e32302254a002c62521710006004927b250648040d0805b0002001401680d700124a0c0528fa7015a022c037813b167e031416a8a34805b001400080092506480402d927b005600340aa8c7900b900ae015816702ca35da015ce2502d63662002c0090236002494180010fae4d8c0d080c92402016c0028e651bea060475c400782f605dc6f54005800a05cc0b38d60800b1f5c0b38d86800300240d080c9000e00049b187d7018e001404c8183030a05f46ef4005801206940d080d70192020429c800700021f5c83680bd23ba4a0c900805b1352031c93d893b26ca41bc0af84e70581000600380090102068406b80c92506480402d8001000a35bc6ae816502da364403890a7012e36e2002c00902de059c0b58e371c3a376485380971c7d00060038009034a14e404081a101924a0c900805b24f600ac000816f02ce05ac1f480051c3e38e471790a706ae3902002d22f0eda1bc498b4001800e002493d92832402016c0d080b901920204015840d007a069429c80051ace35c40fb8135000235940bd90f50062467a000cd71026a359c0fb840d007a14ac0048fd1000212040168593006206146b590a7104e019c8c780ae8063))) (q (q (ReplayFast.packedGroup 6 0xc03080010386001c79b80768003005c0268537032614ac008802f0052004c0ce80090cd6018422b8475078a02a400c800d00960a0c000802300a9006613b826b05a2010a00bc04d0a6e00242958019031e01d401b803921e2128c954834d077e418405481c70576005c01f80a7073d005e026843f072e1d948ca8017014100660268537033e0674004852b0052031c87884a3077e006421f841b033600747bf88350576461401381bf0ead007602f80068033013429b852b0052031c25183bf015243c4004803f073e0094083805f019d00160ad800480030cc4000807d01a6015c04c8081009e01fc0428097013a45b437381d30bca083414787f30fe2160c2c680af027e05440a787eb0e521cc485082550592043413d812d054e016483c4001803200045018b591912010c184823c80030004198814b22da1fcc3d6868701122a6491f92e10dcd00661988b03153a052c3434007817201040354005807a480494180050032007401881a50056001c3ac802d0a79007600e81390c4a4a0c900805b107d007600e8005007a01a200ec031067a4f2c41f4019803200f475c4019807a48049418031006604e43ac90e1215e49ec012801d01de008400580190d1a00d2019c02b007a00ec002402b807a4f2c018833d005500867588021001900c67c3869f0d3a00140188d2719fe0cbc1424031800a00c40be817b02ee33740098cb8806300146798183030a33640098cae805b00b4005400380160c443c4800324f604f42b740038622000a000c00902b60002010c82500c5000606e805d00423a84000813d11bd008606e8009000a00c40108139000100c606e8009006233c46f6833d006604f406a403381ba00c46f680c900120682018c0dd001200140bb8001027204f46f18cdb067a0582010c17b0302397a00bc4bf2116021c23b866b00e5001603180050062008400b8915059624b200bc0c5000a0c3c00b84390652242416a8016806300f4062807b000b0314002808300e20312002c0c5061e00c402282dd00ca0014049403180a60314018830f0f8a00ca029c04501c62422002c0050135011603780451eb602d2022c031008a0314147831d05ba0c3c06085df211e0b440294031818a19743298953018a196c01884e912bd00c603c80c50ca63d6c018407980f20312019c2eb006501ee02e80ba80f3194c32f810c80db0024188806d019901c6188806d807a02ea010c03d1fee01e4036808b007a3fdc03c808d0196008403882f7005200dc03d408d817a062a045c091018901ee03d842101760b2c17492a912f501ee274814707ae146404680fb22dd01e601e80630496030c0369296804f1914013407580f6031a038c005178d005600a82b080db00849c2406383ae13a406f4037806e00a2030c06126e213ec030c0d909c6034a028cf370731010e13c841500fd00b633580a280530014835800526b200a4056808e8053010c01680050d8a4d6406b80290a0d010e01680050d8a4d6406b804300c20144274807480a30144274806c80c313a40384051817e027c2834043805a13a403c404189d22a9a014c02912c100b600293590a5600b4056801a805b001406b9359016e01043629297005a49d487081e5008500b60209297000a003406b93590d8a09e40164045808a022a020c0d702e202dc002935902e20184056815a805b022447d88ff11fa1fec10888f8805330544f48bbd013e312a010c0ad068a00a401080ad068e0d140208005252e0034052802d0235008605683470d1643841a28041000a0144344830500c602cc08780d10a2a3ae40b481731c22032405880210221034657292a9029102ce7478515255202ca056d09f0015024627488fc80c343840ba404180820692028c05100c229e4345862880c300147fb868b0d12034405682d101222b5416a8061141903463458986815b2b5c05680d081af00148e740518d160142056cc2b13ba2bec83e811f1849027e0e985fd013d026e02e800e80d33ae474781731c21007e034801f014101a6295802f03e100ee73281811be9007e8ea84bf0a7a035c87f80690136008400e81050cd64aa484583c5232a00ec850820702a6007c804920126620d340bc80ad05a2032a005c00b033102fe00580be80af002c02b404f8016013a06fc00b05c50376005820481b7002c09240d980164dda069c00b254d01960058064819f002c19540cd80161242065c00b05cd031e00580ca818b002c95540bd801609b205cc00b0bf102d6005893a815f002c45840ad80160e92052c00b256102860059046813b002c81b40998016239a04bc00b11d502560058a9e8123002c56c408d8016277a045c00b125502160058b568103002c580407f8016280203ec00b192101e6005896e80eb002c5e74071801627f2036c00b190501ae0058aae80bb002c18c404d8016087a01bc04d006e001484c90090d164a0c02e931300d63d74857405da506344c989404d806e001484c90090d16064c2519313077e14f201bc00b000a1f8401b80db168a08a201bc4bf098a00143f0868b0d3a02a41a3806d0012013415a8036809b001425f907100e20174026811880bb002c59392e716a50136005800520e240240388afb0a6e216c84c82fd009a2ef46258c5311720ab416a807d0ae629ac3378c42809b0014838900900e2) (ReplayFast.packedGroup 3 0x31c0038013031e00440c6933321e2128c8c283bf21c602a417e8887001a09ac0bc804300da033407b840680270004026852b2132031c003819f001201847ed868d0a6e19ac7fc845708ea11e4080801309421e3c0e18050800f0004026852b2132031c3468537033e0674004866b02a615f4003801100c2115c23a84790466011c02480670029001e29b933324d643c4251845f077e041c0544001809a06740cf800102a63dfc00b852b002200bc08e853700260024335806108ae11d423c83c50092001c22481bf003e48ac8a38242800f11642f683f50156090a000c017009a14ac008802f023a14dc00980090cd6)) (q (ReplayFast.packedGroup 1 0xb740004003800a000c06d830f05a20252002c00b001e0c440268001800214ac002801b26760182000c00100060012000c04d0a6e002429580012132) (ReplayFast.packedGroup 0 0x18c01e804d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23694 : (runProg 6 (evenMask 217) (s23694,get4 s23694 0) p23694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h80 h86 h91 h96 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23694 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4080,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R Z5310 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1975 u110 110),(R Z5780 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2821 53),(R Z7006 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4518,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1205 u22 22),(R Z5404 u120 120),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2189,(R (R Z5863 u120 120) u124 124),Z2189,Z2189⟩,⟨(R u57 Z3012 57),Z7276,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z476,(R Z4933 u120 120),Z476,Z476⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R Z5506 u91 91) u124 124),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2402,Z6286,Z2402,Z2402⟩,⟨Z3413,(R Z7762 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z723,(R Z5208 u91 91),Z723,Z723⟩,⟨Z1761,(R Z5685 u109 109),Z1761,Z1761⟩,⟨Z2665,Z6759,Z2665,Z2665⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4219,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),Z5331,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2024 u111 111),Z5801,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2917 57),(R Z7065 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z302,Z4588,Z302,Z302⟩,⟨Z1288,(R Z5430 u91 91),Z1288,Z1288⟩,⟨(R Z2236 u111 111),(R Z6018 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3158,(R Z7359 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z541,(R Z4959 u91 91),Z541,Z541⟩,⟨(R u32 Z1556 32),(R Z5543 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2420,Z6570,Z2420,Z2420⟩,⟨Z3500,(R (R Z7816 u64 64) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),Z5228,(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨Z1815,(R Z5714 u124 124),Z1815,Z1815⟩,⟨(R Z2716 u124 124),Z6820,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4298 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1124 86),Z5366,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2060,(R Z5823 u109 109),Z2060,Z2060⟩,⟨(R u121 Z2938 121),Z7140,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4639 u109 109) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u28 Z1347 28),(R (R Z5465 u91 91) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2270,Z6082,Z2270,Z2270⟩,⟨Z3246,(R Z7530 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),Z5000,(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1572,(R Z5565 u109 109),Z1572,Z1572⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6662 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3594,(R (R Z7847 u64 64) u111 111),Z3594,Z3594⟩⟩,⟨⟨Z894,Z5261,Z894,Z894⟩,⟨(R u68 Z1853 68),(R Z5730 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),(R Z6862 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4366 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1162,(R Z5387 u124 124),Z1162,Z1162⟩,⟨Z2136,(R Z5840 u124 124),Z2136,Z2136⟩,⟨(R u57 Z2954 57),Z7179,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4714 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1470,(R (R Z5483 u91 91) u109 109),Z1470,Z1470⟩,⟨(R u46 Z2354 46),Z6206,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3339,(R Z7659 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5032 u109 109) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1666 1),Z5656,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2609,(R Z6730 u64 64),Z2609,Z2609⟩,Z3647⟩,⟨⟨(R Z967 u91 91),Z5284,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1913 117),(R Z5757 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),Z6904,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4092 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1018 u92 92),(R Z5316 u91 91),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1982,(R Z5785 u120 120),Z1982,Z1982⟩,⟨(R u117 Z2845 117),Z7020,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4526,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,(R Z5414 u120 120),Z1235,Z1235⟩,⟨Z2198,(R Z5867 u124 124),Z2198,Z2198⟩,⟨(R u121 Z3036 121),Z7285,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4937 u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u14 Z1510 14),(R Z5524 u109 109),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2406,Z6382,Z2406,Z2406⟩,⟨Z3427,Z7770,Z3427,Z3427⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z5214 u91 91) u109 109),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1771,Z5693,Z1771,Z1771⟩,⟨Z2671,Z6767,Z2671,Z2671⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4239 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1107 86),(R Z5337 u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2028 u111 111),(R Z5807 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2922 57),(R Z7106 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z316,(R Z4607 u120 120),Z316,Z316⟩,⟨(R u28 Z1302 28),(R Z5447 u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2241 u111 111),Z6030,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3205 u110 110),(R Z7376 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z546,(R (R Z4963 u91 91) u124 124),Z546,Z546⟩,⟨(R u32 Z1560 32),(R Z5548 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2425,Z6594,Z2425,Z2425⟩,⟨Z3540,(R Z7822 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R (R u80 Z809 80) u96 96),Z5233,(R (R u80 Z809 80) u96 96),(R (R u80 Z809 80) u96 96)⟩,⟨(R u4 Z1822 4),Z5718,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),Z6827,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4314 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1128 86),Z5373,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2079 u120 120),(R Z5827 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2942 121),Z7146,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),Z4650,(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1367,(R (R Z5470 u91 91) u124 124),Z1367,Z1367⟩,⟨Z2281,Z6106,Z2281,Z2281⟩,⟨(R Z3261 u111 111),Z7576,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u14 Z605 14),(R Z5004 u109 109),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1599,Z5571,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6682,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3614⟩,⟨⟨(R u86 Z903 86),Z5266,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1860 68),Z5741,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2743 117),(R Z6875 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4409 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1174,(R Z5392 u109 109),Z1174,Z1174⟩,⟨(R u46 Z2154 46),(R (R Z5847 u120 120) u124 124),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2978 121),Z7220,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4722 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1476,(R (R Z5487 u91 91) u109 109),Z1476,Z1476⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z6224 u111 111),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨Z3353,(R Z7672 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z5042,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u65 Z1700 65),(R Z5664 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6738,Z2623,Z2623⟩,Z3686⟩,⟨⟨(R u4 Z973 4),(R (R Z5288 u109 109) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u46 Z1939 46),(R Z5763 u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2787 117),(R Z6914 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4110 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1043 53),(R Z5320 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1998,(R Z5790 u109 109),Z1998,Z1998⟩,⟨(R Z2857 u120 120),(R (R Z7035 u64 64) u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z225,(R Z4542 u124 124),Z225,Z225⟩,⟨(R u57 Z1253 57),(R Z5419 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2215,(R Z5872 u124 124),Z2215,Z2215⟩,⟨(R Z3073 u64 64),(R Z7292 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z514,(R Z4944 u109 109),Z514,Z514⟩,⟨(R u86 Z1531 86),Z5531,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2412,Z6462,Z2412,Z2412⟩,⟨Z3462,(R Z7790 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u80 Z736 80),(R (R Z5218 u91 91) u120 120),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1789,(R Z5699 u124 124),Z1789,Z1789⟩,⟨Z2677,Z6773,Z2677,Z2677⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4254 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1114 86),(R Z5355 u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2033,(R Z5813 u120 120),Z2033,Z2033⟩,⟨(R u121 Z2930 121),(R Z7115 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z328,(R Z4622 u109 109),Z328,Z328⟩,⟨Z1322,(R Z5453 u91 91),Z1322,Z1322⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨(R Z3209 u110 110),(R Z7387 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u28 (R u4 Z560 4) 28),Z4969,(R u28 (R u4 Z560 4) 28),(R u28 (R u4 Z560 4) 28)⟩,⟨Z1564,(R Z5555 u120 120),Z1564,Z1564⟩,⟨Z2459,(R Z6618 u111 111),Z2459,Z2459⟩,⟨Z3575,(R Z7830 u111 111),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z840 65),(R Z5250 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1831 4),(R Z5722 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),Z6843,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4333 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1137,Z5377,Z1137,Z1137⟩,⟨(R u57 Z2089 57),(R (R (R Z5832 u109 109) u120 120) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2946,(R Z7160 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z372 68),(R Z4679 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5474 u91 91),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2293 u124 124),Z6150,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7615 u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z618,(R Z5013 u109 109),Z618,Z618⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5581 u120 120) u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2576,(R Z6710 u64 64),Z2576,Z2576⟩,Z3620⟩,⟨⟨Z917,(R Z5273 u120 120),Z917,Z917⟩,⟨Z1871,(R Z5749 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6885,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4414,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1179,(R Z5396 u109 109),Z1179,Z1179⟩,⟨Z2177,(R Z5854 u124 124),Z2177,Z2177⟩,⟨(R u121 Z2982 121),(R Z7237 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4726 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z5493 u91 91),Z1485,Z1485⟩,⟨(R u46 Z2362 46),Z6256,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3373,(R (R Z7686 u64 64) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z705,(R Z5054 u124 124),Z705,Z705⟩,⟨Z1734,Z5670,Z1734,Z1734⟩,⟨Z2645,Z6743,Z2645,Z2645⟩,Z3692⟩,⟨⟨(R u4 Z982 4),(R Z5294 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1957,(R Z5767 u109 109),Z1957,Z1957⟩,⟨(R u53 Z2807 53),Z6926,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4196 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5326 u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2009,(R Z5794 u109 109),Z2009,Z2009⟩,⟨(R Z2881 u64 64),Z7056,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u86 Z270 86),Z4554,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u121 Z1271 121),(R Z5426 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7334,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z523,(R Z4955 u91 91),Z523,Z523⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5538 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2416,(R Z6492 u64 64),Z2416,Z2416⟩,⟨Z3489,Z7803,Z3489,Z3489⟩⟩,⟨⟨Z743,Z5224,Z743,Z743⟩,⟨Z1805,(R Z5706 u124 124),Z1805,Z1805⟩,⟨Z2696,(R Z6778 u64 64),Z2696,Z2696⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4275,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1119 86),Z5362,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2044,(R Z5818 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2934 121),Z7132,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z334,(R (R Z4635 u109 109) u120 120),Z334,Z334⟩,⟨(R Z1337 u92 92),(R (R Z5460 u91 91) u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2266,Z6068,Z2266,Z2266⟩,⟨(R Z3234 u64 64),(R (R Z7396 u64 64) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),Z4978,(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1568,(R Z5560 u109 109),Z1568,Z1568⟩,⟨(R u80 Z2499 80),Z6634,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3586,Z7835,Z3586,Z3586⟩⟩,⟨⟨Z864,Z5257,Z864,Z864⟩,⟨(R u4 Z1837 4),(R Z5726 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),Z6850,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4354 u91 91) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1155,Z5381,Z1155,Z1155⟩,⟨(R u121 Z2117 121),(R (R Z5836 u109 109) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2950 57),(R Z7166 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4692,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5479 u91 91),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u46 Z2350 46),Z6172,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3317,(R (R Z7631 u64 64) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5022,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5585 u124 124),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2601,Z6721,Z2601,Z2601⟩,Z3641⟩,⟨⟨Z950,(R Z5277 u109 109),Z950,Z950⟩,⟨(R u117 Z1900 117),(R Z5753 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2754 53),Z6895,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4498 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1191 32),(R Z5400 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2185 u110 110),(R Z5859 u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3002 57),(R Z7264 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z452 14),Z4926,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1498,(R Z5501 u91 91),Z1498,Z1498⟩,⟨(R u46 (R u14 Z2366 14) 46),Z6270,(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨Z3385,(R Z7753 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z719,Z5199,Z719,Z719⟩,⟨Z1746,(R Z5680 u109 109),Z1746,Z1746⟩,⟨Z2658,Z6748,Z2658,Z2658⟩,Z3721⟩,⟨⟨(R u4 Z989 4),(R Z5303 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1969,(R Z5775 u120 120),Z1969,Z1969⟩,⟨(R u53 Z2817 53),(R Z6970 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z3959 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4082,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),(R Z5311 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1976 u110 110),Z5781,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2822 53),(R Z7008 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4520,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1209 86),(R Z5405 u124 124),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2191,(R Z5864 u120 120),Z2191,Z2191⟩,⟨(R u57 Z3013 57),(R Z7280 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z482,(R Z4934 u124 124),Z482,Z482⟩,⟨(R u32 Z1504 32),(R (R Z5507 u91 91) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2403,(R Z6290 u64 64),Z2403,Z2403⟩,⟨Z3422,(R Z7766 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z724,(R Z5211 u91 91),Z724,Z724⟩,⟨Z1762,(R Z5686 u109 109),Z1762,Z1762⟩,⟨Z2666,(R Z6761 u111 111),Z2666,Z2666⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4220,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z5332 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2025 u111 111),Z5802,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2918 57),Z7066,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z303,(R Z4590 u109 109),Z303,Z303⟩,⟨(R u28 Z1299 28),(R Z5443 u91 91),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2237 u111 111),Z6022,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3180 u64 64),(R Z7361 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4960 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1557 32),Z5544,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2421,Z6582,Z2421,Z2421⟩,⟨Z3501,(R Z7817 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z5229,(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1816,Z5715,Z1816,Z1816⟩,⟨(R (R Z2717 u120 120) u124 124),Z6823,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4301 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1125 86),(R Z5369 u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2061,(R (R Z5824 u109 109) u120 120),Z2061,Z2061⟩,⟨(R u121 Z2939 121),(R Z7142 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4640 u109 109) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u28 Z1349 28),(R Z5466 u91 91),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2272,(R Z6090 u111 111),Z2272,Z2272⟩,⟨(R Z3258 u111 111),Z7550,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z599,Z5001,Z599,Z599⟩,⟨Z1593,(R Z5568 u120 120),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6666,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3595,(R Z7848 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u86 Z895 86),Z5263,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1854 68),(R Z5731 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),Z6867,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4382,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1167,Z5389,Z1167,Z1167⟩,⟨(R u46 Z2147 46),(R Z5843 u120 120),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2955 57),(R Z7185 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4719 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1471,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1471,Z1471⟩,⟨(R u46 (R u14 Z2355 14) 46),Z6210,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨Z3341,(R Z7664 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z5033 u109 109) u124 124),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u65 Z1689 65),Z5657,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z6731,Z2610,Z2610⟩,Z3651⟩,⟨⟨(R Z968 u91 91),(R Z5285 u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1924,(R Z5758 u124 124),Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z6907,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4094,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R Z5317 u91 91),Z1023,Z1023⟩,⟨Z1984,(R Z5786 u124 124),Z1984,Z1984⟩,⟨(R u117 Z2846 117),(R Z7021 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4530,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),(R Z5415 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R (R Z5869 u120 120) u124 124),Z2207,Z2207⟩,⟨(R u121 Z3037 121),(R Z7286 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4938,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5525,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2407,(R Z6390 u111 111),Z2407,Z2407⟩,⟨Z3428,Z7780,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z732 80),(R Z5215 u91 91),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1776,(R Z5694 u120 120),Z1776,Z1776⟩,⟨Z2672,Z6769,Z2672,Z2672⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4242 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1108 86),Z5338,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2029 u111 111),(R Z5808 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2927 57),Z7108,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z317,(R Z4610 u124 124),Z317,Z317⟩,⟨Z1313,(R (R Z5450 u91 91) u120 120),Z1313,Z1313⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨Z3206,(R Z7380 u111 111),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z548 4),(R Z4964 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1561 32),Z5549,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2454,Z6602,Z2454,Z2454⟩,⟨Z3543,(R Z7824 u111 111),Z3543,Z3543⟩⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u96 96),Z5234,(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R u80 (R Z810 u78 78) 80) u96 96)⟩,⟨(R u4 Z1825 4),Z5719,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2723 53),(R Z6828 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4322 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R Z5374 u109 109),Z1129,Z1129⟩,⟨(R Z2081 u120 120),(R (R Z5828 u109 109) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2943 121),Z7147,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4654,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5471 u91 91),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2289 u124 124),Z6138,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3263 u111 111),(R Z7577 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u14 Z607 14),(R Z5009 u124 124),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5574 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6686 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3615⟩,⟨⟨Z905,Z5267,Z905,Z905⟩,⟨(R u68 Z1862 68),(R Z5744 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R Z6877 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4410 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1176,(R (R Z5393 u109 109) u120 120),Z1176,Z1176⟩,⟨Z2164,(R Z5848 u120 120),Z2164,Z2164⟩,⟨(R u121 Z2979 121),(R Z7224 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4723 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1478,(R (R Z5490 u91 91) u120 120),Z1478,Z1478⟩,⟨(R u46 Z2359 46),Z6238,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3355,(R Z7677 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z5044 u124 124),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u65 Z1703 65),Z5665,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6739,Z2634,Z2634⟩,Z3689⟩,⟨⟨(R u4 Z976 4),(R (R Z5289 u109 109) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u46 Z1942 46),(R (R Z5764 u109 109) u120 120),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6916 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4112 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5321 u91 91),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2001,(R Z5791 u109 109),Z2001,Z2001⟩,⟨Z2871,(R Z7036 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z228,(R Z4544 u124 124),Z228,Z228⟩,⟨(R u57 Z1254 57),(R Z5421 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7326,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z515,(R Z4949 u124 124),Z515,Z515⟩,⟨Z1533,Z5532,Z1533,Z1533⟩,⟨Z2413,Z6474,Z2413,Z2413⟩,⟨Z3465,(R (R Z7795 u64 64) u111 111),Z3465,Z3465⟩⟩,⟨⟨(R u80 Z737 80),(R (R Z5219 u91 91) u124 124),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1797,(R (R Z5702 u120 120) u124 124),Z1797,Z1797⟩,⟨Z2678,Z6774,Z2678,Z2678⟩,Z3742⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4258,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1115 86),Z5356,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2036,(R Z5814 u124 124),Z2036,Z2036⟩,⟨(R u121 Z2931 121),(R Z7117 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z329,(R Z4626 u109 109),Z329,Z329⟩,⟨Z1331,(R Z5454 u91 91),Z1331,Z1331⟩,⟨Z2254,Z6050,Z2254,Z2254⟩,⟨Z3211,(R Z7389 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z561 4),(R Z4971 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1565,(R Z5556 u124 124),Z1565,Z1565⟩,⟨(R u46 Z2465 46),Z6622,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3577,(R (R Z7831 u64 64) u111 111),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z845 65),Z5251,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),Z5723,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),(R Z6845 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4334 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1146,(R Z5378 u120 120),Z1146,Z1146⟩,⟨(R u57 Z2095 57),(R (R Z5833 u109 109) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z7162 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4682 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5476 u91 91),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R Z2294 u124 124),(R Z6158 u111 111),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7620 u111 111),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z625,(R Z5018 u124 124),Z625,Z625⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5582 u120 120),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2581,Z6713,Z2581,Z2581⟩,Z3633⟩,⟨⟨Z935,(R Z5274 u124 124),Z935,Z935⟩,⟨(R u53 Z1874 53),(R Z5750 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z6889,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4478,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1180,Z5397,Z1180,Z1180⟩,⟨Z2178,Z5855,Z2178,Z2178⟩,⟨Z2999,Z7255,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z431 65),Z4921,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1495,(R (R Z5496 u91 91) u124 124),Z1495,Z1495⟩,⟨(R u46 (R u14 Z2363 14) 46),Z6260,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3375,(R Z7687 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z716,(R Z5055 u124 124),Z716,Z716⟩,⟨Z1736,(R Z5672 u109 109),Z1736,Z1736⟩,⟨Z2646,(R Z6745 u111 111),Z2646,Z2646⟩,Z3696⟩,⟨⟨(R u28 (R u4 Z984 4) 28),Z5296,(R u28 (R u4 Z984 4) 28),(R u28 (R u4 Z984 4) 28)⟩,⟨Z1962,Z5772,Z1962,Z1962⟩,⟨(R u53 Z2808 53),(R Z6929 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4198,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),Z5328,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,(R Z5795 u109 109),Z2010,Z2010⟩,⟨(R Z2883 u64 64),Z7058,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4558 u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z5427 u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,Z5998,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7340 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z526,(R Z4956 u91 91),Z526,Z526⟩,⟨Z1553,(R Z5539 u124 124),Z1553,Z1553⟩,⟨Z2417,Z6538,Z2417,Z2417⟩,⟨Z3491,Z7806,Z3491,Z3491⟩⟩,⟨⟨(R Z757 u111 111),Z5225,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1808,Z5708,Z1808,Z1808⟩,⟨(R (R Z2713 u120 120) u124 124),Z6794,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3757⟩⟩,⟨⟨⟨Z88,(R Z4284 u109 109),Z88,Z88⟩,⟨(R u86 Z1120 86),Z5363,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2052,(R (R Z5819 u109 109) u120 120),Z2052,Z2052⟩,⟨(R u121 Z2935 121),(R Z7134 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4636 u109 109) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1338 u92 92),(R (R Z5461 u91 91) u124 124),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2267,Z6070,Z2267,Z2267⟩,⟨(R Z3235 u64 64),(R Z7397 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4994 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1569,(R (R Z5562 u109 109) u120 120),Z1569,Z1569⟩,⟨(R u80 Z2500 80),(R Z6642 u111 111),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3589,(R Z7836 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z885 u22 22),Z5258,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1838 4),(R Z5727 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),Z6851,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4355 u91 91) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1156,(R Z5382 u109 109),Z1156,Z1156⟩,⟨(R u121 Z2119 121),(R Z5837 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2951 57),(R (R Z7171 u64 64) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,(R Z4695 u120 120),Z387,Z387⟩,⟨(R u28 Z1418 28),(R Z5480 u91 91),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u46 Z2351 46),Z6196,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3319,(R Z7632 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5027,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5586,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2602,Z6722,Z2602,Z2602⟩,Z3642⟩,⟨⟨Z956,Z5280,Z956,Z956⟩,⟨(R u117 Z1903 117),Z5754,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),(R Z6898 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4499 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1192,Z5401,Z1192,Z1192⟩,⟨Z2186,(R Z5860 u124 124),Z2186,Z2186⟩,⟨(R u57 Z3003 57),Z7266,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z459 14),Z4928,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1499,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1499,Z1499⟩,⟨(R u46 (R u14 Z2367 14) 46),Z6274,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨Z3386,(R Z7756 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z720,(R Z5200 u109 109),Z720,Z720⟩,⟨Z1749,(R Z5682 u109 109),Z1749,Z1749⟩,⟨Z2659,Z6754,Z2659,Z2659⟩,Z3722⟩,⟨⟨(R u28 (R u4 Z990 4) 28),Z5305,(R u28 (R u4 Z990 4) 28),(R u28 (R u4 Z990 4) 28)⟩,⟨(R Z1971 u110 110),(R Z5776 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2818 53),(R Z6981 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4085,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),Z5312,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,(R (R Z5783 u120 120) u124 124),Z1977,Z1977⟩,⟨(R u117 Z2843 117),(R Z7013 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4522 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1211 86),Z5407,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2194,(R Z5865 u120 120),Z2194,Z2194⟩,⟨(R u57 Z3014 57),(R Z7282 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4935,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u14 Z1506 14),(R Z5508 u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2404,(R Z6292 u64 64),Z2404,Z2404⟩,⟨Z3424,(R (R Z7767 u64 64) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z725,(R Z5212 u91 91),Z725,Z725⟩,⟨Z1763,(R Z5689 u120 120),Z1763,Z1763⟩,⟨Z2667,Z6762,Z2667,Z2667⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4222 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1103 86),Z5334,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2026,(R Z5804 u124 124),Z2026,Z2026⟩,⟨(R u57 Z2920 57),(R Z7067 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z306,(R Z4592 u109 109),Z306,Z306⟩,⟨(R u28 Z1300 28),(R Z5444 u91 91),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2238 u111 111),(R Z6026 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3197,(R Z7367 u111 111),Z3197,Z3197⟩⟩,⟨⟨(R Z544 u91 91),(R Z4961 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1558 32),Z5545,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2423,(R Z6590 u111 111),Z2423,Z2423⟩,⟨Z3503,(R Z7820 u111 111),Z3503,Z3503⟩⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u96 96),(R Z5231 u120 120),(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R u80 (R Z807 u78 78) 80) u96 96)⟩,⟨Z1817,Z5716,Z1817,Z1817⟩,⟨(R (R Z2718 u120 120) u124 124),Z6824,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4302 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1126 86),(R Z5370 u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2067,(R (R Z5825 u109 109) u124 124),Z2067,Z2067⟩,⟨(R u121 Z2940 121),(R Z7144 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4642 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1353,(R Z5468 u91 91),Z1353,Z1353⟩,⟨Z2273,Z6094,Z2273,Z2273⟩,⟨Z3259,(R (R Z7565 u64 64) u111 111),Z3259,Z3259⟩⟩,⟨⟨(R u14 Z602 14),Z5002,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1594,(R Z5569 u124 124),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6670 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3596,(R (R Z7852 u64 64) u111 111),Z3596,Z3596⟩⟩,⟨⟨(R u86 Z897 86),(R Z5264 u120 120),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1857 68),Z5736,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),(R Z6871 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4390 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1169,(R Z5390 u109 109),Z1169,Z1169⟩,⟨(R u46 Z2149 46),(R Z5844 u124 124),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2956 57),(R Z7187 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4720 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1472,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1472,Z1472⟩,⟨(R u46 Z2356 46),Z6214,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3351,(R Z7666 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z5034 u109 109),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u65 Z1692 65),Z5661,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6732,Z2611,Z2611⟩,Z3683⟩,⟨⟨(R Z969 u91 91),(R Z5286 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u46 Z1935 46),Z5760,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2785 117),Z6908,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4107 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),(R Z5318 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1986,(R Z5787 u124 124),Z1986,Z1986⟩,⟨(R u117 Z2847 117),(R Z7026 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4532,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R Z5416 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R (R Z5870 u120 120) u124 124),Z2210,Z2210⟩,⟨(R u121 Z3039 121),(R Z7290 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,Z4940,Z493,Z493⟩,⟨(R u32 Z1513 32),(R Z5528 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2408,Z6394,Z2408,Z2408⟩,⟨Z3430,Z7782,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z733 80),(R Z5216 u91 91),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1782,(R Z5695 u124 124),Z1782,Z1782⟩,⟨Z2673,Z6771,Z2673,Z2673⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4244 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1110 86),Z5339,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2030,(R (R Z5811 u120 120) u124 124),Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z7112,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z322,Z4618,Z322,Z322⟩,⟨Z1319,(R (R Z5451 u91 91) u124 124),Z1319,Z1319⟩,⟨Z2243,Z6038,Z2243,Z2243⟩,⟨(R Z3207 u110 110),Z7381,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u28 (R u4 Z554 4) 28),(R Z4965 u91 91),(R u28 (R u4 Z554 4) 28),(R u28 (R u4 Z554 4) 28)⟩,⟨(R u32 Z1562 32),Z5550,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2455 46),Z6606,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3550,Z7825,Z3550,Z3550⟩⟩,⟨⟨Z811,Z5247,Z811,Z811⟩,⟨(R u4 Z1827 4),Z5720,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z6839,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4328 u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1134,Z5375,Z1134,Z1134⟩,⟨(R Z2082 u120 120),(R (R Z5829 u109 109) u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2944 121),(R Z7149 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4658 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u28 Z1396 28),(R Z5472 u91 91),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2291 u124 124),Z6142,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3293,(R Z7596 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u14 Z609 14),Z5011,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5576,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6702 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3617⟩,⟨⟨(R u86 Z908 86),Z5268,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1863 68),(R (R Z5747 u120 120) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2745 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4411 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1177,(R (R Z5394 u109 109) u124 124),Z1177,Z1177⟩,⟨Z2166,(R Z5850 u124 124),Z2166,Z2166⟩,⟨(R u121 Z2980 121),(R Z7226 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4724 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1479,(R (R Z5491 u91 91) u124 124),Z1479,Z1479⟩,⟨(R u46 Z2360 46),Z6246,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3357,(R Z7679 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z5048 u124 124),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1706,Z5666,Z1706,Z1706⟩,⟨Z2635,Z6740,Z2635,Z2635⟩,Z3690⟩,⟨⟨(R u28 (R u4 Z978 4) 28),(R Z5290 u109 109),(R u28 (R u4 Z978 4) 28),(R u28 (R u4 Z978 4) 28)⟩,⟨Z1951,(R (R Z5765 u109 109) u124 124),Z1951,Z1951⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6922,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5323 u91 91) u120 120),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2003,(R (R Z5792 u109 109) u120 120),Z2003,Z2003⟩,⟨Z2878,Z7043,Z2878,Z2878⟩⟩,⟨⟨(R Z251 u22 22),Z4550,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u121 Z1268 121),(R (R Z5423 u91 91) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z5962,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7331 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z517,Z4951,Z517,Z517⟩,⟨(R u86 Z1535 86),(R Z5534 u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2414,(R Z6482 u111 111),Z2414,Z2414⟩,⟨Z3467,(R Z7796 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u80 Z739 80),(R Z5220 u91 91),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1799,(R Z5703 u120 120),Z1799,Z1799⟩,⟨Z2680,(R Z6776 u111 111),Z2680,Z2680⟩,Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4266,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1116 86),(R Z5359 u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2038,(R Z5815 u124 124),Z2038,Z2038⟩,⟨(R u121 Z2932 121),Z7128,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z330,(R Z4629 u109 109),Z330,Z330⟩,⟨(R Z1335 u92 92),(R Z5455 u91 91),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2256,Z6054,Z2256,Z2256⟩,⟨(R Z3232 u64 64),(R Z7391 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u28 (R u4 Z566 4) 28),(R Z4976 u124 124),(R u28 (R u4 Z566 4) 28),(R u28 (R u4 Z566 4) 28)⟩,⟨Z1566,Z5557,Z1566,Z1566⟩,⟨Z2497,(R Z6626 u64 64),Z2497,Z2497⟩,⟨Z3581,(R Z7832 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z849 65),(R Z5255 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),Z5724,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),Z6846,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4336 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1151,(R Z5379 u124 124),Z1151,Z1151⟩,⟨(R u57 Z2097 57),(R (R Z5834 u109 109) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2948 57),(R Z7164 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),Z4686,(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5477 u91 91) u120 120),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u46 Z2299 46),Z6162,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7622 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z637,Z5019,Z637,Z637⟩,⟨(R u32 Z1608 32),(R Z5583 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2582,Z6715,Z2582,Z2582⟩,Z3635⟩,⟨⟨Z938,Z5275,Z938,Z938⟩,⟨(R u53 Z1879 53),(R Z5751 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z6891,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4482 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,Z5398,Z1181,Z1181⟩,⟨(R Z2183 u110 110),Z5856,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3000 57),(R Z7256 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z436,(R Z4922 u91 91),Z436,Z436⟩,⟨Z1496,(R Z5497 u91 91),Z1496,Z1496⟩,⟨(R u46 (R u14 Z2364 14) 46),Z6262,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3382,(R Z7740 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z717,(R Z5193 u91 91),Z717,Z717⟩,⟨Z1743,(R Z5677 u124 124),Z1743,Z1743⟩,⟨Z2647,Z6746,Z2647,Z2647⟩,Z3716⟩,⟨⟨(R u4 Z986 4),Z5297,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1963,Z5773,Z1963,Z1963⟩,⟨(R u53 Z2809 53),(R Z6931 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4213,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),Z5329,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2016,(R Z5799 u124 124),Z2016,Z2016⟩,⟨(R u57 Z2914 57),Z7062,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z281,(R Z4577 u124 124),Z281,Z281⟩,⟨(R u121 Z1280 121),(R (R Z5428 u91 91) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z532,(R Z4957 u91 91),Z532,Z532⟩,⟨(R u32 Z1554 32),Z5540,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2418,(R Z6558 u111 111),Z2418,Z2418⟩,⟨Z3495,(R Z7807 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z791 80),Z5226,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1813,(R Z5709 u109 109),Z1813,Z1813⟩,⟨(R (R Z2714 u120 120) u124 124),Z6806,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4290,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1121 86),Z5364,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2057,(R (R Z5820 u109 109) u124 124),Z2057,Z2057⟩,⟨(R u121 Z2936 121),(R Z7136 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4637 u109 109) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1340 u92 92),(R Z5462 u91 91),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2268,Z6074,Z2268,Z2268⟩,⟨Z3237,Z7510,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z4998 u120 120),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1570,(R (R Z5563 u109 109) u124 124),Z1570,Z1570⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6650 u64 64),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3591,(R (R Z7841 u64 64) u111 111),Z3591,Z3591⟩⟩,⟨⟨(R Z887 u22 22),Z5259,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1848 68),(R (R Z5728 u109 109) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),(R Z6853 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4358 u91 91) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1160,Z5383,Z1160,Z1160⟩,⟨(R u121 Z2123 121),Z5838,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),(R Z7172 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4697 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R (R Z5481 u91 91) u109 109),Z1447,Z1447⟩,⟨(R u46 (R u14 Z2352 14) 46),Z6200,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨Z3331,(R Z7649 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5028,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1659,Z5654,Z1659,Z1659⟩,⟨Z2607,Z6725,Z2607,Z2607⟩,Z3644⟩,⟨⟨(R Z964 u91 91),(R Z5282 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1907 117),Z5755,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2756 53),(R Z6900 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4502 u124 124),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u32 Z1200 32),Z5402,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2187 u110 110),(R Z5861 u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3010 57),(R Z7269 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z464,(R Z4929 u109 109),Z464,Z464⟩,⟨Z1500,(R (R Z5504 u91 91) u120 120),Z1500,Z1500⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z6282 u111 111),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨Z3390,Z7757,Z3390,Z3390⟩⟩,⟨⟨Z721,Z5206,Z721,Z721⟩,⟨Z1755,(R (R Z5683 u109 109) u120 120),Z1755,Z1755⟩,⟨Z2660,Z6756,Z2660,Z2660⟩,Z3725⟩,⟨⟨(R u68 Z999 68),(R Z5308 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1972 u110 110),Z5778,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2819 53),Z6999,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4088,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R Z5313 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1978,(R Z5784 u120 120),Z1978,Z1978⟩,⟨(R u117 Z2844 117),(R Z7019 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4524 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5412 u120 120) u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2196,(R Z5866 u124 124),Z2196,Z2196⟩,⟨(R u57 Z3015 57),(R Z7284 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4936,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1507,Z5521,Z1507,Z1507⟩,⟨Z2405,Z6370,Z2405,Z2405⟩,⟨Z3425,(R Z7768 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R Z728 u16 16),(R Z5213 u91 91),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1765,Z5691,Z1765,Z1765⟩,⟨Z2668,(R Z6763 u64 64),Z2668,Z2668⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4230,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1104 86),(R Z5336 u120 120),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2027 u111 111),Z5805,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2921 57),Z7101,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z315,Z4598,Z315,Z315⟩,⟨(R u28 Z1301 28),(R (R Z5446 u91 91) u109 109),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R Z2240 u111 111),(R Z6028 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3199,(R Z7369 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4962 u91 91) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1559 32),(R Z5547 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2424,(R Z6592 u111 111),Z2424,Z2424⟩,⟨Z3505,Z7821,Z3505,Z3505⟩⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u96 96),(R Z5232 u124 124),(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R u80 (R Z808 u78 78) 80) u96 96)⟩,⟨Z1818,(R Z5717 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2721 53),(R Z6826 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4306,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1127 86),Z5372,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2071,(R Z5826 u109 109),Z2071,Z2071⟩,⟨(R u121 Z2941 121),Z7145,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4644 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1358,(R (R Z5469 u91 91) u120 120),Z1358,Z1358⟩,⟨Z2279,(R Z6098 u64 64),Z2279,Z2279⟩,⟨(R Z3260 u111 111),(R Z7566 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u14 Z603 14),Z5003,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1595,Z5570,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6678 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩,⟨⟨(R u86 Z901 86),(R Z5265 u124 124),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1859 68),Z5737,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),(R Z6873 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4407 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1172,(R Z5391 u109 109),Z1172,Z1172⟩,⟨Z2151,Z5845,Z2151,Z2151⟩,⟨(R u121 Z2977 121),(R Z7212 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4721 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1473,(R (R Z5486 u91 91) u109 109),Z1473,Z1473⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z6222 u111 111),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨Z3352,Z7671,Z3352,Z3352⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z5035 u109 109),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u65 Z1698 65),Z5662,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6736,Z2613,Z2613⟩,Z3684⟩,⟨⟨Z970,(R Z5287 u109 109),Z970,Z970⟩,⟨Z1937,(R Z5761 u109 109),Z1937,Z1937⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6910,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4109 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1041 53),(R (R Z5319 u91 91) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1995,(R Z5789 u109 109),Z1995,Z1995⟩,⟨(R u117 Z2848 117),(R Z7028 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4539 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1248 57),Z5417,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z5871 u120 120),Z2212,Z2212⟩,⟨(R u28 Z3072 28),(R (R Z7291 u64 64) u111 111),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨Z512,Z4942,Z512,Z512⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5529 u124 124),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2409,Z6418,Z2409,Z2409⟩,⟨Z3443,(R Z7784 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z734 80),(R Z5217 u91 91),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1787,(R Z5698 u120 120),Z1787,Z1787⟩,⟨Z2674,Z6772,Z2674,Z2674⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4245,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1113 86),Z5354,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2032,(R Z5812 u120 120),Z2032,Z2032⟩,⟨(R u57 Z2929 57),Z7113,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z327,Z4620,Z327,Z327⟩,⟨Z1320,(R Z5452 u91 91),Z1320,Z1320⟩,⟨Z2245,Z6040,Z2245,Z2245⟩,⟨(R Z3208 u110 110),(R Z7385 u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z555 4),Z4967,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1563 32),(R Z5551 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u46 Z2456 46),Z6610,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3566,(R Z7826 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),Z5249,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z5721 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z6842,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4330 u91 91),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1135,Z5376,Z1135,Z1135⟩,⟨(R u57 Z2086 57),(R Z5830 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2945 121),(R Z7157 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R Z4662 u124 124),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨(R u28 Z1398 28),(R (R Z5473 u91 91) u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2292 u124 124),Z6146,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7604 u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z615,Z5012,Z615,Z615⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5578 u124 124),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2560,(R (R Z6706 u64 64) u111 111),Z2560,Z2560⟩,Z3619⟩,⟨⟨Z914,(R Z5269 u109 109),Z914,Z914⟩,⟨(R u68 Z1864 68),(R Z5748 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),(R Z6883 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4412 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,(R Z5395 u109 109),Z1178,Z1178⟩,⟨Z2176,(R Z5851 u124 124),Z2176,Z2176⟩,⟨(R u121 Z2981 121),(R Z7235 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4725 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1481,(R Z5492 u91 91),Z1481,Z1481⟩,⟨(R u46 (R u14 Z2361 14) 46),Z6254,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨Z3359,(R Z7681 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R Z5052 u120 120),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1712,(R Z5669 u124 124),Z1712,Z1712⟩,⟨Z2639,Z6742,Z2639,Z2639⟩,Z3691⟩,⟨⟨(R u4 Z980 4),(R Z5291 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1954,(R Z5766 u109 109),Z1954,Z1954⟩,⟨Z2806,Z6923,Z2806,Z2806⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4194 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5325 u91 91),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2004,(R (R Z5793 u109 109) u124 124),Z2004,Z2004⟩,⟨(R Z2880 u64 64),(R Z7052 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u86 Z264 86),Z4552,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 Z1270 121),(R Z5424 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2223,Z5966,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7333,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z518,(R Z4954 u91 91),Z518,Z518⟩,⟨(R u86 Z1544 86),Z5535,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2415,Z6486,Z2415,Z2415⟩,⟨Z3488,Z7801,Z3488,Z3488⟩⟩,⟨⟨Z742,(R Z5221 u91 91),Z742,Z742⟩,⟨Z1802,(R Z5705 u124 124),Z1802,Z1802⟩,⟨Z2683,Z6777,Z2683,Z2683⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4273,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1118 86),(R Z5360 u124 124),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2040,Z5816,Z2040,Z2040⟩,⟨(R u121 Z2933 121),Z7131,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z332,(R (R Z4634 u109 109) u120 120),Z332,Z332⟩,⟨(R Z1336 u92 92),(R (R Z5456 u91 91) u109 109),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2264,Z6066,Z2264,Z2264⟩,⟨(R Z3233 u64 64),(R Z7395 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4977,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1567,(R Z5559 u109 109),Z1567,Z1567⟩,⟨(R u80 Z2498 80),Z6630,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3585,(R Z7834 u111 111),Z3585,Z3585⟩⟩,⟨⟨Z859,Z5256,Z859,Z859⟩,⟨(R u4 Z1836 4),(R Z5725 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R Z6847 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4346 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1153,Z5380,Z1153,Z1153⟩,⟨(R u121 Z2112 121),(R (R Z5835 u109 109) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2949 57),Z7165,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),Z4690,(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R Z5478 u91 91) u124 124),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2321,Z6170,Z2321,Z2321⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7626 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z639,(R Z5021 u109 109),Z639,Z639⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5584 u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2598,Z6719,Z2598,Z2598⟩,Z3637⟩,⟨⟨Z942,Z5276,Z942,Z942⟩,⟨(R u53 Z1885 53),Z5752,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2752 117),Z6892,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4490,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,(R Z5399 u120 120),Z1182,Z1182⟩,⟨(R Z2184 u110 110),(R Z5858 u120 120),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z3001 57),(R Z7262 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z440,Z4925,Z440,Z440⟩,⟨Z1497,(R (R Z5500 u91 91) u124 124),Z1497,Z1497⟩,⟨(R u46 Z2365 46),Z6266,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3384,(R Z7747 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z718,Z5198,Z718,Z718⟩,⟨Z1744,Z5679,Z1744,Z1744⟩,⟨Z2649,(R Z6747 u64 64),Z2649,Z2649⟩,Z3719⟩,⟨⟨(R u28 (R u4 Z987 4) 28),Z5302,(R u28 (R u4 Z987 4) 28),(R u28 (R u4 Z987 4) 28)⟩,⟨Z1966,Z5774,Z1966,Z1966⟩,⟨(R u53 Z2810 53),(R Z6968 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4217,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),Z5330,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2022,Z5800,Z2022,Z2022⟩,⟨(R u57 Z2916 57),Z7063,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z301,(R Z4578 u124 124),Z301,Z301⟩,⟨(R Z1282 u91 91),(R Z5429 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7353,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4958 u91 91) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1555 32),Z5542,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2419,(R Z6568 u64 64),Z2419,Z2419⟩,⟨Z3498,Z7810,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z793 80),(R Z5227 u109 109),(R u80 Z793 80),(R u80 Z793 80)⟩,⟨Z1814,(R Z5713 u120 120),Z1814,Z1814⟩,⟨(R Z2715 u120 120),Z6819,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4293,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1123 86),(R Z5365 u109 109),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2058,(R Z5821 u109 109),Z2058,Z2058⟩,⟨(R u121 Z2937 121),Z7139,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4638 u109 109) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u28 Z1346 28),(R Z5463 u91 91),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2269,Z6078,Z2269,Z2269⟩,⟨Z3244,(R Z7511 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z587 68),(R Z4999 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1571,(R Z5564 u109 109),Z1571,Z1571⟩,⟨Z2507,Z6654,Z2507,Z2507⟩,⟨Z3593,(R Z7842 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z888,(R Z5260 u109 109),Z888,Z888⟩,⟨(R u68 Z1851 68),(R (R Z5729 u109 109) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),(R Z6855 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4362 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1161,(R Z5386 u120 120),Z1161,Z1161⟩,⟨(R u121 Z2125 121),(R Z5839 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),Z7178,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4701,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1469,(R (R Z5482 u91 91) u109 109),Z1469,Z1469⟩,⟨(R u46 Z2353 46),Z6202,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3337,(R Z7651 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5030 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5655 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,(R Z6728 u111 111),Z2608,Z2608⟩,Z3645⟩,⟨⟨Z966,Z5283,Z966,Z966⟩,⟨(R u117 Z1909 117),Z5756,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z6901,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4506,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1202 32),Z5403,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2188 u110 110),Z5862,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3011 57),(R Z7275 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z470,Z4932,Z470,Z470⟩,⟨(R u32 Z1501 32),(R (R Z5505 u91 91) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2369 46),(R Z6284 u111 111),(R u46 Z2369 46),(R u46 Z2369 46)⟩,⟨Z3412,(R Z7758 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z722,Z5207,Z722,Z722⟩,⟨Z1760,(R (R Z5684 u109 109) u124 124),Z1760,Z1760⟩,⟨Z2661,Z6757,Z2661,Z2661⟩,Z3726⟩,⟨⟨(R u68 Z1002 68),(R Z5309 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1974 u110 110),(R Z5779 u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2820 53),(R Z7000 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4064 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23694 ok23694)
