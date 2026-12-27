import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s16456 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035940071998275660) (lf 90117) (lf 90117)) (lf 33538661720085) (lf 1941675) (lf 117656804655190)) (node (node (lf 9887797105876965343236) (lf 792721504743063564) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 56630687899719) (lf 17114710206) (lf 963865983540641822)) (node (node (lf 14698111123) (lf 120956346138646) (lf 14698111123) (lf 14698111123)) (lf 1071971074081079438) (lf 3244369) (lf 963865983540690990)) (node (node (lf 11342766245) (lf 127555966140476) (lf 11342766245) (lf 11342766245)) (lf 14832853197) (lf 119855693643806) (lf 139646433263668))) (node (node (node (lf 106501) (lf 117655798153302) (lf 106501) (lf 106501)) (lf 34638576050203) (lf 7584210991) (lf 119855828041818)) (node (node (lf 9731956877) (lf 82472901722126) (lf 9731956877) (lf 9731956877)) (lf 7047159881) (lf 3244301) (lf 918836583665713182)) (node (node (lf 14832378005) (lf 12617777212) (lf 14832378005) (lf 14832378005)) (lf 14832836757) (lf 3375457) (lf 918829989548884014)) (node (node (lf 1400971) (lf 122060286967896) (lf 1400971) (lf 1400971)) (lf 17114587351) (lf 95666437521454) (lf 9371864826031473524794))) (node (node (node (lf 1630343) (lf 119855089909850) (lf 1630343) (lf 1630343)) (lf 1548475) (lf 13577312604388730732592) (lf 139647037456480)) (node (node (lf 1243022086067363844) (lf 114358739402766) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 1663171) (lf 3277079) (lf 117654187327518)) (node (node (lf 34636696838159) (lf 114360215797796) (lf 34636696838159) (lf 34636696838159)) (lf 118761685827734) (lf 3506545) (lf 1144009971320455214)) (node (lf 846773498378748044) (lf 57731273252903) (lf 119855827861556) (lf 102262903668794))) (node (node (node (lf 1253521) (lf 8053981284) (lf 1253521) (lf 1253521)) (lf 4228358201) (lf 1040507) (lf 126452897906790)) (node (node (lf 5973155865) (lf 122055723565076) (lf 5973155865) (lf 5973155865)) (lf 8707854109071898132620) (lf 3506491) (lf 139646433230878)) (node (node (lf 56628003266595) (lf 114361021104176) (lf 56628003266595) (lf 56628003266595)) (lf 104576584825608357357895706) (lf 3539325) (lf 112158239719476)) (node (lf 131404458762415) (lf 15638249672) (lf 981896878013235276) (lf 963882477960216652)))) (node (node (node (node (lf 548875) (lf 112158508515404) (lf 548875) (lf 548875)) (lf 12416508055) (lf 130857723052202) (lf 117656804786262)) (node (node (lf 25840603750411) (lf 10738565132) (lf 25840603750411) (lf 25840603750411)) (lf 127008023044291) (lf 3195139) (lf 95665565057054)) (node (node (lf 981886983751221386) (lf 103364428267546) (lf 981886983751221386) (lf 981886983751221386)) (lf 62127843418185) (lf 3178841) (lf 95665565106222)) (node (node (lf 12416524453) (lf 114362363281476) (lf 12416524453) (lf 12416524453)) (lf 69825498701915) (lf 6442696711) (lf 8322416692))) (node (node (node (lf 1155205) (lf 1144031961552978006) (lf 1155205) (lf 1155205)) (lf 94905178115550791936065562) (lf 17114718439) (lf 1144034161046044762)) (node (node (lf 10805715085) (lf 936836692953399310) (lf 10805715085) (lf 10805715085)) (lf 14027399365) (lf 3211535) (lf 102262098051102)) (node (node (lf 12684796045) (lf 13154648132) (lf 12684796045) (lf 12684796045)) (lf 1613973) (lf 3375461) (lf 963865985822670894)) (node (lf 12550758563) (lf 53332690018385) (lf 981880385338818606) (lf 963872582355566650))) (node (node (node (lf 335889) (lf 7517012064) (lf 335889) (lf 335889)) (lf 8523341883) (lf 13651140118577370775602) (lf 9060614244)) (node (node (lf 47830836387863) (lf 127552879132686) (lf 47830836387863) (lf 47830836387863)) (lf 51132727140421) (lf 3277083) (lf 117656066375710)) (node (node (lf 10551960982613777399830) (lf 103365233573926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 66526963769431) (lf 3408249) (lf 102261292744756)) (node (lf 1062952877562298508) (lf 131407143297191) (lf 8926396468) (lf 1035930176393625658))) (node (node (node (lf 1646745) (lf 126451891175526) (lf 1646745) (lf 1646745)) (lf 1441185969646010416) (lf 1711436586065690684) (lf 9060712560)) (node (node (lf 14563877015) (lf 990879889018814486) (lf 14563877015) (lf 14563877015)) (lf 14966988999) (lf 3408193) (lf 139646433263646)) (node (node (lf 127005338427555) (lf 8560136028093227171896) (lf 127005338427555) (lf 127005338427555)) (lf 122060556427466) (lf 3441023) (lf 117655797940276)) (node (lf 8781442908838841073806) (lf 128108541313192) (lf 1035940073541779532) (lf 981896875395989580)))) (node (node (node (node (lf 1138823) (lf 981902374027870294) (lf 1138823) (lf 1138823)) (lf 104465954029718) (lf 7584194637) (lf 1144031962157006934)) (node (node (lf 783705509597364358) (lf 107761535320076) (lf 783705509597364358) (lf 783705509597364358)) (lf 5436416071) (lf 3383707) (lf 112155286732830)) (node (node (lf 14832378011) (lf 122056126218266) (lf 14832378011) (lf 14832378011)) (lf 12396716465226405969936) (lf 3342681) (lf 8043618181331607306286)) (node (node (lf 15637881001) (lf 118760544075846) (lf 15637881001) (lf 15637881001)) (lf 69825498701855) (lf 8926396446) (lf 139646433460276))) (node (node (node (lf 1105927) (lf 119855089713242) (lf 1105927) (lf 1105927)) (lf 855787295844155546) (lf 17114718383) (lf 126452763508832)) (node (node (lf 14027202705) (lf 91268994875406) (lf 14027202705) (lf 14027202705)) (lf 15638077641) (lf 3195157) (lf 963882476215304222)) (node (node (lf 990895282853200012) (lf 14496825432) (lf 990895282853200012) (lf 990895282853200012)) (lf 48934106488855) (lf 3457383) (lf 981880384600621102)) (node (lf 12684976293) (lf 1585320401457348688) (lf 95666572230702) (lf 8486484160886587736122))) (node (node (node (lf 1187975) (lf 126451891093600) (lf 1187975) (lf 1187975)) (lf 34638576082975) (lf 8523800679) (lf 8926494820)) (node (node (lf 10256777027746147745798) (lf 1044923084413141012) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 100344827939109294114947140) (lf 3162407) (lf 119854284357662)) (node (node (lf 11208532131) (lf 8560280133385698639910) (lf 11208532131) (lf 11208532131)) (lf 12691900407449987383320) (lf 3187075) (lf 102262903357492)) (node (lf 25841409253391) (lf 127558852591782) (lf 139647037456436) (lf 102262635364410))) (node (node (node (lf 1812045835) (lf 1144040757646032998) (lf 1812045835) (lf 1812045835)) (lf 4765294659) (lf 2089087) (lf 9060712568)) (node (node (lf 12416458905) (lf 96767089967126) (lf 12416458905) (lf 12416458905)) (lf 16040730767) (lf 3227973) (lf 1144040757645852702)) (node (node (lf 1384489) (lf 127555697705016) (lf 1384489) (lf 1384489)) (lf 1810525) (lf 139647037456389) (lf 119854821228596)) (node (lf 7583703081) (lf 892971) (lf 112159246712908) (lf 9371927886321861476428)))) (node (node (node (node (lf 1335435) (lf 117655261151318) (lf 1335435) (lf 1335435)) (lf 8120639541) (lf 1941709) (lf 119855827943514)) (node (node (lf 5435957263) (lf 127552744914956) (lf 5435957263) (lf 5435957263)) (lf 5973286981) (lf 3260681) (lf 7516618782)) (node (node (lf 14832328845) (lf 11812470832) (lf 14832328845) (lf 14832328845)) (lf 114912656949392) (lf 3490139) (lf 837765196256067630)) (node (node (lf 3959775243) (lf 118761215164496) (lf 3959775243) (lf 3959775243)) (lf 69825364418591) (lf 139646432690181) (lf 8486421110491804434490))) (node (node (node (lf 581639) (lf 1035947768579670106) (lf 581639) (lf 581639)) (lf 4094124085) (lf 13577312605488510992464) (lf 9060679776)) (node (node (lf 1812127763) (lf 104463134605326) (lf 1812127763) (lf 1812127763)) (lf 6107537483) (lf 3326229) (lf 112158239719454)) (node (node (lf 34636696870935) (lf 15570567272) (lf 34636696870935) (lf 34636696870935)) (lf 122610110881943) (lf 3408241) (lf 95665565597742)) (node (lf 15906349233) (lf 57731139018789) (lf 95666572329006) (lf 9371927876426256826426))) (node (node (node (lf 1187973) (lf 8322482272) (lf 1187973) (lf 1187973)) (lf 12819325103) (lf 1693419988264484920) (lf 126452897808486)) (node (node (lf 3825410071) (lf 103364025614356) (lf 3825410071) (lf 3825410071)) (lf 130306155323589) (lf 3359035) (lf 126450683084830)) (node (node (lf 10773348921001831055364) (lf 104465416306736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1794139) (lf 3416479) (lf 112156629106740)) (node (lf 97318524510351) (lf 66527500755045) (lf 102262098051079) (lf 1144016568390221882))) (node (node (node (lf 11476787339) (lf 139646433460344) (lf 11476787339) (lf 11476787339)) (lf 11953832472922519257092) (lf 14093884496544365527102) (lf 139647037456508)) (node (node (lf 50031738740763) (lf 108861718052886) (lf 50031738740763) (lf 50031738740763)) (lf 14966907023) (lf 3260743) (lf 8322482206)) (node (node (lf 3825541157) (lf 114361826410556) (lf 3825541157) (lf 3825541157)) (lf 68725987057741) (lf 9060122654) (lf 8053850164)) (node (lf 97318457376912) (lf 614443) (lf 1144026463994478599) (lf 112158508318796))))) (node (node (node (node (node (lf 155653) (lf 1035940072535146572) (lf 155653) (lf 155653)) (lf 11363464596172608782356) (lf 1958091) (lf 117656670470230)) (node (node (lf 1207006482650996740) (lf 828750301762093068) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 56630687883331) (lf 17114579134) (lf 981880382318559262)) (node (node (lf 14698111115) (lf 127553416003606) (lf 14698111115) (lf 14698111115)) (lf 1071978771065127054) (lf 3260753) (lf 981880382318608430)) (node (node (lf 11879653543) (lf 114361960628286) (lf 11879653543) (lf 11879653543)) (lf 1810637) (lf 119855827861534) (lf 126451354222644))) (node (node (node (lf 172037) (lf 117656066588758) (lf 172037) (lf 172037)) (lf 94905178124558541550665770) (lf 8523735143) (lf 119855693889626)) (node (node (lf 10805715087) (lf 84671925010446) (lf 10805715087) (lf 10805715087)) (lf 13490512069) (lf 3260685) (lf 963872580610506782)) (node (node (lf 12684894349) (lf 12751994942) (lf 12684894349) (lf 12684894349)) (lf 1777861) (lf 3408225) (lf 918829989817319470)) (node (node (lf 11745452195) (lf 127557845188696) (lf 11745452195) (lf 11745452195)) (lf 139652943790294) (lf 837765197128482862) (lf 8043744288718243676218))) (node (node (node (lf 139271) (lf 1144034160576233562) (lf 139271) (lf 139271)) (lf 1564735) (lf 974931) (lf 126452763508836)) (node (node (lf 1220755) (lf 118756785979406) (lf 1220755) (lf 1220755)) (lf 1794251) (lf 3162395) (lf 1035945568885194782)) (node (node (lf 52228882882575) (lf 127554355527716) (lf 52228882882575) (lf 52228882882575)) (lf 122060220711062) (lf 3424627) (lf 918836583665713204)) (node (lf 1062952877965000868) (lf 108203214782563847118798918) (lf 9060483124) (lf 1144016568389992506))) (node (node (node (lf 1384593) (lf 139646433362020) (lf 1384593) (lf 1384593)) (lf 4228358193) (lf 1007707) (lf 1144040758115811430)) (node (node (lf 10268893333) (lf 127553281785876) (lf 10268893333) (lf 10268893333)) (lf 8707854107422429315212) (lf 3522875) (lf 126450683117598)) (node (node (lf 10846892702916925472774) (lf 118759067680816) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 104576584816600607743361050) (lf 3359103) (lf 112158508154932)) (node (lf 131403519221903) (lf 15638249640) (lf 112159246516300) (lf 963882478497087564)))) (node (node (node (node (lf 286739) (lf 1144026463994839116) (lf 286739) (lf 286739)) (lf 12819161239) (lf 1941613) (lf 117656670634070)) (node (node (lf 81604190059559036492267526) (lf 96766418878476) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 15503909063) (lf 3416479) (lf 95665833492510)) (node (node (lf 10805797013) (lf 104463939911706) (lf 10805797013) (lf 10805797013)) (lf 62128917192781) (lf 3211609) (lf 95665833541678)) (node (node (lf 15637749925) (lf 120959433146436) (lf 15637749925) (lf 15637749925)) (lf 53332690034719) (lf 9060483102) (lf 139646433361972))) (node (node (node (lf 1220741) (lf 1144031961553010774) (lf 1220741) (lf 1220741)) (lf 94905178124557991190806554) (lf 1958119) (lf 1144034161180262490)) (node (node (lf 14026940557) (lf 1044923084010487822) (lf 14026940557) (lf 14026940557)) (lf 14564270277) (lf 3244303) (lf 102262634922014)) (node (node (lf 14832607381) (lf 1044943975939375174) (lf 14832607381) (lf 14832607381)) (lf 120960776175764) (lf 3391845) (lf 963865986091106350)) (node (lf 12550758539) (lf 53332555800657) (lf 95666572099630) (lf 963872582892437562))) (node (node (node (lf 598033) (lf 8053882976) (lf 598033) (lf 598033)) (lf 4228243487) (lf 8523817079) (lf 8926462052)) (node (node (lf 47830836371475) (lf 720658413683654676) (lf 47830836371475) (lf 47830836371475)) (lf 44535388872717) (lf 3490079) (lf 1144031961552699422)) (node (node (lf 10551960982613777399822) (lf 104464745218086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 53332287348761) (lf 3424633) (lf 1035930175722176564)) (node (lf 1062952877964951692) (lf 130857454854342) (lf 8053489671) (lf 1035930176930496570))) (node (node (node (lf 1646761) (lf 126452159610982) (lf 1646761) (lf 1646761)) (lf 175926021685304) (lf 1711436586065559612) (lf 139646903238768)) (node (node (lf 10805780629) (lf 1044923084547358742) (lf 10805780629) (lf 10805780629)) (lf 14027382927) (lf 3522881) (lf 126451354222622)) (node (node (lf 15503515811) (lf 103366441533496) (lf 15503515811) (lf 15503515811)) (lf 122060556427418) (lf 3473791) (lf 117656066375732)) (node (lf 8781505959233624260750) (lf 15638003880) (lf 112159112429644) (lf 8486484170782192386124)))) (node (node (node (node (lf 1204359) (lf 981902374564741206) (lf 1204359) (lf 1204359)) (lf 12752044182) (lf 8389501029) (lf 119855693693018)) (node (node (lf 1187857) (lf 114358605185036) (lf 1187857) (lf 1187857)) (lf 5973286983) (lf 3178761) (lf 117653515960350)) (node (node (lf 12684845205) (lf 127553684439066) (lf 12684845205) (lf 12684845205)) (lf 101553901350691461164236816) (lf 3359067) (lf 837765194645454894)) (node (node (lf 1400875) (lf 8560280150977884684358) (lf 1400875) (lf 1400875)) (lf 69825364451415) (lf 9060614174) (lf 7896125300132025040954))) (node (node (node (lf 122887) (lf 1144034160576036954) (lf 122887) (lf 122887)) (lf 103366643761306) (lf 1958063) (lf 126452897726560)) (node (node (lf 1204243) (lf 96766553096206) (lf 1204243) (lf 1204243)) (lf 15638143177) (lf 3227925) (lf 981896874993221662)) (node (node (lf 990895282450497676) (lf 1044956070567280732) (lf 990895282450497676) (lf 990895282450497676)) (lf 52232641372183) (lf 3359083) (lf 95665565466670)) (node (lf 11879620749) (lf 1585320401457315920) (lf 95666438078510) (lf 981886980865081402))) (node (node (node (lf 1253511) (lf 8053981280) (lf 1253511) (lf 1253511)) (lf 69823216705583) (lf 8523800663) (lf 9060712548)) (node (node (lf 14429642899) (lf 10738630676) (lf 14429642899) (lf 14429642899)) (lf 100344827939109294114947084) (lf 3227943) (lf 119854821228574)) (node (node (lf 93469629776035) (lf 120957419880486) (lf 93469629776035) (lf 93469629776035)) (lf 14564384969) (lf 3219847) (lf 1144016568389681204)) (node (lf 34637770711055) (lf 130857387475110) (lf 918836587625283642) (lf 102262903799866))) (node (node (node (lf 1812062219) (lf 8322482288) (lf 1812062219) (lf 1812062219)) (lf 13356277955) (lf 14093884496544902529118) (lf 139646903238776)) (node (node (lf 14563942553) (lf 101165136543766) (lf 14563942553) (lf 14563942553)) (lf 14966939847) (lf 3260741) (lf 8053981214)) (node (node (lf 3288670247) (lf 104466221613116) (lf 3288670247) (lf 3288670247)) (lf 53332555817037) (lf 95666437472286) (lf 119855089664052)) (node (lf 7583703057) (lf 909387) (lf 112159112527948) (lf 1035940071327137868)))) (node (node (node (node (lf 1597579) (lf 117655798022230) (lf 1597579) (lf 1597579)) (lf 12416516248) (lf 1957999) (lf 1035947769988956250)) (node (node (lf 3288473613) (lf 720657313769357326) (lf 3288473613) (lf 3288473613)) (lf 7047028805) (lf 3326217) (lf 8053489694)) (node (node (lf 14832607387) (lf 990893083829436472) (lf 14832607387) (lf 14832607387)) (lf 6107619411) (lf 3539291) (lf 837765196524503086)) (node (node (lf 1433771) (lf 8560280156475442823248) (lf 1433771) (lf 1433771)) (lf 14967070935) (lf 139646903238686) (lf 918836586081779770))) (node (node (node (lf 1171591) (lf 119854821408858) (lf 1171591) (lf 1171591)) (lf 8389107771) (lf 13577312605488510992432) (lf 8926494816)) (node (node (lf 10403111059) (lf 107761669537806) (lf 10403111059) (lf 10403111059)) (lf 6107521035) (lf 3162391) (lf 112158508154910)) (node (node (lf 52228882915351) (lf 96768029491236) (lf 52228882915351) (lf 52228882915351)) (lf 119311441649815) (lf 3441009) (lf 95665834033198)) (node (lf 15906250893) (lf 13134568226422340206660) (lf 1144009971924451374) (lf 1035930175722487866))) (node (node (node (lf 1253509) (lf 139646433427552) (lf 1253509) (lf 1253509)) (lf 17114325179) (lf 1693419988264353848) (lf 126452763656294)) (node (node (lf 5972893719) (lf 104463537258516) (lf 5972893719) (lf 5972893719)) (lf 8707854109071898132676) (lf 3391803) (lf 7516979230)) (node (node (lf 92370051022980) (lf 7674728336952530599984) (lf 92370051022980) (lf 92370051022980)) (lf 52233044189211) (lf 3441021) (lf 112156897542196)) (node (lf 105015240155303) (lf 66528037642343) (lf 102263641997370) (lf 8043744298613848326220))) (node (node (node (lf 13624270987) (lf 720654015100207116) (lf 13624270987) (lf 13624270987)) (lf 13758931139) (lf 115457101795695841518534718) (lf 95661001654302)) (node (node (lf 50031738707987) (lf 8117504223624242528278) (lf 50031738707987) (lf 50031738707987)) (lf 16040845455) (lf 3342663) (lf 139646433427486)) (node (node (lf 3825606697) (lf 118759872987196) (lf 3825606697) (lf 3825606697)) (lf 1567305453124927564) (lf 102263641554974) (lf 8322285620)) (node (lf 3959857203) (lf 109412288176133264657432618) (lf 1144026464598868044) (lf 1144026463994642508))))) (node (node (node (node (node (lf 548869) (lf 112158508449868) (lf 548869) (lf 548869)) (lf 11363464594523139899412) (lf 1958059) (lf 1035945571099918422)) (node (node (lf 1679501) (lf 936836692819181580) (lf 1679501) (lf 1679501)) (lf 12027664485213765386246) (lf 140203706269886) (lf 95663954444318)) (node (node (lf 14698373275) (lf 10738679834) (lf 14698373275) (lf 14698373275)) (lf 1071978770662473870) (lf 3342673) (lf 95664222928942)) (node (node (lf 15637749927) (lf 120959030493246) (lf 15637749927) (lf 15637749927)) (lf 1826911) (lf 6442696709) (lf 126452159529012))) (node (node (node (lf 303109) (lf 1144031961552912470) (lf 303109) (lf 303109)) (lf 94905178124558541550665754) (lf 7449927727) (lf 119855828107354)) (node (node (lf 11879456911) (lf 792721504877281294) (lf 11879456911) (lf 11879456911)) (lf 14564270279) (lf 3326221) (lf 102261024309278)) (node (node (lf 14832377997) (lf 891820489096872004) (lf 14832377997) (lf 14832377997)) (lf 14564237461) (lf 3490145) (lf 9371864819434403758126)) (node (node (lf 12550791339) (lf 122060555403356) (lf 12550791339) (lf 12550791339)) (lf 53332690051161) (lf 837765197262700590) (lf 963872581281824826))) (node (node (node (lf 335877) (lf 1144034160576266330) (lf 335877) (lf 335877)) (lf 4228341807) (lf 974899) (lf 126452897726564)) (node (node (lf 1253525) (lf 8560280120191559106574) (lf 1253525) (lf 1253525)) (lf 1663115) (lf 3195163) (lf 117655261069342)) (node (node (lf 52231030431767) (lf 96768163708966) (lf 52231030431767) (lf 52231030431767)) (lf 1777753) (lf 3252619) (lf 981886979388424244)) (node (lf 1062946280492531852) (lf 108203214782563847118798886) (lf 6711312391) (lf 1035930175722520634))) (node (node (node (lf 1646737) (lf 8322482276) (lf 1646737) (lf 1646737)) (lf 4228325425) (lf 1007675) (lf 1144040758250029158)) (node (node (lf 10805780631) (lf 84672461881366) (lf 10805780631) (lf 10805780631)) (lf 8707854109071898083468) (lf 3350935) (lf 8053882910)) (node (node (lf 10847144907794660253702) (lf 120958090969136) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 104576584825607806998102042) (lf 3383707) (lf 1144026463994478644)) (node (lf 105015105872015) (lf 128108541313192) (lf 112159112331340) (lf 963882478765523020)))) (node (node (node (node (lf 548883) (lf 1144026463994871884) (lf 548883) (lf 548883)) (lf 12752191654) (lf 7584194661) (lf 117656804851798)) (node (node (lf 9961376916589078724614) (lf 103363488743436) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 8486466154191170060422) (lf 3514795) (lf 1144009971319816222)) (node (node (lf 10805797005) (lf 114359544709146) (lf 10805797005) (lf 10805797005)) (lf 62128917192777) (lf 3227993) (lf 7527109347266800336942)) (node (node (lf 12416589993) (lf 127556503011396) (lf 12416589993) (lf 12416589993)) (lf 69825498701911) (lf 9060515870) (lf 8322482228))) (node (node (node (lf 1351813) (lf 119854284406874) (lf 1351813) (lf 1351813)) (lf 105016045559963) (lf 16040911023) (lf 8926298208)) (node (node (lf 11879587985) (lf 10738581518) (lf 11879587985) (lf 11879587985)) (lf 15638012101) (lf 3260687) (lf 102262903357470)) (node (node (lf 990879889287708812) (lf 13288865862) (lf 990879889287708812) (lf 990879889287708812)) (lf 1761367) (lf 3424613) (lf 981880382721572910)) (node (lf 12685025451) (lf 12986944728738600517712) (lf 95666572132398) (lf 963872583160873018))) (node (node (node (lf 598057) (lf 8322318432) (lf 598057) (lf 598057)) (lf 8523341871) (lf 8121147495) (lf 8053882887)) (node (node (lf 10256524826167014998022) (lf 828750302298963988) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 51132727140365) (lf 3195173) (lf 119853210615838)) (node (node (lf 10805772432) (lf 8117504232420335550502) (lf 10805772432) (lf 10805772432)) (lf 12691792317210438467608) (lf 3449251) (lf 102262098051124)) (node (lf 1433647) (lf 130857454854310) (lf 9060712500) (lf 1035930177198932026))) (node (node (node (lf 7379454317793767374980) (lf 1144040757645934694) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 175926021685296) (lf 14020088513050138345532) (lf 139647037456496)) (node (node (lf 12416393365) (lf 10738647062) (lf 12416393365) (lf 12416393365)) (lf 16040845521) (lf 3547567) (lf 126451891093534)) (node (node (lf 15503581351) (lf 104465953177656) (lf 15503581351) (lf 15503581351)) (lf 120960977551514) (lf 3506559) (lf 119853210615860)) (node (lf 1450033) (lf 909421) (lf 112159246647372) (lf 981896877006602316)))) (node (node (node (node (lf 1335431) (lf 981902374833176662) (lf 1335431) (lf 1335431)) (lf 3825639465) (lf 7315693645) (lf 119855827910746)) (node (node (lf 1140973581) (lf 120955675049996) (lf 1140973581) (lf 1140973581)) (lf 7047028807) (lf 3211529) (lf 119852807651358)) (node (node (lf 14832328853) (lf 11141382182) (lf 14832328853) (lf 14832328853)) (lf 14027432137) (lf 3391835) (lf 8486340039101441851438)) (node (node (lf 3959808043) (lf 120959567364166) (lf 3959808043) (lf 3959808043)) (lf 52232909938719) (lf 9060679710) (lf 8043699252721969889338))) (node (node (node (lf 188423) (lf 119854284439642) (lf 188423) (lf 188423)) (lf 104466155389082) (lf 62129722499121) (lf 8926396512)) (node (node (lf 1543675923) (lf 101164599672846) (lf 1543675923) (lf 1543675923)) (lf 1663051) (lf 3277077) (lf 112156629106718)) (node (node (lf 990895282853150860) (lf 14765260892) (lf 990895282853150860) (lf 990895282853150860)) (lf 103367511432038389123694614) (lf 3285391) (lf 95665833902126)) (node (lf 15906250917) (lf 827491) (lf 95666572296238) (lf 981886981401952314))) (node (node (node (lf 1384583) (lf 8322416736) (lf 1384583) (lf 1384583)) (lf 69823216705567) (lf 66527500640313) (lf 139646903238756)) (node (node (lf 963853893275631750) (lf 96766955749396) (lf 963853893275631750) (lf 963853893275631750)) (lf 100344827939107644646129676) (lf 3457327) (lf 119855089664030)) (node (node (lf 1351717) (lf 101166881374256) (lf 1351717) (lf 1351717)) (lf 14564384921) (lf 3375485) (lf 963882476215304244)) (node (lf 91277957943850287122169894) (lf 1908841) (lf 102262098051077) (lf 1144016568390123578))) (node (node (node (lf 9597722763) (lf 139646433427568) (lf 9597722763) (lf 9597722763)) (lf 1613893) (lf 14093884496544902529086) (lf 139647037456504)) (node (node (lf 14564139161) (lf 103364159832086) (lf 14564139161) (lf 14564139161)) (lf 14966939791) (lf 3342661) (lf 8322416670)) (node (node (lf 3825541159) (lf 107764756545596) (lf 3825541159) (lf 3825541159)) (lf 68725987057755) (lf 95660598870023) (lf 1144034160575987764)) (node (lf 11879702697) (lf 909355) (lf 112159246745676) (lf 112157703012428)))) (node (node (node (node (lf 1335443) (lf 117656066457686) (lf 1335443) (lf 1335443)) (lf 1531963) (lf 7584211047) (lf 1035947770123173978)) (node (node (lf 5435957261) (lf 81373390077966) (lf 5435957261) (lf 5435957261)) (lf 5973352521) (lf 3178765) (lf 8321925150)) (node (node (lf 10805747853) (lf 12349341752) (lf 10805747853) (lf 10805747853)) (lf 14832836805) (lf 3342685) (lf 9371783754641110941742)) (node (node (lf 1400995) (lf 120960238452816) (lf 1400995) (lf 1400995)) (lf 140202699612375) (lf 139646432690183) (lf 918836586618650682))) (node (node (node (lf 1237127) (lf 119855089844314) (lf 1237127) (lf 1237127)) (lf 68723570860085) (lf 13577312605488510795824) (lf 9060712544)) (node (node (lf 1243006692703223812) (lf 108861181181966) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1679563) (lf 3211543) (lf 1144026463994478622)) (node (node (lf 34636696870927) (lf 103365099356196) (lf 34636696870927) (lf 34636696870927)) (lf 122609976533143) (lf 3457393) (lf 1144009971320356910)) (node (lf 15906349221) (lf 13134568226422340206628) (lf 102263641554996) (lf 102262098362426))) (node (node (node (lf 1384581) (lf 139646433460320) (lf 1384581) (lf 1384581)) (lf 17114325167) (lf 1693419987324829752) (lf 126452897874022)) (node (node (lf 3825410069) (lf 114359142055956) (lf 3825410069) (lf 3825410069)) (lf 8117504253868195217548) (lf 3440955) (lf 8053850142)) (node (node (lf 1368103) (lf 107763951239216) (lf 1368103) (lf 1368103)) (lf 104576584825608357357961290) (lf 3473789) (lf 1035940071326974004)) (node (lf 97318524477583) (lf 66528037642341) (lf 102263642095674) (lf 963882476886474828))) (node (node (node (lf 1155085) (lf 720657313635139596) (lf 1155085) (lf 1155085)) (lf 918844288368394372) (lf 140203773386943) (lf 837765192095219742)) (node (node (lf 10404224882845061103626) (lf 114359276273686) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 1071978771065159878) (lf 3457357) (lf 139646433460254)) (node (node (lf 7046832169) (lf 120958896275516) (lf 7046832169) (lf 7046832169)) (lf 14832853197) (lf 112159246352414) (lf 139646433230900)) (node (lf 33538930286613) (lf 1958125) (lf 981902375571374166) (lf 112157703045196))))) (node (node (node (node (node (lf 286731) (lf 1144026463994773580) (lf 286731) (lf 286731)) (lf 12819308695) (lf 1663147) (lf 117656670568534)) (node (node (lf 25840603766799) (lf 1044923083876270092) (lf 25840603766799) (lf 25840603766799)) (lf 15503777987) (lf 3162371) (lf 95665028186142)) (node (node (lf 120409073868939) (lf 96767358402586) (lf 120409073868939) (lf 120409073868939)) (lf 1712209) (lf 3424599) (lf 1035923578652360750)) (node (node (lf 11879653541) (lf 122058542137406) (lf 11879653541) (lf 11879653541)) (lf 53332690034775) (lf 8926265374) (lf 8053981236))) (node (node (node (lf 565253) (lf 117656066654294) (lf 565253) (lf 565253)) (lf 94905178124558541550600218) (lf 8523735087) (lf 119855828140122)) (node (node (lf 14026940559) (lf 828750301896310798) (lf 14026940559) (lf 14026940559)) (lf 15638012103) (lf 3162383) (lf 1035930175722176542)) (node (node (lf 14832607393) (lf 1044942876427747396) (lf 14832607393) (lf 14832607393)) (lf 1777813) (lf 3514795) (lf 8043744282121173909550)) (node (node (lf 11745452171) (lf 127558113624156) (lf 11745452171) (lf 11745452171)) (lf 53332690051153) (lf 918829990555516974) (lf 8486466146488078221370))) (node (node (node (lf 204817) (lf 126450683117664) (lf 204817) (lf 204817)) (lf 4228341791) (lf 679987) (lf 8926396516)) (node (node (lf 1237015) (lf 120955809267726) (lf 1237015) (lf 1237015)) (lf 1679437) (lf 3244315) (lf 117655797940254)) (node (node (lf 52231030431759) (lf 101166210285606) (lf 52231030431759) (lf 52231030431759)) (lf 53332287348809) (lf 3375481) (lf 102261024309300)) (node (lf 1062952877965000844) (lf 128108608413863) (lf 126452897726516) (lf 102262098395194))) (node (node (node (lf 1384601) (lf 139646433460324) (lf 1384601) (lf 1384601)) (lf 4094107697) (lf 1711436586065690716) (lf 8926494832)) (node (node (lf 12416393367) (lf 828750302433181718) (lf 12416393367) (lf 12416393367)) (lf 14027415695) (lf 3375425) (lf 8322318366)) (node (node (lf 11745419427) (lf 122057602613296) (lf 11745419427) (lf 11745419427)) (lf 122610379350171) (lf 3408255) (lf 117654187327540)) (node (lf 8781505959783715651750) (lf 128108541313192) (lf 1035940073407561804) (lf 9371909871923351961676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981902372954128470) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12752191638) (lf 8389533805) (lf 117656804884566)) (node (node (lf 9961448974183116652550) (lf 104463000387596) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 4899528773) (lf 3547567) (lf 102258474123294)) (node (node (lf 12684894363) (lf 120956614574106) (lf 12684894363) (lf 12684894363)) (lf 12396644407632368042000) (lf 3277145) (lf 7896044228741662457902)) (node (node (lf 15637815465) (lf 8117504250012521594950) (lf 15637815465) (lf 15637815465)) (lf 53332690001951) (lf 126452897726494) (lf 139646433427508))) (node (node (node (lf 1613957) (lf 119854821277786) (lf 1613957) (lf 1613957)) (lf 104466222637226) (lf 2089199) (lf 9060515936)) (node (node (lf 14027071633) (lf 90169483231246) (lf 14027071633) (lf 14027071633)) (lf 14564335817) (lf 3178773) (lf 1144016568389681182)) (node (node (lf 990895282853200020) (lf 13959954512) (lf 990895282853200020) (lf 990895282853200020)) (lf 52232775720983) (lf 3457381) (lf 981880384332185646)) (node (lf 11879669901) (lf 1585320401457348696) (lf 95666438012974) (lf 981886979791339578))) (node (node (node (lf 79791760605869320014184452) (lf 126451354222688) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 8523341855) (lf 8121147479) (lf 9060679780)) (node (node (lf 84023517438318590189256710) (lf 990879888884596756) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 51132458639373) (lf 3309861) (lf 1035947767908483102)) (node (node (lf 2617548835) (lf 118758396592166) (lf 2617548835) (lf 2617548835)) (lf 12691900403601495359512) (lf 3473785) (lf 102262634922036)) (node (lf 26941189316623) (lf 1071984270166769830) (lf 139646903238708) (lf 9371981919621785370682))) (node (node (node (lf 1006739467) (lf 126452159676518) (lf 1006739467) (lf 1006739467)) (lf 175926021652528) (lf 14020088513050138345532) (lf 8926494840)) (node (node (lf 14563877013) (lf 91269531746326) (lf 14563877013) (lf 14563877013)) (lf 14966988943) (lf 3195205) (lf 126452159528990)) (node (node (lf 8486285992611741450374) (lf 114361557975096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 122060489179290) (lf 3539327) (lf 119854284357684)) (node (lf 7583703087) (lf 893003) (lf 112159112495180) (lf 981896877275037772)))) (node (node (node (node (lf 1204363) (lf 9371927891819419615318) (lf 1204363) (lf 1204363)) (lf 3825639449) (lf 8389501005) (lf 119855693725786)) (node (node (lf 3288473615) (lf 122055186694156) (lf 3288473615) (lf 3288473615)) (lf 5436416069) (lf 3227913) (lf 6442876958)) (node (node (lf 12684845197) (lf 936845490254381104) (lf 12684845197) (lf 12684845197)) (lf 14027432081) (lf 3473755) (lf 837765195719196718)) (node (node (lf 3959775267) (lf 127556637229126) (lf 3959775267) (lf 3959775267)) (lf 69825364451359) (lf 9060712478) (lf 918836585008037946))) (node (node (node (lf 319495) (lf 119855089746010) (lf 319495) (lf 319495)) (lf 1548349) (lf 62129454063665) (lf 9060614240)) (node (node (lf 1812111379) (lf 103363622961166) (lf 1812111379) (lf 1812111379)) (lf 5167996995) (lf 3293461) (lf 1035940071326973982)) (node (node (lf 17044242358287) (lf 14899478622) (lf 17044242358287) (lf 17044242358287)) (lf 122610110881991) (lf 3375473) (lf 1035923579323858990)) (node (lf 12685025421) (lf 843875) (lf 95666438111278) (lf 981886981670387770))) (node (node (node (lf 1646727) (lf 139646433362016) (lf 1646727) (lf 1646727)) (lf 69823216607263) (lf 1693419988264484952) (lf 139647037456484)) (node (node (lf 1677910037) (lf 7969840197942238478356) (lf 1677910037) (lf 1677910037)) (lf 114912724082885) (lf 3424565) (lf 1144034160575987742)) (node (node (lf 10773132748219717271556) (lf 103365904662576) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 119311374549144) (lf 3391869) (lf 981896874993221684)) (node (lf 97318524510375) (lf 62129454243941) (lf 102263507779642) (lf 102262903865402))) (node (node (node (lf 10403045515) (lf 139646433460336) (lf 10403045515) (lf 10403045515)) (lf 55530505150531) (lf 14093884496544902398014) (lf 139646903238780)) (node (node (lf 1269787) (lf 104463671476246) (lf 1269787) (lf 1269787)) (lf 16040845511) (lf 3211591) (lf 139646433361950)) (node (node (lf 7046766631) (lf 108864268189756) (lf 7046766631) (lf 7046766631)) (lf 68725718605901) (lf 95666571690014) (lf 7516979252)) (node (lf 11879702673) (lf 811083) (lf 1144026463994478597) (lf 112158239883340)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144031961552781398) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 34638710399003) (lf 8523751535) (lf 119855693824090)) (node (node (lf 5436219409) (lf 720658413281001486) (lf 5436219409) (lf 5436219409)) (lf 7047094345) (lf 3195149) (lf 139646432870430)) (node (node (lf 12684894357) (lf 999902482107449404) (lf 12684894357) (lf 12684894357)) (lf 1810649) (lf 3318163) (lf 7896125293534955274286)) (node (node (lf 1532075) (lf 127557308317776) (lf 1532075) (lf 1532075)) (lf 17114587355) (lf 139647037456414) (lf 918836586887086138))) (node (node (node (lf 1368199) (lf 1144034160576168026) (lf 1368199) (lf 1368199)) (lf 8389107765) (lf 13577312605488242360368) (lf 139646903238752)) (node (node (lf 10182836929063844724740) (lf 8117504219226196017166) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 14698520779) (lf 3227927) (lf 981902372551442462)) (node (node (lf 52228882915343) (lf 104464611000356) (lf 52228882915343) (lf 52228882915343)) (lf 122060287959238) (lf 3482023) (lf 95665834098734)) (node (lf 15906349197) (lf 1892455) (lf 112159246352436) (lf 102262635233338))) (node (node (node (lf 1646725) (lf 126452159529060) (lf 1646725) (lf 1646725)) (lf 139650796044462) (lf 1024123) (lf 126452763689062)) (node (node (lf 5972893717) (lf 120956211920916) (lf 5972893717) (lf 5972893717)) (lf 8707800064226900869260) (lf 3473723) (lf 8322285598)) (node (node (lf 56628003282983) (lf 108863462883376) (lf 56628003282983) (lf 56628003282983)) (lf 104576584825608357357961242) (lf 3506557) (lf 112157702848564)) (node (lf 105015240155279) (lf 66528037642281) (lf 1144016568994218042) (lf 963882477154910284))) (node (node (node (lf 1206973497100812292) (lf 720658413146783756) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1630279) (lf 17114710238) (lf 918829986595848222)) (node (node (lf 10404368998033136959498) (lf 8560280124589605617686) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 999913480043151502) (lf 3211601) (lf 837765192095268910)) (node (node (lf 7046897705) (lf 122058407919676) (lf 7046897705) (lf 7046897705)) (lf 1810651) (lf 117656804573214) (lf 8322318388)) (node (lf 31339638464533) (lf 1941707) (lf 117656670437462) (lf 112158508351564))))))
set_option maxRecDepth 524288 in
private def p16456 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x33205fc023017d022e019808a811f00cc047408d806602320b1c03702c5030601180c082cb00dc0b240bd804602f2142c039050911de23084768a3b156429544f38a6a13ca251c535094512b629a84ac8a0714d428144f98a6a13e2278c54509e1134e2a284d2897f151425f44b38a8a12ca265c5270995145629f853c8a2315342a544d78a9a135a282c54d0a591396272851c89eb139427a44fb89ca1442277c4e50a09134627284fa899f147c267400f8aa6003a262c55309dd126e2a984c480f7154403d44958aa21342027c49b009d124e24a804e8913124c027400f8912003a1e2c41d076e0f12113c39704aa03e4112844708c2089c1fc844507ea11ec2b385590a2a0d92111c465044508ae232822a844b1194112422988ca08a2233c45f08cd11b622f846c9363117c4d8447b88c211ea1b0c46306c10d96231836486bb118c1ae435f88c60d7a1dec3b50779281e20c8a0682df00fc0b7428d80820a3206ac03d01a9024601d809082b700b40ad427d805e09f2243c2570732109203dc487001d01e6048807900f61022526c73f03de21ca525ca4b07220e2436a4a4b90620e5c36f4425884a114423d44d988be1362510ca1d08eb26a42944253832a094c23a45579442155a23ac42708be11d2524c41308d3117c23449ab935609aa235c45f08d520060ca8800924f06b4204447588d2249c23a4a09872611ca26cca0909b1291e2b0848f04d127fe22f89ff08d1291614e8a3d947a013a521c9d509cd14be29f852e892f151424b804e8a03140402745098a1212ee2a884ba946b03c451a44998932013a520c50b0963154c2584a3f86ee1fea51ec49f092928ee1bb83750bc528e605a80ce946f217441883931039150e01e803f042511262a68543089114362a2850c894f154425344ff89fe127e2a9849e946b02b403646198c32185c0364a338c5a18bc0364499893202f429a84b48a03140424b4a318a1a14062a28500945f195432b806c945b029c03644ed81ea01b2106c22709c60d92073c213041a02ec07380d489c7138c276851a93a710a4240451393a6144a515c0ad0299141e2a68506928326241dc89408ac713b427145318a7e14c223ac56309b2118423a8445044528a64ea8554944710ec0f681e686c7119412380f9144608941fc8362944f0c6c1c3835c944b119407c838b06c1288e12389ac8923144c2488521076128862ac85228917155c2458a1f8a460ec250ec451084611ca50dc16d03d111e6162847894330f5c21d4a17831a086a50ac0850261284e156806c936f0afc4db4a11942208ca261c551098506060c0804e9423101c1b64a0f883e11ca506c45f08a611da505c48b0aad27ae231841713d52826248855508d127ce20c89f2940f067c12089f3810a071a2b2c5650a2511e6231836106be0fcc4f941ab88c211e2083c1ab020e08ca502c28b07c5280e16287708a4b155c2ac84e8858b117c2b185670922122c2aa8515058912362468524858b0d841f7846685830b14160801e9403118423389ff93ce27ea4fec28b07a60c1417e81e5014e02424fdc46108a2108c23a49f988560a2c1e949f7857a2782299c25d09010fee248853307f51466246851893eb156428a49d193a214521e2c3d7078927ce221847289fb14fc27e49f18aae156429c49ef935214da4f0c41913c127b623089eb8ac612442aa837708cd27a6230847493cf249c2b141c3880a0ff40e149e5810a07220e1c1ed038511ce230847293c706540f781d49257144c493c5650aa9135629f84d4830314d424c4049805a06040a8815a808b0124022807100fd0f261e48408924b2494495828f124d249614a829b124927860cf8408801310ac15e840880030024000827893bf066c20c82bf0811277602082a700d9276e49c8437125d13362a984cc93b303c40a6446f88be13642708491091a155428c836107de11ba1b1c44706c5275e219830493ab159426c49d38aca14824e8c48b0acd08c611886ea939f12fc2a284aa846308c443444eb84da123e24784ea939b03e411549cb935214824e4c39b138f0b0c1b449c58736270e161836e9383067c117483988c2270226dc461107212442aa89bd09b6122c2b389c188f20fb423449bf8ace21b62ac84da9073118426c8563044a111423b480183f6088a118c23110d51e0e10c826a846321b4225839108c208c41b8837506f220e440082bf06da03dc08287c904aa11dc2b185670922122c2aa84db137a08f43c149bd844e0fc4234423190da112c1c88461046215542488563049e11da118c86d08c2119c2358417100208c411d87c8846308dc118883913770afc08289b787020db239bc4610e6d08c6436844b072211844db837504621cde28985150922122c2aa856708ce0fb4239423188c21cdc2b184910aaa119c1f7836101ee067c118473788c211cc1f9842706c21cdc07b89b9834a08d24dbc9b9136e21b41c8844b08c2090c23b8567091614542b184910aaa097c4dd886b08ce0fbc0cf836101ee08ca4ddc461046e11ac43549b986ea21aa4dbc86d0722112c230824308ee159c245851509b609643e480f906c20d7c1fc8447045526d607b89b3833e090411949b1882e11a24d7c349089e116e10c845a935b118c07c82269357139c4d4c5650ac50f8e216816d07a50f861f0806b07c5) (q (ReplayFast.packedGroup 6 0x1e8c1c687ae865300d44508039117a00dc45883b9078e23241048049116a22bc19488c306460c9c45d8afd11390ee601b88b1007222f410488b507720cec46180490b9622bc19488c8877322d401b88b1007222f413988bb009222bc2e588c906520ee446185c5064e2bfa2e5c185054e0f9a194c64d08aa22ec2e5832915ff07fc44e464d88aa0ee43264afd83fe0ee42e241a9835208ba57dc41903912be60518a0095ef0c6c1b24af584b6121256ccad90a8d2976229831b14b92bce52b847294bb0dd452e43c388ce27f422b427f8786115c13f8345067d2bc62ae8515087128262298a0895df0f7422b43af87160eba576c9e907ea088a575c4590a2214ea521c0f9150109a6521826895d3107c208830b08712b9e1ea81ed08752b6e20f844b07ba213c4f4453995b615aa28ec51d0a712b96551856895c70f741da4ae181e62b7e057814c95bb107c1c4853508e52b6e28a843a95b326a42394ad7847a11a24f7c3c1134d213e4f78438846308c44274ad5826e131a569c1d302c5055e0ff815695a30af42198a8485cb10b40f342dd85ca0ffc16e4acf835208ca562c28f04e202f456282788607100420382e085ff0bfc18144f584f213d42524acd87d2019c1ab4acb81620c624d1c06106ad0a3614689a294f3019c53c4ac98952127c03f4a678702299a563c3fd08060b82542c41915092b1627a84b8958703cc1ab4ac181be2ab255fc9d5157b139c1354abb80d607e255cc40f047e11a255bc42d02da0f3255ac179004a00d406c8180956710641714ab1816a02f2557ca8901792ab605b80bc955714ac25e84cf896202f225bc4cf096d131e03784c6955301bc0474a9d953a12aa263c08d155212a225fc0b901fe033c25f84c69553127c0404aa793d226fc1114aa5830e056a509c0ad13b1013e0178a12801b060402784c109a2034400682849547144422c4a638726298a2a7c44b08b2153c2a3852f13520ed41f689e8954311141114a9f80e6023254ec4bf019909ce151827294f714442b4411586fe04524e5c1ab0ebf272c1d8433584fe0cd2115c42b02d60f4a08ac22b107a08ac53d875f091a132c41f824f06e220b41d1832d075e09044d980f7022204540a4892111a6036c05a823f01a22a6e05f8a91896212f23afc3710ebe0dfc41f423584b608d2544c4a309692a060fd8239044929e603081f8937309644dc434f83020d3a287c44b08ed0d3e287834e834b09640d2421382da084a539c0f915351d7e127875e890f105c236447981760352115c371090e11e442a8a730fa603e41238a2506be0fe41f98443088e0c6c11588230ac60e842b7847b10ed29ce23c848706e20e0c40282b9136a0d8223cc48706b211e45398a91074529ce23c848706e20e0c53c8a73063603e41d087a888f3121c54089b508f1201e22183f306b911e61b88361057211e41c188069503096c54080f7046b08d42028a969503121c1b8838314e5121e1ac83710a322a2424341a5834a2a044f64a8f833e09041174a898ada11c412783a30ebe28740d5886b084e2a223afc56d0abe06ac1f68466890f14642af84870ebd14f607c82470a791d7e43b837110ae0e0c3af44878a32157c53d842f090e03e43e98383151d121e28d85630a6612041218a9d0fa61cec24381fb0f112a7628c855f0a36158c1c1853d151d2a6e11d824714e12a662178a9784b6120229ec23b0a7929f62258a7c952b10ac14583ca95270acc1f54a9186e20e0c549847901f21e6c4f58a9095271f5442b8a7f100d2a463ea87bd143a08c414583e30e2e2a2e12b8a8a951f1ef44a7879a951b08f42964a8b884e06aa544c28b07c61cea299c4310a65121e1288195090d29de53b8228950f066c0e34a8583361022541c0f9045129ee12d8a7b090129ce1d08a728ebf253c235823f0ebd2a0608d823494ff0ae45124a7d88ce279c23b42fd88560bf253dc405046a046c1174a7986e20d741af82b901f20e0c3cd47378e6e11e253bc3f906c129d61ea83cc94e70d841af82b906361f82538c46f044929be032814c94db0fe41b24a6b80c20c620dec1bd081129a61f78466942304145084a67857e297a280c24714a50c46280831094cb14642b6847694c7112c52e4a618826119a17ec28b05f926f615f89bc94bf106404282e094bb1cdc1ae83ef07e6119c4f3847294b70d241d74a598a46148450589a908ce0fb42394a5793ce11a252ac1fb047a294e2348a5194520892527c42907a60f2c0c283ea947327d41ae4a3584f213d40274a27926224b419888ec940301dc04849fd941615224f6c1a5045d2796161837f06d127361b982b90a3d26f61be8368932307ec115494f86f224ae20b84669003105c1bb85531256119a2acc33706ad154e18d83770aa30ae41ae454d882e0de4500454b8692115a2a2c18f07d111fe217847e80f7021c03d42ff88060bfa146c94f07822642139c273051901ee03d84888a7f10ac4fe420d88ca083203cc03b00f1039e2a180e68a7b117c4de4535881e27b2243c465139911862308486884b1184212452d88ca2002295c0351471149e0c68a348a3f118c51343bb88322792000c29900010ed61da83ba87870edc1e14159804a05620abc02502ad09e6013827880ff008403f408180420202041c0210105034601a80d0819f00d406740cd806a) (ReplayFast.packedGroup 6 0x1d2c3e5823f0432112c13587cf04861f2424146a789161ec41bf87c50d4e271a5d0c2c306d91a9e1c286a70f76122c3d8874b0f961f3410c823f08262e8423487cf0ab60e742888ba90f4d1f26245839f0f6109ee13d82be8e2b0bb4204448b8e2a1e643dd87c906160dcc353838b0f9a122c5d247158f762e8c38a4ba1849e26ac2874b6f87620c1c1c18b6e8e2b1f3438a87cf175a1f2238ac7cd07061c5258fca8915611c5615e85330e2a297c3e483071742103c4f8c9f116cd0ac61588b1e975b1a9c20f8a390ace282c5d24bab843211625d4c34908b52e9e1c68453141d2e9655c874a97470dd43e64ba194c21f125cfc06f01152de628c8b78953b0a6c54e4b9d816a1262106c255041929761c48a5c97370ae41b982d28fff20141ee87fe9733107421c4b9180e62e425cbc6ef07b61bd25cac1950445294611d8a5108d52e4e55888d8972304dc25f4b8f8616104421e4b47883e10e23d2c5cb0ad214443d283ab15dd142606d8508844f05445a3420d844e26fc10643f387e60d925c6c40703d12e2e18587a497130a2c1a14b8789da295a5c2c19517051b661ed86d89707088c514846c85130a241e942e3881e119a0d1c02f00520b8a0b3c1a302cd2e062258a0e93a32744504448183f60812202c42f0901071e20281c695db26a44ea8aec8d830e4c360484787ba211a15fc381057d14b611e852c96ff09445464b7d820a26ca26dc24909b511564bd898108aa25aa5bdc36902360dba56dc1051389038e1cf8ada8187038c0614b77849a2dda5bcc55f1255203e1cc880e95772aec3a3823f0f812dde21389e89687107c2078a568a5b2d0c2964abb847608e43bd49df80ca2aea218c43113bd2dd61cf847e948f0864523452588d614941354b7392fe22dc0a188f49487091c5214b7187421b024f9c19b13e52dbe15e8a5e95eb10bc57a40cd816a035c0664b6d83920b8a5b5c19f16890f2e21483ca967b07bc59e4b69848a08e410c8abf15892d9e0f78b6684d308641344b67884210f25b2c38509092d8e12382450d1905a621583ca82cf05a40b34b61853e125a5afc29f061d2d7601f804107a52a6e0f7826c89ff13fc18740cd953603325adc0b7017d2d661ed844d08b12d5e1db853696ab0c0c4f94a7588660b0c20444498a3a10e21fbc3f70891075626a851503aa10ec0ae8a7496a710a41e641c987fe101c0e44b51805a00a40e04485886209742424b4f857a0b825a6cb4d0d5a09143454b4d848e092c38d4b4b8dea07bc3454b4987ba21ba59ec421087527b612c89ec96631bec10c869e85130104144801e85cb05b41724a0d849e0e645064ae7849e0e5c23b4a39849e0e5c0d541e794120c6c1c98a390acd059e21681e715ce0f320a9c1a302ce054a15fc2bf010a2aca29cc5390896099c1ee8ae595ca172a29cc41f081a172c1ee8538944710b455b816d07aa288a553c55507ea2a9a106c39701f206ac23b83f507e6110c1064a1983de286257dc41915f62a940e34aeb95d610ea52bca5713d12a3656b8a291519000e01a8002946b0a3c51a49a3826e268a597c177165d171604c8b30877317141dc4ad5812a2b52566c2b31599001606d800485430a8459e4a6f81ba29ba0abc17902ad04561c28114968f062c0ad48c38316230a571c40d15c52aa604a8aa88a57035c295432980660ca2134c23903de09a2523c23f03de291c55c4b4584b608ba134c24504d22b125a1c5630ac211aa553c9d5044513b61f683f1154d13060c684ec801b10b41e74005866202e40684003801a001400184c0968310cc1804b3f81c2125a59ec0e108aa0d4259dc0a51401293e52783e0961312cc5564a9d882e0ae41bb82d080f3029403c49a3961202e454e43fb80ca268a1dbc3b7083a0fea59cc39d06d12cde2078ad6814302d40504ab181ae2ac227bc33d01a9133e26784f6966b0b34599c06f16652cbe0e98b2e9667025404044c18982034213cc271051e09e2598c2cd15a92cbe1e08164965b0a94079855889eb0b2c27a8b0483970acc59641c1838210040e54b2d81e62c02595c0f516250a16138828496530acc1ab4b27816a035c1968aaa960b02745824b25813a0b34591c07101012c861d08ada963f06440364b1d81e62c6e051814c898f025416784c68143035c05040c38186035258cc095098d2c5e079814c811b01bc04a808c814302f425784bb01412c562cf859b00d92c4e0c8821a96230abc1ab4b0f859e020251ac03904e228d2586c42b07992c0e19c8b029617074c0454b09826e2a7a24cc02309312c1e01180df053a1262582c2cb01012c0e0748478960300a4054806c95ff0b9c178840895fb0abc18c4047897e03fc02384c909460202262c28f04e20a1413c84c509ed2b6e2178484958b08e4122852c83c70e8423f41d983b2078c2044ac3816e2b12537c0b703fe02fa520c06700d20f1c1f448c3855a0faa45ec0e90672035245dc0b7116b037c05e8a41069913e60798a6f1585001627c8181000a0a12458c1fd01ba02fa457c0d7014302d40664075814201d4048489d80e201fa3d7c4b5017d01860318061043501ae034806b04351e962068ada8a13033c284834c8f470e1c18d835e85ab159c4368224856f01240f34277882a09dc15b82d48c9b040c080801e8b97107c22589e88b8b0e4c1c487a48773))) (q (ReplayFast.packedGroup 6 0x15a42b385111416115c530834506e20caa20ac05b00be17942f784150bfe0d5c1a285cf0896181c22b85471352161c50286308b0f173c50e83970b0d181e1ea83d9152a18c22ffc5cf00b60164015802f00ba017c19583710c7624ac3c385550bfe26a45028631080e2872073c9b9140a05b407344158b9e17942f78389082a181c3334415882a107c1ee830b109e2e02303c5cf071217bc225847100ba017c40089eb15ba28741f586068bdf0df42f280090bde0164016802f00ba017c12983eb06320c2c4a0899e8c17110c50745e58c961794316460386162bc22f2c61306fa017402f85e50c160f9c328894f0ab614442a58a050c05185e1c48b808c270f54305c62d06fa1794328894f0aaa26a402d805900ba017c20385cf143a2adc321437d8b9e184c1ea860b06fa19441ec8ab70cbd0df62e786130c160df431683dd0c690df62e786130c160f54238837d0c2e0dd43c3861f0c06191c54a83db0c85187e1ea83dd07b2181e3038a950461185e30f83dd0c2d0df61be859a8c170f5402d802b005e017c004864b0cde21cc32d8a950c160d5c52e832b06fa188a309c05d00be0fac02d802b005e184c004866f07060cac4d3835706ea27243114613805a017402f83eb128600ac47185cf089618a433386470826184c2e446298056173c02d8059005e017402f86290ca20e0c1958345080e29ea314c2630b9d184e10081ff10b1173e015802d00ba017c29986730cd6184c32a83eb0c5219dc2e788e3128608040ff87f7149118a62998673089a2adc331461380b6016402e805f07ba28ba2cdc05b005600bc02f832b13920d5a248c49113991606207846c86bf28941fc835e896f01bc04a8ac9173d11764fe845c880f101c1c289e4880f101c0368385090a12dc31485810722184a25bc40700da12dc1c284850b360e2c31f44b7872e0e242c34407870a121401d8041096e275c161862b162a0e2c32041eb807e00ec203840303d512de020803b007a0e144eb82c3068612dc1cc83970bf912de2bf83930b0507760ee81831095055e0ab84b714dd2d1612782470e392cfe54a8482951303cc5444509865e02e409d85089513024c0a64a3195122c8a4e3c2950301058e05289c6800f001c0b1404f8322013a187c29d061e28c41a64aeb80d22c6a572c0a9162d2a8e0578a7181d60532531c0e515bd295e06b8b9c947f0a4c59f49ff882627fa23cc0e508f1187630e863306ea1982516c49f11392806072814c938f077c500487581362272041c2cd010521ce1ec83d704a521a607c838b06ea29c2430c2390fb11d4e11f823b0ea5216e410885c90b32ebc22c416f830a05ba429c41706f211b241dc66507b219d2417c373108920864108375147d208641983790fe1206e1578a2c8fef2a8c2ad47d187160d823dfc23b08d91e1e18d8a628e97105c1ed8af11255136616184d88dbb282c36e426588522d72131c40f083e112c132874b04c2098c575474b84ca103c20f844b0b962b943a5856a84cb103c13284688ef30b3458c44bf81b612fa0d1c4070802068a399c7330da60e44421473387120e2c37d425384a61f442188b7d1075094e218883b04a61bce1bf89c884a721cc129856714161bcc11e87868de7292443042538e6621d40048821071a094c12a86f28e730e7c242473388622dd441d4431801210c41c4838710ea078c41044318f0e00244398375047e10c423585550aca2a643e889c70de510c643a843110ea094c4f3846a8dbb0ddc49544d9885e0c12218c24f0de5094e0d5847713f6109c22988690e722814410400990b2136440d882f0fee216412986dd00121efc218877916fe1cca3fbc0090f7e21643bc823d03f61fdc20b8253103620bc161839f06de03dc28086dc90a3114423d481b90362162425c0a503f1206e36e80090f7e091c07c823b0ef207ec52984d9881e214a114c4d9045114fe23c812e84a7214c42d840f00121efc3bc8b37047a155412989a90e66107c20780090f7e092457789fb08a614fc4284639881e11a228dc5190ada146c2b18ba28a7f281440d43f39352159418d839307e62822083c45115e5002642582410ef218e400487f7082a2dac42d86dd049e27b4399842710b208fc4ff89731492295c428855508a626a440d8a39154220bc1c28107058614fa004c19f00122d1442d400990b2067c20c8779082608fc117824313fe00244284a6594ca0d825dac44707ea0fb426c8222970f111c221823b154f0924276c4ed170e2a9c2344bb3861610445b349c781f2271a1afc0f91506111c1af4b6d88322db25d8c31b01f20d922a5c44f0a9509fe226827e975f27f42344bad847609244ff4aef8476092452b4265883e112c2ae855b0aaa145428889a90876116413285ca8e9714543a54a7b88962e0453d8aee9753112c1248476974b26a45d1c24913e12a86213824d035529ce1c88a8a85fb279c0d5422b97120a2c17e822b01a60b024f8c1ab08ee0fd455049c786be111c53947cf87ae1bb23e6c41f03551f2e24683b08f9329e451547c593e224aa3ddc3950aa51ec61eb8b988f4f0e7c4e1418b854e062c1f547998abe14f23a5c26708750f0e226840f07b60f0a353c3db07ae2192245c3811391120e3e686a709161ec42418799137a1f2c225844f0f9e0e743d344838d4e1eec4a78561091e) (q (ReplayFast.packedGroup 6 0x17261b98b32805300ec0144017802e0242268c4d1094900560fd8239002916de2888baa8863091421845b1814a01b22d6c5ad0b621b8440f8395106516d64df87cc8b6700fc0c2806c8b6316c440786cc8b630e5c36045af920e243421b89128b5b16b41c8838f0716205a2d6c5ad0dae0e1c36545ad871a0e2435f436185720dcc1b045a388962eaa2cfc3910f99165655f8a808b1b07ec11c82228aaf0ec42ab846c8b17044448c45738bf619b418586408ae315543df406980d229aa2a7c41106162e62203c407174d14d65ae865c8a5f0e341c488148a4f0e341c988308a1f01c407e418d831a06240e044e7816a22c226cc095113912de09e84b6806308f401844c1873608aa240c38908ea11dc0d58519100d11ee19c80c288eb0e242b6850f0f9a094a223c4470449118e38b8a050f511186211885088af0e1423f44398f5a209c39582690ed510c656289d509ce08e4136433f939e0232115ca9513f206140b5828b08562d74115833f1712034c07482c100520c12212c40f03de13ac23641c9810a072452f43ff971a2d02012c025004608f424043e7848227b21ecc23f04761d0a014c029103508ae014822a851300a414443c5805213021a0c0290c990bf60148526858300a416042db8052277200fc029003d01b6014806c850b0b3c2e7402781b2009a141c3fb15f90a0617e863884af22b40a088ec8463105c3e241d181e215ca015c1fb0055070e01c8a3e811310340444161816e22c20afc28f0509039e12c80e682af0e7c26c40cb84a22a6a044c41d1431009e0138a3480f7248c49b8147115900c6505886d03f62b5c1f88222802b114c55340038076010417f8385002a000c1d182c306022d04215803100f618dc2d8823104ae10942b38a0b0cd2168c1bc8a670bd901ee00a8003008200ec17f83a300620b0c180842b1682014c028805500ae01ec30085ab0c6611842b585670a5e1454505863d081e11a411b8a3307ae0ef40f38155038501ee020803b05fe000c1d18a670076010400a82ff00060e8c1618b410602106c03d8385143a15ac2b38a0b011214542fa84110b7217d41858b6681131144207894f14ce0db40828aef0ba501ee00a8003008200ec17f83a305860c042158605174e159c5058661129e299c2f440318b1615fc020803b0586164c5d3856b168215dc28a8bb314ce15f2001c0310006272400a803b00820bfc1c2807b0bc2189404483790c4d0226313844b14b20ec4185862080f700c4001807b00a601440a6893480f70dcc1ba85f48063000c00a858b0bc618dc4e486150076010417f8385083e01ec2198b4103d6090c5ae863308a200c423d407b9392185401f85ab00f627e4319407b84ae1094018c5350c79000e15e8031008200ec180842b08360ffc16d82751682272400a82ff070a000c2c685930b1e16545108ae280070cb4001807b0b6a16b45c0847515c501ee02b805507ce2a2c2b5852f00f61914571865c80f72a2c2b585150a6200ec228808900f6193a044c40d07ae0f1421d81cf118901ee1ed89a68007015c02a83e7008200fc01d803d0c4216c411886490862095c1ec8993118a266c4a888ff0a9e0a4404c815f01b2000a018c04100760af4180842b07fe0b6c13a8b41002a0bfc1c280310b1618dc2d5863304ae10942b5852f00a6014402a805714662b8c0044031808200ec15e830108562d044e4801502ae1874228805300a2015402b807b06ea18842d486190062189203dc5b90ca619a4338803184ae1e9200ac0310bf600542018a5e8063005421586650cda10cc2dd85710b3e190418581d11392184401883790cf100c6020803f006200ec01e88fb129a263c45f80c9019605840af82810506022403d41d1802a19b42088641061610ac33284330b76106c01d8041007e18ac2318373057225344c788bf078207445ab8438802b00ec02082ff06020af416185fb074618ac33c8029008200fc0098011002a00f41448341068a199433a844d0dba195c2a4883b08ad0ffe1fe83ff0601168e3348a610c91168602980510299055e2c183750b2d053e0a781568b230bec17a84088ae701840a6448981462762158c02905611056010809509110196032806307d10d8e1c8875f0f99068e011802110f90176088810f017611e457c807713da2724084405b81b6033a02cc3ef08d900b62b289d506c500ae11e8b84805300ac01685b300b207bc014402d80ba00a402c81ed005607bc10c85b7047e2ae42b0848f082a168c0158573048e09aa014c05903da00a401685910382016c02e8667005616bc014802d151a14b4205841706e207140d185ea8b2300ac2c885ae80b709042eb40598056016402d45918496164202ec02b00b217242d081ef00b701740fc805b029a2462275c4eb0ac1173e166895a8b370de4185899c8b0f0af4559454788a60e34579441584822d42203c9e705c50df64ea89a9072209544f8432b8ad614545a341e7883e10ea02fc03514ad00be15c837703cd00ae02e805f07d60df401585e50bde173c225805b00b2017402f8407156e179c1ec8a1d0a8e17ca015c4150b0e0f542f285ef07b217fc02d802b005e017c195859b06ae2a5430d45ff8bde17942c383d907aa105455b837f0c35161e1be805900ba017c1f58319005200bc44c898d0596267a2a3c02b005e) (ReplayFast.packedGroup 6 0x3a4094c5f302520c941e5413995c2009c1578acb067204e416381b9010a06b457f807b098d04e619d8339004e0abc56582bd03c600a40ef89d6825f07d412f40bb881e11b42ae855f0a2a123421e83ad083e1b82055c41f083a1bc2053c0a7015604e409e88a08157228c0a088e4814f22e447b81371215009e18f802680ef2e5c37c4063958e0fac1f0818507a501864ce8995052209c2014c24104bd009e1b18029004e0ce427a865b163a0bfa014c02709ea0ce40308afd014e078c15780ab13922b8401e80290176197403d822d04be00641604061810a0c5c191852a80532b84193812c804f00a40308063005201dc1598355004e045c094812f0c3a06fc1fd412f825e24042f688de825f272431a402796560f540138113068a2cac31483d5125e23b43378919123a234c21a817b00be0c340e240278c520d1409683250bae04bc1fd8337004d071600487f908ba1d62097c6b90d76193434840ef956212bc25d80d080c700a40e2806182462c740798b17023e043c1a9806300c22a4c323812f01de198a0e2c02900ee02140e240778cb600a61578ae1005202ac57e80a7126a272431a861d022601da014c0290252199a014c3630c32045c1aa807700520bac0b8892d11da24e4444891911a60a5430845f38c9217ca1b1c3e1152606144fc4281849e0d8a0e3c41f0501020e04e80828307060c0e3441580661052068c0d701a117fe0728a2a83ab10840ea435f87160d7a2dac41d0e95151612a85448b5f092c5a245458b6a0892295c58715f9131649684c5125113e6004885b04c61fe2097c12f01de17b447e433f912a237c4638901067e14aa013c91d123223b4496892902f6009a263c8ad16322222077c12f0b5e03bc3358aad059a0274518447d8a5e2112224cba1074507de22483bc838b106416e8303118607120fac1f703ea01b222dc1050745019e033847e87f72414476813b126d0f2e32489a71132263426388c887932ae44fe845a86af192449c41af856615120b1c099013e22ca074c8ed126e050c456409b813602744b040778c36181c3114067864e019c07480770232058c042807682c70e7c03b80e9021a0a0c0b1863107962d4c0d7865a82c70a0c0748077021a045c1c2834500d60d5c00e843f0b360f2449a407780ee0e0c191858680ef13e4338847d07f60a0c0748b030ce601dc0b182f90122079431483d306462b342ff467381d22c0c27c82830c3e186a338c0e9160601ac107466f911224d4166892e85bf0af416f466b81ae0374479463d857a2d02074c0e9010a03a41c1863d0ccf0c942c3463d87060af40968b17062e297a16fc41905c20c7416f4619810a04b21e1c6d900110d5e4cf898111c625c40fe83c281d30d5c1fd8b1700d603a430c43c9803a15641ba83c88c2b178c2fa83730c4d178e2f1863d06ee1852331c8c1121a04dc47e46198c32246232fc6b907b61ada138c271132903a61ab80e881df222c44c8437112503a6074828301de2ca408f865a86af14cc1ab40e9863e03a2097c65f11a903a607484f9025d03a614180e88cbf238c21b88dc81d30e7c1fd8b17025a06fc32e861d01d22ca432d465d8c6a24d2323c99d12ca10dc4d34591963222ca0dfc075037e066c2c846358c8e18d435d83750d65196e4ed89188caf107424143c987b61faa0ddc74306161d1a0d7c1af03760f220e3c1db03f1063e0dc892681eb063c2d8406b81ea01aa0dec3fd038d06c60d881bc86af29e44ef835685c3106417043c387860024185876087870f0c32ac76306161dea1e1c6550eba19441e1465586161db440087668ca31d8c3ab83750eb1193e0f7843080d701ac1ab455986ea0de43f6412f825a06dc097429f881e2bc431c401d8d4e2d2442f401980320072033c2b307d6293c033855883470a7c0d146298c52027c04d88848c9b103c22e46498c921b941ed86e28ab30a942ac464b857a0c02323c6b50c8e1b32324c3dd0f9d007600e81088c8f0ddc36f463586e60de436a4309861a0c2435a45e78c6a1052220c03f030601b20d1c5e7119e068c44d88cb10fa233422088d08bcf026444d429f860e187c2f38ab1096a128c323829f1236220c59a88a68c8f24cc4558b35110d179e183861f0bce227a322c0a31401190e17c895e8c7f22cc483813711e118ee12b89228bff234c49c891502ee17fa21fc43f0011186e456888900de186a2d8c03b0b6118d62538aa88c630bcc1e5462d81e628aa14fc29f02fe017a314c881013a245a160c2c113ad188e45280951101187e30f809d013221ea30fc885012a22a230ec905115a04dc47645e78066008c43f88eb11d2239c59a80dd0bcd110659a829f006a03640bf8a3c887f0f6c42343ed88820fb421f461b9112234c03f88ec8c332484309c2671239184604d805e8c0f025c04d887a81a302d406845ff924a017c47645fb80de01fa2f9c8e30bda240a2f7c039138d02ae05583188bcf179c25045ed964e0d5a2f5c52b15222ac227ac2a5067603a41ab42c985922b0a138c8951316243c038827109e905ce4a3817312a9179e0bf8b6088bb08fc10c845d08d101fe58f807e896f074c25b45e581ba12622ebc5d70bca225416488908bcb0b2c166898a8baf262444982cf1339174e1b98a7e8b9f03e42b289d514da26b213fc3db04fd0ac607880af0561)))) (q (q (ReplayFast.packedGroup 6 0x2b7c04980a312c222cc5228b34831325640e88955023e09844ab415b920e255c445834309662d6c0b0820112aa04ac49d8189159e056a1a1c4a111390cfe04d889c866b258414e8907023a222c04d8071059a13fc040432f82162352195c11112c90c7e5578b34862f043444543158276042c483430d864a2ac446a42ff86b601c425f41ff91e20cbc15741e1816a2ad40ff87ae8353064416d40b193ee100c12082ff035202c40c3c38314bd02c650381e10482067c1dd8187016207e217fc19f0482021457d42fb85f61f8c40480150ec10bee12482ff05f6159c3b0803110110bfe1c886b885f709240d589fb084e200c502872082930e5c0a442f584962a6a003c4a7092a001c04542f186ce1872170c23b0c72158424780ca85bf275407c8247088e173a03cc169008201e216cc44b16850b061c88255047a0df401885550ace20e2119c7dd04661f9c54c87550fca08fc3c982c103f61ac412388690e721f6a119c7550fca1f741198793049200c42b387e10b3e1ac2119c7e50fba09040cf86b1072227b41198b7d0e3e03dc3ed8a7306ea0b1216bc25b12450b063c9871f048a1f9411d87df058213ac52442c18e3e07bc3f0427b941618e20d0c29d052e258c191895c803f26dc080827b0342007a15bc2d905ae1022157c0db016a2aaa09cc0f702710a5611d823f0e990a2e1ea83db167d09fe12485ca832b06544c84271847609c2076c0ed142d09f60f7826e84e300b42b8425784fe120a0efc23903bd076e1b981da822f0e4c08b4139847a04e2116c23b09b5016611d805884231084108422986ee27ac50782b908862de41ae41bf847606fa108c24513c5083e2f1861514760de42f041f788660ffa0d1c6e104921a920b9c1a302e5056e0ad81c083eb25f44bd83ab12f105be1e3816e831b038406e88d680cb06341e3806483d314444d741df889608640fd824915da2af20edc387061612420e2c40d03ed045e18d811680f305a4586828700f106fe1228424837314642af8486818f031c19a41b792f623d4197897e835f107c14f402b848a00aa019c0330bcd068e0ba817b128906760bd80970bc906361538a410b6501a60348ade830b05ec0be8968825704ac11d823f0d1d053e0a789308307066c15b416b94f210cc53c8a8500d1053e49b83a9125d02fe06f80be82830b6438a413983f608a209ac515171d04c619587cc825f10040f4412988962b6422c4117883e27441b240e984921aa2017c02f142203a40178a11022e24d449080bb018a0bbc1bc83d915a2021412f81351246030c12b84c6822f045c568825f169a248a08bc0c501760ba44908069022e04a2095c6ad04721a72094ca2702561eb208bc0c30a7d03160628934817702ec49a401f833a007a089c44906d5031649883ab125d02ee0948936805f00bc052c3a30b5a2692017c02f0b5a0e8c4bf402f818a02ec089811710b6029411f841f0ca21d9c017876c822f0214098845b0b5a24da089c0bb018a2074418885d10aa0c6c1c9841f1412159c4fa81170ff20ae44da8364818b248405d80c5025224dc11f811306f20dd43ab40c5818a04b61d18936822f24dc089c45b142902ee05d8934818b14bc096882a8177044c05d81170f6e1f643d683730a4e1e7c49087d908a60c6c04281350262031407b83f30a6e1f4c20f8a0f0ace27d41b283ef056a0b841838317062a10f4036818d0c25045e08b8920825b0e1c23e41178176044c0958129022d04ae11c876a82530e94498411784721e341a483a31341044e05d893506ea044c490823f0e89044e11d8920817724841d18937017608ec51b40e99576248205dc3b90f85029642a882d06ee1fd2048c8f912060f0447740278722009a03dc03b00820bfa03cc16b003d01d64ca89ef12a501661ba805880c70924126867c80b32e1c12483890902146c2b3835d14160162030c245172900a62b38480804f0e24368401b804e006c01482fb05ea063a014c01b07360cdc19c8029004e18b403c832d0c76018408b811b0226018c31a833e80c318b431d862d036e0b7c31a8075025a0c9403040758c3e04ac30d401b8052009c316807906a60d5403d803b003607d459d401b804e0d541a9862d00f602942208a170422009c316807b00760d541a981f50676009c1aa83530c5a2c8403d85b1030e03d454a80a50882285c4f280750122090416f801b04fa02ec095812900c2175c21f84f8817718b41ab85af11b6252c4b6893f029e242a03dc02705fe01ec14581af06ad00a6013862d00f207b411b834501d20e1419c833707420e6c01481df027218f41a98355035e02ec08d8003025d02ee30e89390c6a197c03b83c3061602ea074c0270c5a01e40f1802903be076c17f89f9067606bc074835680c7044c08d8027022e18b419b833906aa285c1a9807900c6068c497412f845a04ba09cc1e103b60f4a094c935125e0e9c49b407995c2009c1578079164204e40588307046e05041c282ef0c76060c1b88355088227e4094418383da0d1405d8597078a083a0a0c027055e2b2c57080790272050415e80270c76060c1aa8383025306bc0944183851610ac182414185d60d0a03cc027055e2b2c03c8ad114f101e601382af159602c40c189f902720b1c1968ae1070606bc03c8141066e0c8c262407983be0bc40dc80788283) (q (ReplayFast.packedGroup 6 0x5640ad82390b9a04c411b824716ea058408f8391083e06ac18381630ada0dc424683b3068a007c03489c9005d047e0ac815b14ce047c09882390ca904c611c8788823f05640b0815b02560e44127898304be066c53a840b0472047c3bf813107ae0f5455b878482c70e444e54161828a1e420adc15902b62dd43ec415b957604ac0ac824f07221d441bf89c90f5a114c23b85690a2226bc3eb4159847608fc2de8159003e1d0a0accb750ea604ac11d823f15760de4066874c828b1d4c43041418ea61e42091c5cd047616f200fc2c313ca0afc533801f0281047e14a878881fb1e3407e874f0012047c3b8869b024603dc0a18b750f1d050e1c8822c824703f43a7823b0012047c3b881230f1e0df42aa89b710a61d82091c11f16ea1dc208fc69b01fa1d3c11d811f0f1e03e409182df0aaa14f423783750011048e1ca81e30ed1047e07e874f00b2002208bc7bb06ee06e207ec24101fa27b438440fd801203f43c6869b0f1e0e4453989b3016203dc0828559140503f634d824b05ae073412981ef0f92001207dc3890a2e15ac305835c81e703dc16240d981f20e2c237835f0a321e62069c24f048e1e82068c2471501033618582808137288c0b6842d02ce069c14480d30425003e00786db0dbe026c3528697157215544ea8ac515a21a12007c6db0dbe026c3528697157215544ea80cd019e1b3456286850d6a18d400781a316ca0342007c6b515721584247855513aa156c26b855d09fa026c352823d03f6103c2c48585170608941fa8199032e03ec06c826d03e607c40798203040a085c249849f099a003c43a827702b103ce2f2826a81b30c2454e829e81a31a1436f880116e21212067c37f1741033636d869701361a9436f8ab90aaa27545628685047a07ec20780f714a614cc0d1409b84821b6c04d89c0817f0ae408b409b8dbe1a5c121823f011e096c370408f85b20022037c267000900de0fc800580de24640028037013618fc0518a70800b246401b809b00de18fc47889070912255409d896711aa023c445812305f2255c4af84e7095e12ec0028b1d12c5023e46a8919006e23c404d806f120e04ec4b3863f0146023c0938b1712ca258c56084b505de128c5928960811f235448c8037013601bc31f88f1091225544ab84e7095e12ec48c803711e2026c03789070276259c31f8b1d12c60014321406f92320cac48c803711e2026c0378967028622cc18a88d5016a05144ac848912aa2be40f2894501b205cc0e6810d111602f425784b90976125427280d102ca0cb4199838f072a0efc4af837b04e60bac142406f923200dc478810b021a2354445808f116601bc04a807e811f246408588d50b16259404780bf12be00dc4788b1d05de258c4b0829306620eac45a408f811e246205fc9190b16023c48c831712ca246417c88b30216235448c803711e2035c18f81628137246401b88f10136258c06d808f019a23540798967023e0cc44af80bf12ca03f4483810d05f2222c067830c81fb246401b88f10136258c06d808f019a235405e84af094e047c198895f01e603f44b340bf923200dc478809b12c6047c198895f01e6259c088890701fa02fc25440fd85f203f205fc919024a222c09389570222241c06688d5011e026c4b184b1093602fc11c850e823f033446a89190136258c01b82af11e103ce06688d50136258c48c803703fd033648c80eb019a0982067c919006e0622066c919021604844b2809b12c60c1c1d58334813724640798adf0136259448c812511160444483812111aa049c4ab80cd12aa058425a84a3067d033648c809b12ca04940938111006e23c409088d501ae2764049815a813724640798adf0136246410f89611232026c4ec82cd1232028c2c8409b92aa047c4ab8919006e23c40668919011e255401b88f101b207f408e810b1116241c038832f06b60dcc4b381a1065a033c25e849f0b92020445982ef013506861ac83a300ce0682197c919023a222c085890700e2023c07980ff09920c94251895d160a098208fc919006e23c44aa80d9123203cc08f812315be2c7446a888b011e0c364b0831f116507f648c80f303fa098656f896083fb246401b88f103fa25541308957061a0474066430d860e0dc444582cd16aa1ad2130c30706e2246401b88f1021e048c483888b00e2026c16680810d6a128416e84b3061907f648c803711e207f4091811f163a222c46a808f1166035c18f41fd860e24640fe86b5059a087e10f888a83fb0dc448c81fd043e0b741928132843f02a44ec41fd86e224640868b5483430dd437a418991e20ba4198895e82c70ba44b040fd91660ba454f816312c1033646a81fd0199023e01b88f1017202d41978906806f00dc46a802301ca191419488b3011e280456f80930152081c4b0888b12aa037407e8907022225941058b3502e612840d0849681fb191450088b30152222c07e84a109b103f601b88d5011e081c4aa80dd1611023e32288b312b200dc46a80e5029a2b7c04980a912c2222c037808f120e02dc09e80fd12ae049c3bc896481fb04f410f826101fa25542648209095a2c2c4a2408f80de2564088810f12ca255c59a8261093a25542538209128a074c0474183838206f40c1403783a225540c4811d064e0484105888b12c625944a2817301c200dc01080e51402) (ReplayFast.packedGroup 6 0x1c4b5800b007a049408e890911b202dc4bd804112ae2b0425c84fb01ca298c4bc81f501320a8445b8981055a03d2020c8d90086012c0ce809f008101ce1778978807b25ec490803d111a0474005890911b202dc003896b01c201cc4bb8039052612640bd817912ae06cc49e40738016242405b89210152001c4b580e101ca0be40b38329093205c40bf82db130100f6003896b12f6038449080e5007a25dc19e816709ee030c05988d9015a03b424c403d800e01cc005803d121101ce00380ec807b25ec010896b03860d0a005c00712d6248423c8b0302160cb40c6810d111a017408888b7012a298c4be897b12f207d4166830e800f08244a4820712e6062445b800b121204f403981d31242025c04584ab09a605dc19484b7111a047446c80b7007a260400384af15822cbc4bd84f512ed025e04b818b9426255a01ec8d9009e064401e897912f602645834177924203940bb8b131301002e0c488b70652248407284791606042c086833d041225ec46c888d12ee252406f8293001605c410d400b812a105424c849500162b4a0c4c6451241061e17c88b681db25ac0bc80ed127905b625084f104f1059e14e816585d225e2076c96b02ea05fc4a48227130102b601c832905f225da022c09d012a01064bc82ef116d00064bc888d01e202b42798001130206a402080ed12ed00de090897c800322344bc8037000213cc4bc888d006e25dc02282ab01db25d416582788103058c4be404592ee011407688d8808b25ec4bc888d013a008406f85ef01020b344be804502c7044448440458946011444640818946140c4bc809d164624245af811103e9000627984a3013a0a94151897b12ea0b2c000808082b715741714157842e09aa0a7ca690a3d01d61b98074828b10bc4fb4141828a05020a6ca2d092504e61ca8bb0804f04d4013882c826b0e241cb800e80270c2c00940f38e361c5c389871901e61c3c1a4844f07921bfa091c7130e3203cc38787110dfe26bc2a48a0b0e3608fc084c37508d503ce079871a820f0e8411540f38e261c5c207871901e61c441ba84670aba156c2aa85310a2226a430b871d0742041c1158656820f0e84115825681e703cc245870c81e71c4c38c871706f20c2c2da84c1090503a61838186818b2d642414091870a08ac2d6407b96a6062c1e9407586160e2c1d885130ba501b6208830b16ce1f2c2a0405783da27ca02ac24f01d1014e3438699158a1aa2028c24702b5007e11d824503de007c274826c803f08ec13d40038006007a027c00305610106001804e807f000c580403d8006072a01dc003068100de00182fc8023000c036400d881a1ec2001c00d006e000c01f8596801b000c006803700a62b7c0288037007600f430e400d82da0874008800d006e000c18380550b8615e402082490b8e108c0b1405583f601d42288aa680a326cc2bd40418b860dd41bc85c1136e16fa01fc053007600f456f861c806f0034001805100ae0c6403d8055007e010421981f9140e00dc0024041857a010401d89e1060a17742ed801109060e1420f840f020d00fe15e800d00060c1c020803f085627841e785dd0bb600441ea81ae80f703dc0068041007e09240488a810ac615bc4fd816700f5024607b800d0b8617340a1857880f7003433085c700eb18cc160858e8023048c00882390bb900de2ed81ef0b49004611f8122801b004400640138dba287a008c01104ca015402b801303c61984334860f00ce00dc329401383c6004c30082650c66015402b863700ce18bc01bc3e507ae0242009c1e30026099430280410076015402b81570bfa0fa40b28375134d004e196800300a62c440018053008200f456f8a26801b00343158679002219041ba805500ae0fac020803f07a201d433240118006014402b8383063100364f2800305da0b0c0288057063219b433c800d032604aa006c381081e26ec1b685d10272177a001c011018a00dc00185bb0076014c020803f0c7a07dc2b98a2b125d000e020803b01e618f40798003002203140848135008200ec03d8b4100260e1415a82430f9a15ac28a85f5082207b420f8041007e10f40f383d5001a05342f4830b0c6505361c28451033104d6079800300220314207820f00f610cc0098385048629f40cb410981e6010401f803b03ed03ce0018011018a00dc028805503f216ac2d4838901e6169c11485b881e7281c2d280590b71000e00880c5000600dc020803b14ce169c1618b40800700440628037008200ec161800316820dc42d580cd0aed0316334866d00a6014401f803b007a01ec1c280c513f20e6c32c8593029a000c3108a1d0c3a0dc407940c580f6014c028803b007a164c0a6800305e20e8a009c041007607ac5a040118022164c23f83a10b42019c0078265008200fc01d80c5029e0dc42c7857f085e0e7c180841d006e160c0c482b50aee15f428f81f70a2e07b409a401180a601440a681a10026004401d803d00f60e7c084861c8123010401f803d132e0a3419880908343096c2a141998c4e090c029803b007a083c5158a6501ee18742cb41978c4a17c44f58a1d0a690626020803b0c9505b6020803f02cf10ac1e941658c120f6c306403780a201540e681ef006d058616183690222270a0adc03109d209aa095c2bd0706297c15b811f810a161a017cabb0256))) (q (q (ReplayFast.packedGroup 6 0x92c13e4065847203e4123859480c70924126812280bf09d41838ae30a3a0fb202ec0090df2017402f838500c5017e02e86fb00121be402f840f08ce15544d4855d0a2a101c363841f143a2a843e686ed0d12090c04d40638e660b0c07e8b7b0045017e1ba83790da61ae44de89b713760e1407b822d0d550176004847f0df2103c07e842f073e1b4c1ba8533152e1a2401586aa80b708fc028c2410001013e227831b07ee04e2026c07b07c1012e29980f2808f1edc5238744808b1dcc398884104d21eda021c0910d9d01061c8838d0d8d00fe127859e807b236c100893e8073286c12f40378b5e2d8c357403587fa04ba011c23f0001008642d8821105e203200bca2509c62a0a008c23900a1002e11d8ba2800f093c0314001924200dc4bd800711ea002c0db833112ee061c01b897b000e23d4005833112ee06dc02080008017000400388f50022002c45b8095026e005c446400b8002012c01b897b000e23d400588d9016a00840868111111a25f404e8979116a0bbc1d2897e80430044000804b006e25ec00588d9000e23d4484813b12fe008409282ef03ea22ea010c001111a02740394011800e008447a4001800e23d400588d9016a035c05e803712f6001c47a8039066225dc021801112f20ea44bf829d0016236406b8023006a12d40c0800112d607840ba817b02fe24f44a48957130205440b782f7036a0bcc0eb84088003001c47a80350016236401180d7006e25ec0088979053a12d40c08171095e12ec01c833112ee010c1d4897f03ea2484000800502fa260401f88ae807300dc4bd8043002207d4490803d116e001c47a800b11b202d401c84af0976016c09b81628023001c01b897b11ea011c4bb8331001623640228921015e02d406b8035093200444ba84cf02bd011e01e8037000e23d400588d905d206dc5b985ea808b00f4021803712f6002c46c800711ea0d1c14989770bd60ba45b9403d808600dc4bd804712fe0ea44bc8045052600f2008c2a90021011e01b897b008a0a7403940459242028c575800b11b2001c47a805f002305c407680f10021010e021800711ea002c07788d8808700dc4bd800711ea002c46c80b5006a06dc198897700862c1c0b24043800e23d400588d9016a035c05e84b909f600dc4bd833112ee06dc026835112420284021896b08aa05d40328948808705c401f898102fa062a01fc0f1000e23d400588d9016a035c02782a712f20be401f88b7111a04dc18f80808073001c47a800b172500de01b8921163a22dc00588d9000e23d458b80a90bf6223201bca891241000609280008043002c2f588d8801724840058aa312f1002e49080971212002c04980a3116e00844bd800711ea036c4d14021812e2424490800b014602a444688b7060e001c47a83250642175c56a400b924204844be8921001622dc04b8909000e23d42e280388017002c00388f5012e242405c8307006e2484090897d023a0c94446897505ba175c038809d052e2c14119849d093e130c01080ff06b218d2010c921023a223401080eb000e23d401a80c9092605c4515848900220014159818480172484090897b053a001c47a80db012e2424183892101d600d44be81f50016223401082cd013a2c8c25084a50a1a125c2778171062600441a6835106620f7c4bb82a7130100de490810b008625d4023897b0532001c47a8909008a25fc284804712f601144bf8921074a00da022c00711ea242405c8047008625d4196892101d6022c08e888d00e201744be897b000e23d402d84bd093e0114587408b82422482023c04312ea2484190897d008e0cdc4bb810b023a24244468071059e01140b68b0e808f2484046897f064225f40218975065a248400388f5023a22341678071017204ec1ad804680870c944908039000e010c4bf897b065a248447a810b121200dc09d82fe8087002c446897b065a2484045800f00860234490800711ea036c05c805b097a127c09082ef12fa22dc2e48b90812f042c490408b9242022c046c10b1211022e49080eb000e23d402ec137163622da021c921024207d200bc10d1211002e08e8920800f248400b810b1212002c4bd8a6312f20a74003897f0752048408e897d111a0b3404e84ff1645005e005897b11b2037c5318979053a001c4bf83a9002e0cb41a6850b093e010c484810d00ba044444688b7166a25f2021c97b11b20cb44bc829d12fe0ea445d403d85d625da01cc11d111900ce0f8814c802f11e4484800b12f6001c4bf8a6312f20ea4007813f0c8a22da005cae5006600e4484888d00e2002c19d8977065a005c4ba815f09a22c1200bc017063a25f201cc017022225f200bc88d064e0dc4099800712fe005c00783a700672b844bc4017864e2364005833b12ee001c4bf805d116e051c4b98207041617fc4b58949000a05cc06e81cf00660a3c19189748017039406a84791212001c4bf8ae50016028c00b853302c216b2005c88d116e04fc046888d116e025451684a8800f2484072800712d6002c23d88bd11b202cc06e8b2d12ee00e401e8979052203b40218ae51119010e04e8498807b0ce4588400b924200f4005888d013a010a005c03d0116002c4bb408b85f222dc020c09902c9002e02089751242001c4b5800b024a047448488d912f625f407082c90087298c4bc40419242) (ReplayFast.packedGroup 6 0x14611b837f0101013e1c6800e8097016c051403d816a0352014c4710b59009e02d8468802f005c0148027007a092c027804b0fa9013e013824b002e00a454c873d00aa06944f6810f00520304027885706ea24d201ec017005200f43a68a990f1500f600b807f005200f402887d4807b014c2b0848f0abe123400b807f004e030401e832d012e020c1c583af04d609b41d88217042a086404f829d153217542ec834e8107005c0414097809e03041ba808395321ef2029c07f0182013c235846906ea020a01eca99009e01fc01380c10baa17643de87a906ea0e2c04e8097022e13a4291826b04da0ec41a3834b042a027c1884017807a01fc01380c1009e07ec02983f107de020c1ba801680a707ec02780c1004e03e403f8500807b01fc01380c1009e028c3bb4029804e032412780c1072e013c03f820d0f8e29244ff8555090626a45458a0d08c5009e01e80c106b200a40f180268053013c060800f06ea00f403f80af0ac6036412180290dee096c12e805281b3013c060809d0ace03040278b210dee016450e8aa10d521bac0738686807b030402786c5001e00f452e86f6807b003c02780c1007a0274291804f0d8a03041ba838714b6094a060c0c10de61b4406487b3048e036c274804f00b61dbc12982470f050326061804e8183013c060805b0192282c2a480d881b7013c018876e81b30304416881104a626bc3b740c9809e292441a40c1809e030402d86c5019226dc119881906f2121c2aa82c313861e9c1b68825022a0df43d440c981ee1b140278819020a1ea40a18b75104903065ba8b7d01821f54431878b009e016c524855513aa1bdc1238a8101ee02da060c04f01821aa400a86988183013c02d8399141a159c5058a49019203044db80f7045a1f1a064c04f00b626c2060c04f00b6282c52487fc8107013c209884880ab01544dc873c80ff016c027c04f00fe078c43b407f80fe20f404187d30dea04c410640839532020a043c0190001020e4d980f710aa1bd4041807f107a21dc12784750a320d840588804810701fc41e86f50716215203fc0c100fe1bd41c8885480ff013c1cd807f10ee1bd402789c5045603dc43580830fa60954230856710da2a043c4408395b6013a03fc04f139227141ce8af5005e058408d891e809f1bd40278823071e2152027c07f0fa6020c07b8823010e20f437a82470f122a0426e84e10a32094c0fd8465009d021e4118b7510ee114c04186f500fe1f4c07b8789005e07ec064407f810601fc082883c80ff1bd454c8877049e208c1ca8359010603dc42a83a308ea02344c385190996042c086825915ee05240a588e1112e1cec15d808700fd03065ba88768107020c43b8533046a1cec3e9878916d2094a041c82308e221541c686f5018220f41d180831221030623880b6810703e44d987d2807b11c402d80888033248c08580d9007a00bc00c403d80de08dc0418aa50079020e06c802f00b6020c08c808501aa2612041c0d911b6223c491808312da284c037408380de03744918111130a036c1638419018212d42518b33010622e44c18af905ce076206dc02f00b6035206cc237138101be03781d1124501be037896c81af08e407940d58ec61dcc1b9877a8193095416a84768117156442083731011009e013883f01161bda044c0890df9030e02d8050807b00f4000408981862d2c064851509aa1bd434584210dce1034044843b0dde0f545a9815d04221ab40078b8f028a1aea064c4df01861a2c54c86ad158a1a72061c48507421bd43648ad10d76003c24281db073e1b5205ec5650a42296a05cc05b0c7100a602d809d005102de1bf8112816715842b78838815f1584084409981ee0dc4528405b816e02bc11f805b0ca208fc04c80af016e02cc02d80fd0eb21d5c3b2844b071226d439b405b816602dc057823f01fa02d449585551352016c3be876d08962b9c007405b847e03f44958555135202bc04c823700b600442258b7713da1c0a02dc23f125615544d48565013208dc4e089b3048603dc240805b0d3d02de0588098816b19441bb83790ed902ce54c809880270e2c1ba8012815f026411b809a80ab01543ea4099847e08ec04c8295015e024c1bb80b301e606ec11840b3847608fc04c80af01260a54299814104520e5c34740af95a208ec11f8747047603cc14a840f047e02641ba815b0a2a0af40748b66815b13a417a40a98c06253a050c0310ace08f44f88a291071016e15c87d0808303f402d8a4c801702843d5882701fa094c59b855513522754054882901421eac413800b00820022054c6c7001202843d5882704762dd440980a386ea0362050c24116d6028400486c700e6209c4098375074626cc04681111349028654c810501420e144e140a1801202842aa89a910522a844dc87288143209c4a780b104650276505810881370dfc508409982b21d12049c79b0d42024c3d0879f0f2e0e441ec80d3038d024e3cf86a1012608cc3ce87970692025c5ba8794812f0dd41d7852313ea282c0a74095948e012a049c79d01261e543cf879706ea2c84121879f0e860f6410c852481270b0c1bf8b3880231dd4008824100462112008c8450f72210c10c80110dad02362d6812c81170e2c42b4081942200ba03dc42f025501ce1c7838b102500de3ce82fb1015001e003803680e3)) (q (ReplayFast.packedGroup 6 0x159c0188758804b0e44003402380460e141c9838d13ca1fa2011c0190126028422984770eb215a428880fd0a9629741ea8757019e040408180790eba0f6c00b4019803a005c00c872303de1d8c21880928033001c00b87f9049e00fc2b7848f004a024c01189b304b2006413640258ff211c43b1821d03be00da011c1ef07ce1c8a007c0071496003a006c24714a90026202800503c62dd402d824304ba008c0048017001a11fc17183850abe1584246848f14b609ac54d82190e010026002825d04b600240034023800a097412d80070046002600b800916ea016c05c847f0aaa0e1401282df05c21cb2012c0250e8d008e12d825d04862dd41ba802301e61ed4023801680470dd412e81e316ea001c00b800d081e009c170855b0e4e07a4381400596ea10bc0f1847f152e14cc1c280230f6e1f043d687d701e60d240158093057a0e0c00b806703de297c498800502d62b7a015c31b06e602f42a8402396ea10bc54b8533002e0034011873504d21dea011c045000e008c10c8064804b103c013855b0a222a6410c8b590906274c12180948047012c03a801f802a1d8a006c1e3001a002400f853306ea001c2078a9900b609c404e80ad01e5007e0068a990f6a008c00f872e80472b44006805b00121fb4185808b000e01cc006840f0aad003654c87d71082001c07c8023001a10a403d8ad1020e064c39f800b04a203f44c884df09c2146409c83ef149a0752006c5331082001c54c87d701f2008c39f807b15321f5c128886f01fa02141c181950606219426f83070a2a0032011c0071012210454c87d700ea002200ec017048200cc0118033153202c41208b7d003a0094010880d10ba00ac01a88711532217412089ed012201b43a040358a9e11342db853a80572a641ee8866804b09040588b7d003a00ac12080b100662df400e844b083e0094547824313d215a42888bab07ba2132012c241138209040588b7d003a090c5c5802506e620da012c30b0502001a00eca9910f221044048009083e0ae41b98411061603ec27e851517362ba45c7807d07aa07b402081bd004a060c00e81e5079900ce120809b018603f40588763153202c4120819f0ee61e4415c844b045e26cc003824301ee0e5c01e8a64805700ac0588033006a08641318762806702c412080330eae008c3f74033805600cc01ac3dd016209043ff80230eb500ce20f8135025100ae54c80b104821d94011880c802b02c401587490efe03f400a8781003e14cc382402b81fa0e0c05883dd081a00d4015803302aa0ef4282853b007203f400080510282018c29c40398162021420c8a8703da00040f38140806b103407e83dd070602c401a83b504ea047a01ac237081a0f742948505135214ec2ad84690ea22cf4385853304fe1e42019c0fd0706021420c802b00660c1c5a7403381fa0f742068155077a141429d8049038a00341f6841b084207b402689f316a61c1a015c3dd010a07045b681c903da017a012ca870382012401a400f90ba0e2c4224007802e013c02d80010482013c207800700b6003c01286af083e151c35186ab0516098a012c00f009e001c3478ab90aba145402d80010a6603cc21081ef171e001404981ad00f5001e0128533000e19ec00b801f009d001e00380250a66013c02d802b080a090c01981fb00721a0400b86390aaa15944ea84570446154c0c9807b0cfd00e6027852d06ea003a019c04f0d2a1a0c546840f002d00ae0f18025800e013c007802500561b5c1ba80a5000e00ac34f86d7007207ec027805b001e0dd4235855513aa01843468561091e15942ae851509fa16642ce845f14ee2b4450286bd0de2105c15c85510076055c5da8033002d00ee11083b7002d00e6003802b0d3e07ec027805b001e1b5c1ba846b0aaa2754030868d004a00041c28ad10d7a005c00d859b00d202ea015c00f009e016c12480590d2a07ec05084ed08a2010a012c04f00b600040938007011a013c02d8371000e0e0c01c869f0d7a11ac20b855b00561444012868c8073003c027824900b21a5435980a10a9a010a012c6fb1662005c5ac8a050de1005602d824905b1001e10e804f00b6015400b8ab90aaa27545628025002a001c34682d900b900560078ad1009e016c00b80250002066c02a821d058610cc0c781b1000a054c029801507c60b94143803905f200ec1b74015809e103c055801501522eb435e4053809e2ae42ae8515081e0f5421b8ab7002a00345d686e8802b07ec02786f1002a092402986c2804b1ce402a804f002e2ae42aa89d5158a156c26b80250ac2123c2ae851509fa103c0fd805b0aea01dc529858d01ee0fd41fc800f02ae00cc4db867e8067103c1bc830b171e02a416882d303e600ca03bc24301c5015600b8055009e003c1bc80030d21015602781bf00aa092403b4055809e016c2c0855513aa015407b8225088a2d0c03bc67b0e721a7a02ac00f009e015420387a70d3d01564e2869280670a6c0194053938a02644e4404f81121be42258055009e014c4f4404f80fe0f540278a9500ed01fe34e80890ad214442d186f880ab013c044842708461a2c50286ee809f013c2b485110d921be434e89af001d013e04486f908960154356804f143a11cc377842701ce1a2a02ac04f01122ea437c404f8d92013c04440538112090c1248a8f0d59) (ReplayFast.packedGroup 5 0x170002001c001800500b60e44127808e800b000402d80070006093c0e34001800a0004001800b00121bcc3b9400b800e093c23887cd070a27940074009800e00242b3886d01a203dc001800503be033c4204009800a00740038003049e1d443db802f0f82008c4d5859e800b002c0028003000e107c51c856f091e159c436801d049e002400a8a4300450026135807104de08dc02b80088017000c003801d00160dcc066400b8006001c55d820d0f81002606b870a8003001c001824f003a000411b800907aa002c2e583db0ade123c00687510f0a032c55b870a801b093c2e5856f091e1e0a005c0fd0fae002c0fd820d0732151400888408013093c20f8009001a03f43eb800b03f60e642a2801181ee033a006c5cb0ad615a428a85110b4600540028ae90ef500261278029035615a42888009041a1dcc2d1884080131f5c2d187508003000c00e8007049e107c000802f005206ac2b48511001a00241ea85a30ea21dac3b980f9017e007a004c00308e20074000800d0896107c003824f005e00a40d585690a0e004455b825f0872011418d8169018e0022008c0030002001c127801d001a14e420f802f005206ac2b485110efe08e410c80c4801b03f411c87d6801310ac0038003049e00040378987010e029c0ee82f9079d000e004801d00061e443ec80190c9e2b443a04003803a050400080070006004400680150c7215544ea8a4300361f0a006c0050042004a001c40f000e0dfc0018005019e03dc08780250efa00343e1402586f224d2009c40f08da155401680130f85008e10c801d0fad006e02d83750b02157c24680070716006c5b780048037004c00340198012006400d8023000a0c2c012899900d224c2012c82b069221e2011c009004a0b0c1cd8b7b00450096004800500321f644228075000d006e00480250036008a012c00500320c2c004887905061e44035821912dd008e0a080008033002442e40058032008c002880c804700940118b7d0125009600480190042009400380090032008c049824b0e4a26e44f681a5021e24d2012c00900321fec0128561091e157c24685550aca1fc401180930bee17e402d8007075e0e2c136826b076205ec070809f053a009c3b28219069d009e4da87a28047008c003402580b611aa011c21d0012034c0138019004a1fc405b80f7002e002400c840f0045009e0048019004a1bcc3f840258012006402587fa804729543b240198046030c00c4023812609240118019012602843ad805b016629242b18ba50aa9008e011823301260e14012802704561fca013c01913f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16456 : (runProg 6 (evenMask 217) (s16456,get4 s16456 0) p16456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h64 h78 h79 h86 h91 h96 h103 h106 h112 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s16456 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5698 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1305,(R u117 Z2741 117),(R Z4596 u112 112)⟩,⟨⟨(R Z250 u14 14),(R Z6781 u16 16),(R Z250 u14 14),(R Z250 u14 14)⟩,Z1773,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4928 u79 79)⟩,⟨⟨(R u78 Z632 78),(R (R Z7289 u64 64) u128 128),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u103 Z2026 103),Z3691,(R Z5199 u90 90)⟩,⟨⟨(R u68 Z999 68),(R (R Z7768 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u78 Z2383 78),(R Z4090 u79 79),(R (R Z5407 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5811 u120 120) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1461,(R u53 Z2810 53),(R Z4636 u120 120)⟩,⟨⟨(R u68 Z361 68),(R (R Z6916 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u4 Z1838 4),Z3375,(R Z4967 u79 79)⟩,⟨⟨(R u78 Z691 78),(R (R (R Z7452 u16 16) u64 64) u128 128),(R u78 Z691 78),(R u78 Z691 78)⟩,(R u106 Z2175 106),Z3758,(R Z5255 u124 124)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R Z7847 u64 64) u128 128),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,(R u103 Z2444 103),(R Z4190 u90 90),Z5531⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5835 u124 124) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u86 (R u78 Z1534 78) 86),(R Z2885 u64 64),(R Z4672 u112 112)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z7026 u64 64) u128 128),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,(R u117 (R u103 Z1909 103) 117),Z3427,(R (R Z5022 u79 79) u112 112)⟩,⟨⟨Z722,(R (R Z7556 u64 64) u128 128),Z722,Z722⟩,(R (R Z2239 u105 105) u123 123),Z3831,(R Z5312 u126 126)⟩,⟨(R u86 Z1123 86),Z2623,(R Z4284 u90 90),(R (R Z5570 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5857 u114 114) u120 120) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,(R u32 Z1607 32),(R u57 (R u53 Z3116 53) 57),(R Z4704 u126 126)⟩,⟨⟨(R u4 Z566 4),(R (R Z7171 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1974,Z3595,(R (R Z5041 u79 79) u112 112)⟩,⟨⟨Z930,(R (R Z7677 u64 64) u128 128),Z930,Z930⟩,Z2319,Z3879,(R (R Z5360 u90 90) u124 124)⟩,⟨Z1164,(R (R (R Z2713 u114 114) u120 120) u124 124),Z4484,(R Z5676 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5705 u124 124) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u91 Z1375 91),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4608 u120 120)⟩,⟨⟨Z295,(R (R (R Z6792 u16 16) u64 64) u128 128),Z295,Z295⟩,Z1805,Z3319,(R (R Z4934 u79 79) u124 124)⟩,⟨⟨(R Z651 u79 79),(R (R Z7361 u64 64) u128 128),(R Z651 u79 79),(R Z651 u79 79)⟩,Z2042,Z3725,(R (R Z5205 u90 90) u124 124)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7807 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2404,(R (R Z4095 u79 79) u112 112),(R (R (R Z5413 u90 90) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5815 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1472,(R u117 Z2843 117),Z4646⟩,⟨⟨(R u68 Z371 68),(R Z6940 u16 16),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u68 Z1857 68),Z3384,(R (R Z4975 u79 79) u120 120)⟩,⟨⟨(R u78 Z695 78),(R (R (R Z7467 u16 16) u64 64) u128 128),(R u78 Z695 78),(R u78 Z695 78)⟩,(R u122 (R u106 Z2182 106) 122),Z3775,(R Z5282 u124 124)⟩,⟨(R u117 Z1067 117),Z2459,Z4224,(R Z5555 u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5839 u112 112) u114 114) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u32 Z1557 32),(R (R u57 Z2929 57) u58 58),(R (R Z4680 u114 114) u120 120)⟩,⟨⟨Z500,(R (R Z7036 u64 64) u128 128),Z500,Z500⟩,Z1935,Z3446,(R (R Z5027 u79 79) u126 126)⟩,⟨⟨(R Z728 u16 16),(R (R Z7596 u64 64) u128 128),(R Z728 u16 16),(R Z728 u16 16)⟩,Z2248,Z3859,(R (R Z5334 u90 90) u114 114)⟩,⟨(R u86 Z1127 86),Z2658,(R (R Z4298 u90 90) u120 120),(R Z5577 u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5863 u120 120) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R u32 Z1628 32) u64 64),(R (R Z3180 u58 58) u64 64),(R (R Z4716 u120 120) u126 126)⟩,⟨⟨(R u68 Z581 68),(R Z7198 u16 16),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u103 Z2008 103),Z3615,(R (R Z5046 u79 79) u114 114)⟩,⟨⟨Z956,Z7695,Z956,Z956⟩,(R (R Z2342 u105 105) u125 125),Z3883,(R (R Z5387 u90 90) u124 124)⟩,⟨Z1178,(R (R Z2717 u120 120) u124 124),Z4496,(R Z5680 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5792 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u91 Z1392 91) u123 123),(R u53 Z2756 53),Z4620⟩,⟨⟨(R Z328 u79 79),(R (R Z6862 u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,(R u4 Z1825 4),Z3341,(R (R Z4940 u79 79) u90 90)⟩,⟨⟨(R u78 Z682 78),(R (R Z7396 u64 64) u128 128),(R u78 Z682 78),(R u78 Z682 78)⟩,(R Z2053 u39 39),Z3732,Z5227⟩,⟨⟨(R u68 Z1016 68),(R (R Z7826 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2411,(R (R Z4106 u79 79) u120 120),(R (R Z5417 u90 90) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5821 u112 112) u126 126),Z88,Z88⟩,(R Z1497 u125 125),(R u117 Z2847 117),(R Z4654 u112 112)⟩,⟨⟨(R u68 Z379 68),(R (R Z6970 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u68 Z1863 68),Z3413,(R Z4993 u79 79)⟩,⟨⟨(R u78 Z702 78),(R (R (R Z7482 u16 16) u64 64) u128 128),(R u78 Z702 78),(R u78 Z702 78)⟩,Z2198,Z3789,(R Z5290 u126 126)⟩,⟨(R u86 Z1107 86),(R (R Z2478 u16 16) u64 64),(R Z4240 u120 120),Z5561⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5844 u112 112) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1567,(R u57 Z3010 57),(R (R Z4686 u114 114) u126 126)⟩,⟨⟨(R Z517 u27 27),(R Z7080 u16 16),(R Z517 u27 27),(R Z517 u27 27)⟩,Z1945,Z3498,(R (R Z5032 u79 79) u120 120)⟩,⟨⟨(R u65 Z840 65),Z7628,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2268 u42 42),Z3866,(R (R Z5338 u90 90) u126 126)⟩,⟨Z1141,(R (R Z2663 u113 113) u123 123),(R Z4312 u90 90),(R (R Z5581 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5868 u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u1 Z1663 1),Z3211,(R (R Z4724 u124 124) u126 126)⟩,⟨⟨(R u68 Z589 68),(R (R Z7237 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u103 Z2013 103),Z3635,(R Z5050 u79 79)⟩,⟨⟨Z970,(R (R Z7732 u64 64) u128 128),Z970,Z970⟩,Z2348,Z3970,(R (R Z5394 u90 90) u124 124)⟩,⟨(R u32 Z1200 32),(R u53 Z2725 53),(R Z4504 u124 124),Z5686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5798 u112 112) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1407 32),(R u117 (R u86 Z2789 86) 117),(R Z4628 u114 114)⟩,⟨⟨(R u4 Z341 4),(R (R Z6883 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1833 4),Z3355,(R (R (R Z4948 u79 79) u90 90) u120 120)⟩,⟨⟨(R u78 Z687 78),(R (R (R Z7433 u16 16) u64 64) u128 128),(R u78 Z687 78),(R u78 Z687 78)⟩,(R (R Z2082 u112 112) u120 120),Z3739,(R Z5232 u124 124)⟩,⟨⟨(R u53 Z1043 53),(R (R Z7836 u64 64) u128 128),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2420,(R Z4117 u79 79),Z5527⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5828 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u32 Z1501 32),(R Z2880 u64 64),(R (R Z4664 u112 112) u124 124)⟩,⟨⟨(R u1 Z398 1),(R (R Z7008 u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u53 Z1879 53),Z3420,(R (R Z4999 u79 79) u124 124)⟩,⟨⟨Z717,(R (R (R Z7488 u16 16) u64 64) u128 128),Z717,Z717⟩,Z2222,Z3827,(R (R Z5307 u120 120) u124 124)⟩,⟨(R u86 Z1117 86),Z2576,(R Z4248 u126 126),Z5565⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5850 u112 112) u124 124) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u91 Z1590 91),(R (R Z3074 u58 58) u64 64),(R Z4696 u120 120)⟩,⟨⟨(R u4 Z554 4),(R (R Z7136 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1962,Z3589,(R (R Z5037 u79 79) u112 112)⟩,⟨⟨(R Z887 u22 22),(R (R Z7659 u64 64) u128 128),(R Z887 u22 22),(R Z887 u22 22)⟩,Z2295,Z3875,(R (R Z5356 u90 90) u112 112)⟩,⟨Z1158,Z2668,(R Z4407 u120 120),(R Z5586 u126 126)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5872 u124 124) u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,(R Z1734 u42 42),(R Z3235 u64 64),(R Z4732 u126 126)⟩,⟨⟨Z615,(R (R Z7277 u64 64) u128 128),Z615,Z615⟩,(R u103 Z2021 103),Z3647,(R (R (R Z5054 u79 79) u124 124) u126 126)⟩,⟨⟨(R u4 Z984 4),(R (R Z7758 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2362,(R (R Z4060 u79 79) u90 90),(R (R (R Z5400 u90 90) u112 112) u124 124)⟩,⟨(R (R Z1233 u96 96) u120 120),(R u53 Z2735 53),Z4511,(R (R Z5691 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5699 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1311 u58 58),(R u117 Z2744 117),(R Z4598 u114 114)⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z6782 u16 16),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,Z1779,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4929 u79 79)⟩,⟨⟨(R u78 Z634 78),(R (R Z7292 u64 64) u128 128),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u103 Z2028 103),Z3692,(R Z5200 u90 90)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7786 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u106 (R u78 Z2392 78) 106),(R Z4092 u79 79),(R (R Z5408 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5812 u120 120) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1469,(R u53 Z2817 53),(R Z4638 u124 124)⟩,⟨⟨(R u68 Z365 68),(R (R Z6931 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u68 Z1848 68),Z3376,(R Z4970 u79 79)⟩,⟨⟨(R u78 Z692 78),(R (R (R Z7460 u16 16) u64 64) u128 128),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u122 (R u106 Z2176 106) 122),Z3759,(R Z5256 u126 126)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7848 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R Z2450 u79 79) u112 112),Z4198,Z5551⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5836 u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,Z1553,(R u57 Z2921 57),(R Z4674 u114 114)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z7030 u64 64) u128 128),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,(R u117 (R u103 Z1911 103) 117),Z3441,(R Z5024 u79 79)⟩,⟨⟨Z723,(R (R Z7566 u64 64) u128 128),Z723,Z723⟩,(R (R Z2241 u105 105) u123 123),Z3837,(R Z5328 u90 90)⟩,⟨(R u86 Z1124 86),Z2634,(R (R Z4288 u90 90) u112 112),(R Z5571 u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5859 u114 114) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u32 Z1608 32),(R u57 (R u53 Z3122 53) 57),Z4706⟩,⟨⟨(R u68 Z574 68),(R (R Z7172 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1975,Z3596,(R (R Z5042 u79 79) u114 114)⟩,⟨⟨(R Z938 u27 27),(R (R Z7681 u64 64) u128 128),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2320,Z3880,(R (R Z5361 u90 90) u126 126)⟩,⟨Z1165,(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z4488 u112 112),(R Z5677 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5706 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1384 91),Z2753,(R Z4610 u124 124)⟩,⟨⟨Z302,(R (R Z6828 u64 64) u128 128),Z302,Z302⟩,(R u103 Z1808 103),Z3331,(R (R Z4935 u79 79) u126 126)⟩,⟨⟨(R u78 Z679 78),(R (R Z7369 u64 64) u128 128),(R u78 Z679 78),(R u78 Z679 78)⟩,Z2044,Z3726,(R (R Z5206 u90 90) u126 126)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7814 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2405,(R (R Z4096 u79 79) u112 112),(R (R Z5414 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5816 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1473,(R u117 (R u103 Z2844 103) 117),Z4648⟩,⟨⟨(R u68 Z373 68),(R Z6944 u16 16),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u68 Z1859 68),Z3385,(R (R Z4976 u79 79) u124 124)⟩,⟨⟨(R u78 Z697 78),(R Z7472 u16 16),(R u78 Z697 78),(R u78 Z697 78)⟩,(R u106 (R Z2184 u105 105) 106),Z3776,(R Z5283 u126 126)⟩,⟨(R u117 Z1069 117),Z2465,(R Z4228 u112 112),(R Z5556 u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5840 u112 112) u114 114) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,(R u32 Z1561 32),(R u57 Z3000 57),(R (R Z4682 u114 114) u124 124)⟩,⟨⟨Z506,(R Z7038 u16 16),Z506,Z506⟩,Z1937,Z3465,(R Z5028 u79 79)⟩,⟨⟨(R Z729 u16 16),(R (R Z7604 u64 64) u128 128),(R Z729 u16 16),(R Z729 u16 16)⟩,Z2249,Z3860,(R Z5335 u90 90)⟩,⟨(R u86 Z1128 86),(R (R Z2660 u113 113) u123 123),(R (R Z4303 u90 90) u124 124),(R Z5578 u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5864 u120 120) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z3181 u58 58) u64 64),(R Z4718 u120 120)⟩,⟨⟨(R u68 Z583 68),(R Z7200 u16 16),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u103 Z2010 103),Z3619,(R (R Z5047 u79 79) u120 120)⟩,⟨⟨(R u91 Z958 91),(R (R Z7696 u64 64) u128 128),(R u91 Z958 91),(R u91 Z958 91)⟩,(R (R Z2344 u105 105) u125 125),Z3884,(R (R Z5388 u90 90) u126 126)⟩,⟨Z1181,(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z4498 u120 120),Z5682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5793 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u53 Z2758 53),(R Z4622 u112 112)⟩,⟨⟨Z334,(R (R Z6873 u64 64) u128 128),Z334,Z334⟩,(R u4 Z1827 4),Z3351,(R (R Z4943 u79 79) u90 90)⟩,⟨⟨(R u78 Z684 78),(R (R Z7397 u64 64) u128 128),(R u78 Z684 78),(R u78 Z684 78)⟩,Z2056,Z3733,(R Z5228 u112 112)⟩,⟨⟨Z1023,Z7828,Z1023,Z1023⟩,Z2413,(R (R Z4108 u79 79) u120 120),Z5523⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5822 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R Z1498 u89 89) u125 125),(R u117 (R u103 Z2848 103) 117),(R Z4656 u112 112)⟩,⟨⟨Z387,(R (R Z6981 u64 64) u128 128),Z387,Z387⟩,(R u68 Z1864 68),Z3415,(R Z4994 u79 79)⟩,⟨⟨(R u78 Z703 78),(R Z7484 u16 16),(R u78 Z703 78),(R u78 Z703 78)⟩,Z2207,Z3801,(R (R Z5295 u112 112) u124 124)⟩,⟨(R u86 Z1114 86),(R (R Z2479 u16 16) u64 64),(R Z4242 u124 124),(R Z5562 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1568,(R u57 Z3011 57),(R (R Z4688 u114 114) u126 126)⟩,⟨⟨(R u91 Z535 91),(R (R (R Z7081 u16 16) u64 64) u128 128),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1948,Z3501,(R (R Z5033 u79 79) u124 124)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z7629 u64 64) u128 128),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u106 Z2270 106),Z3868,(R Z5339 u90 90)⟩,⟨Z1146,(R (R Z2665 u113 113) u123 123),Z4376,(R (R Z5582 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u65 Z1689 65),(R Z3232 u64 64),(R Z4726 u124 124)⟩,⟨⟨(R u68 Z590 68),(R (R Z7247 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u103 Z2014 103),Z3637,(R (R (R Z5051 u79 79) u120 120) u124 124)⟩,⟨⟨(R u4 Z976 4),(R (R Z7740 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2350,(R Z4054 u79 79),(R (R Z5395 u90 90) u126 126)⟩,⟨(R u32 Z1202 32),(R u53 Z2728 53),(R Z4506 u126 126),(R Z5688 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5799 u112 112) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),Z2806,Z4630⟩,⟨⟨(R u4 Z346 4),(R Z6886 u16 16),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1834 4),Z3359,(R (R (R Z4949 u79 79) u90 90) u124 124)⟩,⟨⟨(R u78 Z688 78),(R Z7440 u16 16),(R u78 Z688 78),(R u78 Z688 78)⟩,(R u57 Z2095 57),Z3741,(R Z5233 u126 126)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z7838,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,(R u103 Z2438 103),(R Z4118 u79 79),(R Z5528 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5832 u120 120) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u32 Z1504 32),(R Z2881 u64 64),(R (R Z4666 u112 112) u126 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z7015 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u53 Z1891 53),Z3422,(R (R Z5000 u79 79) u126 126)⟩,⟨⟨Z718,(R (R Z7511 u64 64) u128 128),Z718,Z718⟩,Z2224,Z3828,(R (R Z5308 u120 120) u126 126)⟩,⟨(R u86 Z1118 86),(R Z2581 u58 58),Z4252,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5851 u112 112) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u91 Z1592 91),(R (R Z3075 u58 58) u64 64),(R Z4698 u124 124)⟩,⟨⟨(R u4 Z555 4),(R (R Z7144 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1971,Z3591,(R (R (R Z5038 u79 79) u112 112) u120 120)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z7661,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z2299,Z3876,(R (R Z5357 u90 90) u114 114)⟩,⟨Z1160,Z2671,(R Z4408 u120 120),Z5672⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z6716 u16 16),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u106 Z1743 106),Z3237,(R (R Z4921 u79 79) u90 90)⟩,⟨⟨Z618,Z7279,Z618,Z618⟩,(R u103 Z2023 103),Z3651,(R (R Z5055 u79 79) u124 124)⟩,⟨⟨(R u4 Z987 4),(R (R Z7762 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R Z2370 u14 14) u42 42),(R Z4068 u79 79),(R (R (R Z5401 u90 90) u112 112) u126 126)⟩,⟨(R u57 Z1242 57),(R u53 Z2736 53),Z4512,(R Z5692 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5703 u120 120) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1313 u58 58),(R u117 Z2745 117),Z4604⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z6787 u16 16),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,(R Z1787 u39 39),(R (R Z3263 u123 123) u125 125),(R (R Z4930 u79 79) u112 112)⟩,⟨⟨(R u78 Z635 78),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u103 Z2029 103),Z3696,(R (R Z5202 u90 90) u114 114)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7793 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2401,(R (R Z4093 u79 79) u112 112),(R (R Z5410 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5813 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1470,(R u53 Z2819 53),(R Z4640 u124 124)⟩,⟨⟨(R u68 Z366 68),(R Z6934 u16 16),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u68 Z1853 68),Z3380,(R (R Z4972 u79 79) u112 112)⟩,⟨⟨(R u78 Z693 78),(R Z7461 u16 16),(R u78 Z693 78),(R u78 Z693 78)⟩,(R u106 Z2177 106),Z3762,Z5257⟩,⟨⟨(R u117 Z1064 117),(R (R Z7850 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2455,Z4200,(R Z5552 u112 112)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z5837 u126 126),(R u4 Z150 4),(R u4 Z150 4)⟩,(R u32 Z1555 32),(R u57 Z2922 57),(R Z4676 u114 114)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z7032,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,(R u117 (R u103 Z1913 103) 117),Z3443,(R (R Z5025 u79 79) u120 120)⟩,⟨⟨Z724,(R (R Z7577 u64 64) u128 128),Z724,Z724⟩,Z2242,Z3854,(R Z5332 u90 90)⟩,⟨(R u86 Z1125 86),Z2635,(R (R Z4291 u90 90) u114 114),(R Z5572 u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5860 u114 114) u124 124) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,(R u32 Z1611 32),(R u57 (R u53 Z3123 53) 57),Z4708⟩,⟨⟨(R u68 Z577 68),(R (R Z7187 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1976,Z3613,(R (R (R Z5044 u79 79) u114 114) u124 124)⟩,⟨⟨(R Z942 u27 27),(R (R Z7684 u64 64) u128 128),(R Z942 u27 27),(R Z942 u27 27)⟩,Z2321,Z3881,(R Z5362 u90 90)⟩,⟨Z1172,(R (R Z2715 u114 114) u120 120),(R Z4490 u114 114),(R Z5678 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5707 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u53 Z2754 53),(R Z4612 u124 124)⟩,⟨⟨(R Z303 u39 39),(R (R Z6847 u64 64) u128 128),(R Z303 u39 39),(R Z303 u39 39)⟩,Z1815,Z3337,(R Z4936 u79 79)⟩,⟨⟨(R u78 Z680 78),(R (R Z7387 u64 64) u128 128),(R u78 Z680 78),(R u78 Z680 78)⟩,Z2047,Z3727,Z5223⟩,⟨⟨(R u68 Z1013 68),(R (R Z7817 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2407,(R (R Z4100 u79 79) u114 114),(R (R (R Z5415 u90 90) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5819 u112 112) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1476,(R u117 Z2845 117),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z6945 u16 16) u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u68 Z1860 68),Z3386,(R (R Z4977 u79 79) u126 126)⟩,⟨⟨(R u78 Z700 78),(R (R (R Z7473 u16 16) u64 64) u128 128),(R u78 Z700 78),(R u78 Z700 78)⟩,Z2189,Z3778,(R Z5285 u112 112)⟩,⟨(R u86 Z1104 86),(R Z2475 u64 64),(R Z4232 u114 114),(R Z5557 u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5841 u112 112) u114 114) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,(R u32 Z1562 32),(R u57 Z3001 57),(R (R Z4683 u114 114) u124 124)⟩,⟨⟨(R Z514 u27 27),(R Z7071 u16 16),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1939,Z3489,(R (R Z5029 u79 79) u112 112)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z7619,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,(R Z2264 u42 42),Z3861,(R (R Z5336 u90 90) u120 120)⟩,⟨Z1129,(R (R Z2661 u113 113) u123 123),(R (R Z4308 u90 90) u126 126),(R Z5579 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5865 u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z3182 u64 64),(R Z4720 u120 120)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z7201 u16 16) u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u103 Z2011 103),Z3620,(R (R Z5048 u79 79) u124 124)⟩,⟨⟨(R u91 Z961 91),(R (R Z7704 u64 64) u128 128),(R u91 Z961 91),(R u91 Z961 91)⟩,(R (R Z2346 u105 105) u125 125),Z3885,(R (R Z5390 u90 90) u112 112)⟩,⟨Z1182,(R u53 Z2721 53),(R Z4500 u120 120),(R Z5684 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5794 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1405 32),(R u53 Z2759 53),(R Z4624 u112 112)⟩,⟨⟨(R u4 Z335 4),(R (R Z6880 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u4 Z1828 4),Z3352,(R (R Z4944 u79 79) u90 90)⟩,⟨⟨(R u78 Z685 78),(R (R (R Z7422 u16 16) u64 64) u128 128),(R u78 Z685 78),(R u78 Z685 78)⟩,(R u103 Z2057 103),Z3735,Z5230⟩,⟨⟨(R u53 Z1038 53),(R (R Z7829 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2414,(R (R Z4112 u79 79) u124 124),Z5524⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5824 u114 114) u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R (R Z1499 u89 89) u125 125),Z2875,(R (R Z4658 u112 112) u120 120)⟩,⟨⟨(R u1 Z389 1),(R (R Z6991 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1871,Z3417,(R (R Z4995 u79 79) u112 112)⟩,⟨⟨(R u78 Z704 78),(R (R (R Z7485 u16 16) u64 64) u128 128),(R u78 Z704 78),(R u78 Z704 78)⟩,Z2215,Z3823,(R (R Z5296 u112 112) u126 126)⟩,⟨(R u86 Z1115 86),(R u57 (R u53 Z2512 53) 57),(R Z4244 u124 124),(R Z5563 u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1569,Z3072,(R Z4690 u114 114)⟩,⟨⟨(R Z541 u79 79),(R (R Z7117 u64 64) u128 128),(R Z541 u79 79),(R Z541 u79 79)⟩,Z1949,Z3540,(R (R Z5034 u79 79) u126 126)⟩,⟨⟨Z864,(R (R Z7642 u64 64) u128 128),Z864,Z864⟩,(R u106 Z2272 106),Z3873,(R Z5354 u90 90)⟩,⟨Z1151,Z2666,(R Z4405 u120 120),(R Z5583 u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5870 u120 120) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1712,(R Z3233 u64 64),(R Z4728 u124 124)⟩,⟨⟨(R u68 Z592 68),(R (R Z7256 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u103 Z2018 103),Z3641,(R (R (R Z5052 u79 79) u120 120) u126 126)⟩,⟨⟨(R u4 Z978 4),(R (R Z7747 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2351,(R Z4055 u79 79),(R Z5396 u90 90)⟩,⟨(R u86 Z1209 86),(R u53 Z2729 53),(R Z4508 u126 126),(R (R Z5689 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5800 u112 112) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1447,(R u53 Z2807 53),Z4632⟩,⟨⟨(R u4 Z347 4),(R (R Z6900 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1836 4),Z3372,(R (R (R Z4950 u79 79) u90 90) u126 126)⟩,⟨⟨(R u78 Z689 78),(R (R (R Z7443 u16 16) u64 64) u128 128),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u106 Z2173 106),Z3749,Z5234⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z7839 u64 64) u128 128),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,Z2439,(R Z4119 u79 79),(R Z5529 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5833 u120 120) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1507,(R Z2883 u64 64),(R (R Z4668 u112 112) u126 126)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z7021 u64 64) u128 128),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u117 (R u103 Z1900 103) 117),Z3424,(R Z5001 u79 79)⟩,⟨⟨Z719,(R (R Z7530 u64 64) u128 128),Z719,Z719⟩,Z2233,Z3829,(R Z5309 u120 120)⟩,⟨(R u86 Z1120 86),(R Z2582 u58 58),(R Z4260 u90 90),(R (R Z5568 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5852 u112 112) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u91 Z1597 91),(R (R Z3078 u58 58) u64 64),(R Z4700 u124 124)⟩,⟨⟨(R u4 Z560 4),(R (R Z7162 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1972,Z3593,(R (R (R Z5039 u79 79) u112 112) u124 124)⟩,⟨⟨Z917,(R (R Z7666 u64 64) u128 128),Z917,Z917⟩,Z2316,Z3877,(R Z5358 u90 90)⟩,⟨Z1161,Z2677,(R Z4416 u126 126),(R Z5673 u112 112)⟩⟩,⟨⟨⟨Z228,(R Z6733 u16 16),Z228,Z228⟩,(R Z1761 u114 114),Z3257,(R Z4923 u79 79)⟩,⟨⟨(R Z620 u14 14),(R (R Z7282 u64 64) u128 128),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u103 Z2024 103),Z3675,(R (R Z5056 u79 79) u126 126)⟩,⟨⟨(R u4 Z989 4),(R (R Z7765 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u106 Z2379 106),(R Z4076 u79 79),(R (R Z5402 u90 90) u112 112)⟩,⟨Z1300,(R u117 Z2737 117),Z4592,(R (R Z5694 u114 114) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5704 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u91 Z1373 91),(R u117 Z2751 117),(R Z4606 u120 120)⟩,⟨⟨Z289,(R Z6791 u16 16),Z289,Z289⟩,(R u103 Z1803 103),Z3317,(R (R Z4933 u79 79) u120 120)⟩,⟨⟨Z645,(R (R Z7342 u64 64) u128 128),Z645,Z645⟩,Z2030,Z3719,(R Z5203 u90 90)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7795 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2402,(R (R Z4094 u79 79) u112 112),(R (R (R Z5412 u90 90) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5814 u124 124) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1471,(R u53 Z2821 53),(R Z4644 u126 126)⟩,⟨⟨(R u68 Z367 68),(R Z6935 u16 16),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u68 Z1854 68),Z3382,(R Z4974 u79 79)⟩,⟨⟨(R u78 Z694 78),(R Z7466 u16 16),(R u78 Z694 78),(R u78 Z694 78)⟩,(R u122 (R u106 Z2178 106) 122),Z3763,Z5277⟩,⟨⟨(R u117 Z1065 117),(R (R Z7851 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2456,Z4208,Z5554⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5838 u112 112) u114 114),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u32 Z1556 32),(R u57 Z2928 57),(R (R Z4678 u114 114) u120 120)⟩,⟨⟨Z493,(R (R Z7033 u64 64) u128 128),Z493,Z493⟩,Z1924,Z3445,(R (R Z5026 u79 79) u124 124)⟩,⟨⟨Z725,(R (R Z7587 u64 64) u128 128),Z725,Z725⟩,Z2247,Z3858,(R (R Z5333 u90 90) u112 112)⟩,⟨(R u86 Z1126 86),Z2649,(R Z4296 u90 90),(R (R Z5573 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5862 u114 114) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u32 Z1617 32),(R (R Z3179 u58 58) u64 64),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨(R u68 Z580 68),(R Z7191 u16 16),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u103 Z2007 103),Z3614,(R (R (R Z5045 u79 79) u114 114) u126 126)⟩,⟨⟨(R u91 Z954 91),(R (R Z7686 u64 64) u128 128),(R u91 Z954 91),(R u91 Z954 91)⟩,Z2325,Z3882,(R (R Z5383 u90 90) u112 112)⟩,⟨Z1177,(R (R Z2716 u114 114) u124 124),Z4494,Z5679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5789 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u53 Z2755 53),(R Z4616 u126 126)⟩,⟨⟨(R Z304 u39 39),(R (R Z6855 u64 64) u128 128),(R Z304 u39 39),(R Z304 u39 39)⟩,(R u4 Z1822 4),Z3339,(R (R Z4938 u79 79) u90 90)⟩,⟨⟨(R u78 Z681 78),(R (R Z7394 u64 64) u128 128),(R u78 Z681 78),(R u78 Z681 78)⟩,(R Z2052 u39 39),Z3729,Z5226⟩,⟨⟨(R u68 Z1015 68),Z7819,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2408,(R Z4104 u79 79),(R (R Z5416 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5820 u112 112) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R Z1495 u89 89) u125 125),(R u117 (R u103 Z2846 103) 117),(R (R Z4652 u112 112) u114 114)⟩,⟨⟨(R u68 Z378 68),(R (R Z6958 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u68 Z1862 68),Z3412,(R Z4978 u79 79)⟩,⟨⟨(R u78 Z701 78),(R (R (R Z7478 u16 16) u64 64) u128 128),(R u78 Z701 78),(R u78 Z701 78)⟩,Z2196,Z3780,(R Z5289 u124 124)⟩,⟨(R u86 Z1105 86),(R (R Z2477 u16 16) u64 64),(R Z4238 u120 120),(R Z5559 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5843 u112 112) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u32 Z1563 32),(R u57 Z3002 57),(R (R Z4684 u114 114) u124 124)⟩,⟨⟨Z515,(R Z7078 u16 16),Z515,Z515⟩,Z1942,Z3495,(R Z5031 u79 79)⟩,⟨⟨(R u1 Z814 1),(R (R Z7626 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2266 u42 42),Z3862,(R (R Z5337 u90 90) u124 124)⟩,⟨Z1135,(R Z2662 u113 113),(R Z4310 u90 90),Z5580⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5866 u124 124) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z3183 u58 58),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u68 Z587 68),(R (R Z7226 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u103 Z2012 103),Z3633,(R (R Z5049 u79 79) u126 126)⟩,⟨⟨Z966,(R (R Z7722 u64 64) u128 128),Z966,Z966⟩,(R (R Z2347 u105 105) u125 125),Z3886,(R (R Z5393 u90 90) u120 120)⟩,⟨(R u32 Z1191 32),(R u53 Z2724 53),(R Z4502 u124 124),(R Z5685 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5795,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1406 32),(R u53 Z2761 53),(R Z4626 u114 114)⟩,⟨⟨(R u4 Z340 4),(R (R Z6882 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u4 Z1831 4),Z3353,(R (R (R Z4945 u79 79) u90 90) u112 112)⟩,⟨⟨(R u78 Z686 78),(R Z7428 u16 16),(R u78 Z686 78),(R u78 Z686 78)⟩,(R u103 Z2060 103),Z3738,(R Z5231 u120 120)⟩,⟨⟨(R u53 Z1041 53),(R (R Z7832 u64 64) u128 128),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2417,(R (R Z4116 u79 79) u126 126),(R Z5525 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5826 u114 114) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1500,Z2878,(R (R Z4660 u112 112) u120 120)⟩,⟨⟨(R u1 Z392 1),(R (R Z7000 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u53 Z1877 53),Z3418,(R Z4997 u79 79)⟩,⟨⟨Z716,(R (R (R Z7487 u16 16) u64 64) u128 128),Z716,Z716⟩,Z2220,Z3826,(R Z5303 u120 120)⟩,⟨(R u86 Z1116 86),(R u57 (R u53 Z2518 53) 57),(R Z4246 u126 126),(R Z5564 u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5849 u112 112) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1573,(R (R Z3073 u58 58) u64 64),(R Z4692 u114 114)⟩,⟨⟨(R u4 Z548 4),Z7132,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1951,Z3566,(R Z5035 u79 79)⟩,⟨⟨(R Z885 u22 22),(R (R Z7651 u64 64) u128 128),(R Z885 u22 22),(R Z885 u22 22)⟩,(R (R Z2293 u112 112) u124 124),Z3874,(R Z5355 u90 90)⟩,⟨Z1156,Z2667,(R Z4406 u120 120),(R (R Z5584 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5871 u120 120) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1718,(R Z3234 u64 64),(R Z4730 u126 126)⟩,⟨⟨Z599,(R (R Z7264 u64 64) u128 128),Z599,Z599⟩,(R u103 Z2020 103),Z3644,(R (R Z5053 u79 79) u120 120)⟩,⟨⟨(R u4 Z980 4),(R (R Z7753 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2356,(R Z4056 u79 79),(R (R (R Z5399 u90 90) u112 112) u120 120)⟩,⟨(R u86 Z1211 86),(R u53 Z2731 53),Z4509,(R (R Z5690 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5801 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1450,(R u53 Z2808 53),(R Z4634 u120 120)⟩,⟨⟨(R u4 Z353 4),(R Z6902 u16 16),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u4 Z1837 4),Z3373,(R (R Z4951 u79 79) u90 90)⟩,⟨⟨(R u78 Z690 78),(R Z7450 u16 16),(R u78 Z690 78),(R u78 Z690 78)⟩,(R u122 (R u106 Z2174 106) 122),Z3756,Z5249⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z7842 u64 64) u128 128),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,(R u103 Z2441 103),(R Z4120 u79 79),(R Z5530 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5834 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u32 Z1513 32),(R Z2884 u64 64),(R Z4670 u112 112)⟩,⟨⟨(R Z464 u42 42),Z7023,(R Z464 u42 42),(R Z464 u42 42)⟩,(R u117 Z1905 117),Z3425,(R Z5021 u79 79)⟩,⟨⟨Z720,(R (R Z7538 u64 64) u128 128),Z720,Z720⟩,(R (R Z2236 u105 105) u123 123),Z3830,(R (R Z5310 u124 124) u126 126)⟩,⟨(R u86 Z1122 86),Z2613,(R Z4268 u90 90),(R (R Z5569 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5855 u114 114) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1603 u79 79) u96 96),(R u57 (R u53 Z3110 53) 57),(R Z4702 u126 126)⟩,⟨⟨(R u4 Z561 4),(R (R Z7169 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1973,Z3594,(R (R (R Z5040 u79 79) u112 112) u126 126)⟩,⟨⟨Z924,(R (R Z7672 u64 64) u128 128),Z924,Z924⟩,Z2318,Z3878,(R (R Z5359 u90 90) u120 120)⟩,⟨Z1163,Z2684,Z4420,(R Z5674 u114 114)⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),(R Z6749 u16 16),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,Z1765,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4925 u79 79)⟩,⟨⟨(R Z621 u14 14),Z7288,(R Z621 u14 14),(R Z621 u14 14)⟩,(R u103 Z2025 103),Z3690,(R Z5194 u90 90)⟩,⟨⟨(R u4 Z990 4),(R (R Z7767 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u106 (R u78 Z2381 78) 106),(R Z4088 u79 79),(R (R (R Z5406 u90 90) u114 114) u126 126)⟩,⟨Z1302,(R u117 Z2740 117),(R Z4594 u112 112),(R (R Z5696 u114 114) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16456 ok16456)
