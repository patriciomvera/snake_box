import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s31773 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342681) (lf 101166881374256) (lf 90117)) (node (lf 1035920284480454790) (lf 1144052852877934716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663115) (lf 9298086853637220974644) (lf 1663115) (lf 1663115)) (node (lf 7584194605) (lf 9371981942711529554020) (lf 7584194605) (lf 7584194605))) (node (node (lf 1646725) (lf 3539327) (lf 8560262135479863541828) (lf 1646725)) (node (lf 8781505959783715618958) (lf 1135020366399242318) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728707) (lf 14362001492) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 7010429357724455305228) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 98961684070405) (lf 1204243) (lf 1204243)) (node (lf 16711622837) (lf 1008908577555300396) (lf 16711622837) (lf 16711622837)) (node (lf 14765605018) (lf 8855446063959214129210) (lf 14765605018) (lf 14765605018)) (node (lf 139104127525053) (lf 7010609502809062080526) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550627467) (lf 125351037075461) (lf 12550627467) (lf 12550627467)) (node (lf 13356277955) (lf 9297996778346138517550) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 8412724217184495861838) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391789) (lf 104463671476246) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597573) (lf 3539301) (lf 103366441533496) (lf 1597573)) (node (lf 12416524455) (lf 95668115439662) (lf 12416524455) (lf 12416524455)) (node (lf 61028331806791) (lf 8486511179185817124916) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449927759) (lf 15234875406) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 126454441230341) (lf 127557308317776) (lf 13624254603)) (node (lf 3557187619) (lf 1144037461258649696) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 126458870415456) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980582645) (lf 96766418878476) (lf 16980582645) (lf 16980582645))) (node (node (lf 3556974613) (lf 1144013270325116980) (lf 3556974613) (lf 3556974613)) (node (lf 103916399648923) (lf 1144027563506122796) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690001999) (lf 1035941170838618188) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204243271870) (lf 6936714443421567451156) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10671579287) (lf 117653516222471) (lf 10671579287) (lf 10671579287)) (node (lf 125357748953220) (lf 1116988373153251374) (lf 125357748953220) (lf 125357748953220)) (node (lf 66528037642313) (lf 1008923970718318676) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522869) (lf 8117450182627737239578) (lf 3522869) (lf 3522869)))) (node (node (node (lf 565253) (lf 3457393) (lf 104466221613116) (lf 565253)) (node (lf 12550758563) (lf 12483543098) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416623758) (lf 9372062981116543303732) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129454063665) (lf 15235055652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961448974183116652550) (lf 113254932512773) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 963865983540641836) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270018969750) (lf 138555109113976) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17114783975) (lf 8117450174931155845132) (lf 17114783975) (lf 17114783975))) (node (node (lf 711652314142883974) (lf 15033491552) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389107765) (lf 1144039658134208556) (lf 8389107765) (lf 8389107765)) (node (lf 15101305041) (lf 1135024762163740748) (lf 15101305041) (lf 15101305041)) (node (lf 3211535) (lf 103364025614356) (lf 3211535) (lf 3211535))) (node (node (lf 2617548835) (lf 138546787287047) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 12080218164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803241) (lf 1144039658134208596) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342661) (lf 101166076067876) (lf 3342661) (lf 3342661)))) (node (node (node (lf 204805) (lf 3506553) (lf 7305793463174249873470) (lf 204805)) (node (lf 26941189316623) (lf 1026922980225876026) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595473) (lf 15033172044) (lf 132505178595473) (lf 132505178595473)) (node (lf 974965) (lf 15235416144) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 11678048302) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 1144013269854748716) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930391) (lf 9150512904345811009594) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531563521933528) (lf 7969669057857863204878) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1253525) (lf 102263507550266) (lf 1253525) (lf 1253525)) (node (lf 105015911243935) (lf 102266258800686) (lf 105015911243935) (lf 105015911243935)) (node (lf 130307766132901) (lf 1117024657037197388) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440925) (lf 9932881940) (lf 3440925) (lf 3440925))) (node (node (lf 99517145063587) (lf 1144039658738401380) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564270279) (lf 8855274923874838855732) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 9150666042126304673878) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178833) (lf 6936768496512700645414) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286727) (lf 3318163) (lf 7969849220534656024624) (lf 286727)) (node (lf 2751782949) (lf 102265185058860) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 1035926877187506228) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 9372063007504822370404) (lf 8389501005) (lf 8389501005))) (node (node (lf 1384601) (lf 10604290092) (lf 127556503011396) (lf 1384601)) (node (lf 62125695672337) (lf 125354929586260) (lf 62125695672337) (lf 62125695672337)) (node (lf 46734814781461) (lf 16107044948) (lf 46734814781461) (lf 46734814781461)) (node (lf 1108019663920054450) (lf 81373255860236) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10134659219) (lf 1008905281637974068) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 1144016568389681196) (lf 16711622809) (lf 16711622809)) (node (lf 53332555767885) (lf 8486529196882861523002) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104060407996) (lf 104463134605326) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 6241345557) (lf 136348368306252) (lf 6241345557) (lf 6241345557)) (node (lf 14161600707) (lf 1035923578652557358) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 8486529207877977800782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 120956346138646) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597575) (lf 3457383) (lf 855785090578890808) (lf 1597575)) (node (lf 15637749925) (lf 1008901984646594606) (lf 15637749925) (lf 15637749925)) (node (lf 52232104501263) (lf 8486529193584326639668) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449731119) (lf 936830092997951508) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476885643) (lf 139648580960263) (lf 127557845188696) (lf 11476885643)) (node (lf 12148170915) (lf 1144039660281905252) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 139653010145376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549813) (lf 7674692288364302270476) (lf 16980549813) (lf 16980549813))) (node (node (lf 83572884127876) (lf 622597) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844155546) (lf 131948912214060) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1576312652513853518) (lf 1144027563506122828) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3416479) (lf 90169885884436) (lf 3416479) (lf 3416479))) (node (node (lf 12819095703) (lf 125351037140997) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821732469624815622) (lf 8855401021365870575662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404901) (lf 1135024762163740756) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309881) (lf 118757591285786) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1613957) (lf 3359091) (lf 7969885255928744820796) (lf 1613957)) (node (lf 33538393350181) (lf 14362591318) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434573) (lf 12482936890) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 1022420481854636088) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 96216999387275) (lf 125351036813317) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025196665124454420) (lf 1135002771930857516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882133) (lf 102260219150394) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 7969930265536739541004) (lf 2039929) (lf 2039929))) (node (node (lf 963857191810515078) (lf 15436128358) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 139100906021045) (lf 1117024657037197356) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 1080987063388209228) (lf 843875) (lf 843875)) (node (lf 3326223) (lf 8117423157731438084116) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 1117010363385823237) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 123157382692916) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 1117024657037197396) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260743) (lf 7674701308757696561188) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335889) (lf 3391869) (lf 7674737351848366751806) (lf 335889)) (node (lf 91277957880799342247591950) (lf 10603888716) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1008921229322158224) (lf 16643981388) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974947) (lf 14496522328) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1026916381478387758) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 688172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930377) (lf 1008908577555513402) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531562716496056) (lf 8560027918612425900046) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1777817) (lf 1026922978548154426) (lf 1777817) (lf 1777817)) (node (lf 12819341489) (lf 117659421818926) (lf 12819341489) (lf 12819341489)) (node (lf 9003074085041039229124) (lf 1144052852273938508) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178789) (lf 7010501420816051503126) (lf 3178789) (lf 3178789))) (node (node (lf 1026913085091496068) (lf 1117019160351539302) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012101) (lf 963869282075770932) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 9372062999808240975958) (lf 1941675) (lf 1941675)) (node (lf 3375445) (lf 101166210285606) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 108863462883376) (lf 548875)) (node (lf 3288670245) (lf 117658348077100) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947140) (lf 1144013269855010868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980517101) (lf 9298276032309361573990) (lf 16980517101) (lf 16980517101))) (node (node (lf 1006739467) (lf 1294469) (lf 118760544075846) (lf 1006739467)) (node (lf 11879702697) (lf 138549069316180) (lf 11879702697) (lf 11879702697)) (node (lf 51132995510293) (lf 123159664394326) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 84671790792716) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403111059) (lf 1035926879268028468) (lf 10403111059) (lf 10403111059)) (node (lf 34638710399003) (lf 123151745384492) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321741) (lf 9150666026733141884986) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 118756785979406) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4093812749) (lf 113255335444485) (lf 4093812749) (lf 4093812749)) (node (lf 55531042086981) (lf 927837186387722286) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 9298194954321929224270) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244337) (lf 90170288537626) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3391851) (lf 114361557975096) (lf 1335443)) (node (lf 1400875) (lf 12080889908) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 8855473082258443518004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 1022425977131155478) (lf 16175194287) (lf 16175194287))) (node (node (lf 5167489035) (lf 98964972404780) (lf 5167489035) (lf 5167489035)) (node (lf 837768498751226002) (lf 1135039058096914544) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 138553766936676) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 103363488743436) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 688133) (lf 1237015) (lf 1237015)) (node (lf 33539064504365) (lf 1035945568885194796) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690018385) (lf 126450682986572) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 7674638249566820237332) (lf 3178761) (lf 3178761))) (node (node (lf 855771350710796430) (lf 126452763508820) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127007486189767) (lf 8486511175887282241582) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404841) (lf 1080987063388209236) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 7010510435711887654948) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3506547) (lf 114361826410556) (lf 581639)) (node (lf 90673421238059478307651620) (lf 16107421808) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192777) (lf 126456320278586) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 12617277500) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113810124955787) (lf 136347495268357) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915996995749) (lf 98961147199532) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287332377) (lf 1080966172667117626) (lf 53332287332377) (lf 53332287332377)) (node (lf 13872496543863466033208) (lf 118756651761676) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972893719) (lf 16912449541) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 1144052852273938476) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 1035953265466703948) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 8117450179329202356244) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 1035953265466703877) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 136351522422836) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 1144050653250650196) (lf 893027) (lf 893027)) (node (lf 3440973) (lf 107763145932836) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1106053) (lf 3506557) (lf 118760007204926) (lf 1106053)) (node (lf 131403519221903) (lf 136350046027852) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080987069898621072) (lf 117661569302606) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 679987) (lf 15571116136) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 1135002772535476270) (lf 11879456911) (lf 11879456911)) (node (lf 66524279119913) (lf 16107044908) (lf 66524279119913) (lf 66524279119913)) (node (lf 1117015867454570648) (lf 1135009369000935482) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007675) (lf 91268994875406) (lf 1007675) (lf 1007675))) (node (node (lf 3959644171) (lf 1135009369000722437) (lf 3959644171) (lf 3959644171)) (node (lf 1564849) (lf 136351119769646) (lf 1564849) (lf 1564849)) (node (lf 9003074083391570215076) (lf 1117005965339295822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 101165136543766) (lf 3309861) (lf 3309861))) (node (node (lf 1368103) (lf 1135039055815114757) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1116991671688069172) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 9150612004428334268512) (lf 1859787) (lf 1859787)) (node (lf 3490133) (lf 104464745218086) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 11811930160) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 138549069316140) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939107644646129676) (lf 9150548929844295155764) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 9372081032898448162936) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812062219) (lf 113260301967438) (lf 8560262142076933308496) (lf 1812062219)) (node (lf 16174686353) (lf 1117010365936238678) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726246480931749908) (lf 136353804124246) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566517) (lf 90169349013516) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 1116991672560844852) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 138546787221548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 9372080998813587701818) (lf 8389369941) (lf 8389369941)) (node (lf 17114775790) (lf 82473304375316) (lf 17114775790) (lf 17114775790))) (node (node (lf 1279072875734843412) (lf 1144027563976278094) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 109964384813188) (lf 963865983540953134) (lf 109964384813188) (lf 109964384813188)) (node (lf 66528037642341) (lf 9372026966613175435342) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391797) (lf 7674692296060883664922) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3285391) (lf 127555697705016) (lf 1089541)) (node (lf 3959775267) (lf 1008905283181477940) (lf 3959775267) (lf 3959775267)) (node (lf 1071971074416656582) (lf 9150666023434607001652) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114718415) (lf 15234973722) (lf 17114718415) (lf 17114718415))) (node (node (lf 79174300680324) (lf 102263507337260) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538661834789) (lf 11677319212) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108004270019068102) (lf 139653412798566) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7986798679) (lf 8117423153333391573004) (lf 7986798679) (lf 7986798679))) (node (node (lf 1252047976952643590) (lf 14362386518) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 68723570860077) (lf 1144031961552699436) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585320401457348688) (lf 1008923970718318668) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326217) (lf 7231970434992514236436) (lf 3326217) (lf 3326217))) (node (node (lf 1843353) (lf 136347495596037) (lf 1843353) (lf 1843353)) (node (lf 127008023044291) (lf 9371981913024715604014) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388457) (lf 1035953265466703956) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3408249) (lf 120958896275516) (lf 1630343)) (node (lf 1433647) (lf 102265185206330) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 139650460008506) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8892402629997261095088) (lf 1022435875957178438) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7600842263877932630150) (lf 139646903238700) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 1008905279020367916) (lf 101716973625493) (lf 101716973625493)) (node (lf 103971162662587912732344344) (lf 927843783457488954) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905641238745) (lf 7010429358823966933006) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10268893333) (lf 17046757502) (lf 10268893333) (lf 10268893333)) (node (lf 17114325179) (lf 7896017207143898185774) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 1144039658134208588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 114359142055956) (lf 3293463) (lf 3293463))) (node (node (lf 55528894341157) (lf 1117018060839911524) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 837768492375031860) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 9150611998930776129622) (lf 909387) (lf 909387)) (node (lf 3359055) (lf 120957285662756) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1646727) (lf 3408255) (lf 7969930296323065118788) (lf 1646727)) (node (lf 7010555477762724118670) (lf 963883580558852174) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704933395) (lf 131955220676686) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 78074720927756) (lf 2007251) (lf 2007251))) (node (node (lf 14026940557) (lf 837768490630152197) (lf 14026940557) (lf 14026940557)) (node (lf 1405189058262794264) (lf 102259682132012) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14832787611) (lf 8855401027962940342330) (lf 14832787611) (lf 14832787611)) (node (lf 14020088513050675216444) (lf 96766553096206) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 102815008776331) (lf 5637767173) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515697) (lf 7896044228741662457902) (lf 1515697) (lf 1515697)) (node (lf 108203214782563847118798886) (lf 8855401038958056620110) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260711) (lf 846759199626461206) (lf 3260711) (lf 3260711))) (node (node (lf 10847144907794660253702) (lf 1144050653250650117) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893198019) (lf 8265069185507607035956) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 9371981940512506298464) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 127554489745446) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 846773493277622320) (lf 155653)) (node (lf 1035923583082487942) (lf 95668115193900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51132458688581) (lf 963869282075836468) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501029) (lf 9298240002412830916708) (lf 8389501029) (lf 8389501029))) (node (node (lf 1253521) (lf 1089543) (lf 118760409858116) (lf 1253521)) (node (lf 8781505959233624260750) (lf 1144027565653999694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728659) (lf 15033172052) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 98964972666932) (lf 1543675923) (lf 1543675923)) (node (lf 136901614280873) (lf 1080966172666970156) (lf 136901614280873) (lf 136901614280873)) (node (lf 120960373571738) (lf 9150593969139103825978) (lf 120960373571738) (lf 120960373571738)) (node (lf 139104597410012) (lf 8560136005003482988558) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 837756402512576650) (lf 126450682920965) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624713411) (lf 95663149383726) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 9150593980134220103758) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440941) (lf 108861718052886) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1138823) (lf 3359079) (lf 7231979461982978293816) (lf 1138823)) (node (lf 15637749927) (lf 927837191353778222) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 8855446060660679245876) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 1022407285298987028) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 126454441230343) (lf 120960775323736) (lf 10403045515)) (node (lf 3959840803) (lf 1035953269224816740) (lf 3959840803) (lf 3959840803)) (node (lf 52232775720983) (lf 131956428636256) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114405) (lf 7010591487311040937996) (lf 16712114405) (lf 16712114405))) (node (node (lf 5704687637) (lf 1144013270459334708) (lf 5704687637) (lf 5704687637)) (node (lf 105015911211163) (lf 117653516222508) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 1080977167783411788) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 7010501419716539875348) (lf 3162371) (lf 3162371))) (node (node (lf 10671579279) (lf 123151745449989) (lf 10671579279) (lf 10671579279)) (node (lf 1630279) (lf 1135002771931168814) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 1026938369496236116) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178809) (lf 107762474844186) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1155205) (lf 3482023) (lf 8117450201319434911804) (lf 1155205)) (node (lf 12550758539) (lf 1294412) (lf 12550758539) (lf 12550758539)) (node (lf 1071970524325265550) (lf 9372080995515052818484) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992464) (lf 15235072038) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9961593089371192508422) (lf 5637505029) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538661720085) (lf 1008901980485435436) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108003719927611542) (lf 139654620758136) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783959) (lf 8560172032700990390284) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 15301640197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107757) (lf 1117019159478976556) (lf 8389107757) (lf 8389107757)) (node (lf 15101272273) (lf 1144031961552699468) (lf 15101272273) (lf 15101272273)) (node (lf 3244303) (lf 7231979442191768993812) (lf 3244303) (lf 3244303))) (node (node (lf 3422855203) (lf 139646903238740) (lf 3422855203) (lf 3422855203)) (node (lf 8486466157489772093574) (lf 113261777895476) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052579048063176) (lf 1117019159478976596) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162439) (lf 103365099356196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335877) (lf 3187075) (lf 7674728344649111994430) (lf 335877)) (node (lf 34637904994319) (lf 1135009371282964538) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353737) (lf 15301640268) (lf 132506252353737) (lf 132506252353737)) (node (lf 958563) (lf 124809066037336) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 837765197128482862) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 12482723884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509721) (lf 9298086856935755857978) (lf 123709622509721) (lf 123709622509721)) (node (lf 1121531563521933496) (lf 82472901722126) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416393365) (lf 1008908577555300357) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866527) (lf 11677564974) (lf 140200551866527) (lf 140200551866527)) (node (lf 134705812644037) (lf 1144046255204073548) (lf 134705812644037) (lf 134705812644037)) (node (lf 3473693) (lf 127553281785876) (lf 3473693) (lf 3473693))) (node (node (lf 125906229436579) (lf 1080990361923141637) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 9297996781644673400884) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 9298239994716249522262) (lf 1958125) (lf 1958125)) (node (lf 3211601) (lf 8560081975002093977638) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548871) (lf 3342687) (lf 104465416306736) (lf 548871)) (node (lf 3288670247) (lf 10603823148) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 1080962874132299828) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 9372081021903331885156) (lf 8389500973) (lf 8389500973))) (node (node (lf 1646745) (lf 95668115906606) (lf 8560226107782356140102) (lf 1646745)) (node (lf 11215841098488869093392) (lf 126454441230420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133264076869) (lf 16643981396) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 82472767504396) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 1026919677798285317) (lf 10403094675) (lf 10403094675)) (node (lf 1116994424494424216) (lf 113254932774956) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725987057749) (lf 8855464078357723643962) (lf 68725987057749) (lf 68725987057749)) (node (lf 1139544861982818492) (lf 107761669537806) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 4093861901) (lf 138546787221509) (lf 4093861901) (lf 4093861901)) (node (lf 8338874188302428700867) (lf 1080959575597350958) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 9298185947122674466894) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457327) (lf 10067099670) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3178857) (lf 104465953177656) (lf 1204363)) (node (lf 12416589993) (lf 1035923582410866734) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929465414) (lf 8855464075059188760628) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 972858890016981012) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 95666437472300) (lf 14764720220) (lf 13624369291)) (node (lf 12148170899) (lf 1117019162029260902) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 126459138850916) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443547829) (lf 7969840193544191967244) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 1089612) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846779546229620890) (lf 136347495596076) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1576329145255452750) (lf 117653516222540) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3449251) (lf 91269397528596) (lf 3449251) (lf 3449251))) (node (node (lf 12819095695) (lf 125353251864660) (lf 12819095695) (lf 12819095695)) (node (lf 98531217821735768226848774) (lf 9150548926545760272430) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835916005) (lf 1144031961552699476) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359035) (lf 120956614574106) (lf 3359035) (lf 3359035)))) (node (node (node (lf 122887) (lf 3391859) (lf 891816086621175868) (lf 122887)) (node (lf 26941055082509) (lf 15033679968) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 117660227125306) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074417) (lf 15235219512) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 96217938927759) (lf 125353251864620) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593222676) (lf 1144009971319816236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66526963769431) (lf 963872580610654266) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 8117504218126684389388) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253401) (lf 16107217008) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 1144046255204073516) (lf 16980091061) (lf 16980091061)) (node (lf 811075) (lf 1117015860944044108) (lf 811075) (lf 811075)) (node (lf 3195157) (lf 855765299369590804) (lf 3195157) (lf 3195157))) (node (node (lf 12013838499) (lf 1144031962157006934) (lf 12013838499) (lf 12013838499)) (node (lf 5436416071) (lf 125356405981236) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579047833768) (lf 1135039055815114836) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3342663) (lf 7969849213937586257956) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598033) (lf 3416479) (lf 936853182406590526) (lf 598033)) (node (lf 97318524510351) (lf 123155906297932) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080978823360086160) (lf 16912449612) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974931) (lf 14764761180) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 1035923580733145134) (lf 5436219409) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 14362001452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930329) (lf 1026922976333430842) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121530463204868280) (lf 90169483231246) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14564139161) (lf 1080966172666970117) (lf 14564139161) (lf 14564139161)) (node (lf 1564861) (lf 123156980039726) (lf 1564861) (lf 1564861)) (node (lf 9003074085041039229092) (lf 963883575726997582) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195173) (lf 90170020102166) (lf 3195173) (lf 3195173))) (node (node (lf 8412526037914533249156) (lf 1135033558256893957) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564335817) (lf 1008905279020564532) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 9372081014206750490710) (lf 1958115) (lf 1958115)) (node (lf 3391829) (lf 103365233573926) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 114361021104176) (lf 286739)) (node (lf 3825541157) (lf 125354929586220) (lf 3825541157) (lf 3825541157)) (node (lf 100344237589254090412032012) (lf 8265105214304626065460) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484325) (lf 9372063008604333998182) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812045835) (lf 1294471) (lf 120959567364166) (lf 1812045835)) (node (lf 11879702673) (lf 139648580960340) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632900) (lf 125358687682646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121131061) (lf 6936714439023520940044) (lf 8121131061) (lf 8121131061))) (node (node (lf 12013723795) (lf 1080962874132037637) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 126450682921004) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389402717) (lf 9298239979323086733370) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529086) (lf 120955809267726) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6241296397) (lf 113258623828046) (lf 6241296397) (lf 6241296397)) (node (lf 97926090784102505085681668) (lf 7896134300734210031662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 9371981930616901648462) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260721) (lf 96767358402586) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 3457387) (lf 118759604551736) (lf 1597587)) (node (lf 3154485291) (lf 837768497341087796) (lf 3154485291) (lf 3154485291)) (node (lf 114912858300615) (lf 9150620987438333214772) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 1022435872735952918) (lf 17114718439) (lf 17114718439))) (node (node (lf 5167521805) (lf 360453) (lf 5167521805) (lf 5167521805)) (node (lf 1482805) (lf 1144046257351671920) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 139653278580836) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147479) (lf 7231979437793722482700) (lf 8121147479) (lf 8121147479))) (node (node (lf 1252013892092182534) (lf 1089620) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 4094124085) (lf 1080981565829988396) (lf 4094124085) (lf 4094124085)) (node (lf 12986944728738600517712) (lf 131948912214092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227913) (lf 96766955749396) (lf 3227913) (lf 3227913))) (node (node (lf 1302681) (lf 131948912214021) (lf 1302681) (lf 1302681)) (node (lf 127008023060679) (lf 9371972905825460846638) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 1117015860944044116) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506491) (lf 91270471270436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1171591) (lf 3539315) (lf 972880879913992252) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 16644292728) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192721) (lf 131953878499386) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789224625) (lf 15235252284) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113811198828687) (lf 136348368306220) (lf 113811198828687) (lf 113811198828687)) (node (lf 103916265447589) (lf 927840484519739436) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426865737) (lf 1116994970222952506) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456473) (lf 120955675049996) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3825410069) (lf 16912523388) (lf 3825410069) (lf 3825410069)) (node (lf 174826577149998) (lf 98967723868206) (lf 174826577149998) (lf 174826577149998)) (node (lf 1859747) (lf 1080989262411497548) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 8560172037099036901396) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 1035953267547095140) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 138550545711156) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 1144052852273938516) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 8117504231320823922724) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187975) (lf 3539325) (lf 120959030493246) (lf 1187975)) (node (lf 96218744414351) (lf 138549069316172) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 123159127523406) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 6124958620587021942796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940559) (lf 1144009971790233646) (lf 14026940559) (lf 14026940559)) (node (lf 66524279119897) (lf 16643981356) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117012018962432152) (lf 1144016568389894202) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072701) (lf 6936768483318561112078) (lf 2072701) (lf 2072701))) (node (node (lf 1270046982567772170) (lf 1135009369605242938) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12685090993) (lf 138550143057966) (lf 12685090993) (lf 12685090993)) (node (lf 1892455) (lf 1135020364117213262) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 7010609507207108591638) (lf 3326245) (lf 3326245))) (node (node (lf 10846892702916925472774) (lf 1144046255204073477) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5302231115) (lf 1135006070465986612) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 9371972933313251541088) (lf 1859755) (lf 1859755)) (node (lf 3539285) (lf 114360350015526) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 127555160834096) (lf 1138821)) (node (lf 7046897705) (lf 139648580960300) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114897932) (lf 9298122882434240004148) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211023) (lf 1022420478901846028) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722763) (lf 10604290132) (lf 118761215164496) (lf 9597722763)) (node (lf 1080961229026295952) (lf 1135024764445753430) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974726248130400518164) (lf 138552827412566) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852564565) (lf 7010510422517748121612) (lf 7852564565) (lf 7852564565))) (node (node (lf 7748434236364146507923) (lf 1116991671687872519) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 139646433067052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 113255335444556) (lf 8389369933) (lf 8389369933)) (node (lf 140204243271870) (lf 7231817312605183361044) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1279072875734843404) (lf 1144027564110495822) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 1026930679425286276) (lf 1008901980485746734) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227497) (lf 9298276019115222040654) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424565) (lf 103364428267546) (lf 3424565) (lf 3424565)))) (node (node (node (lf 106501) (lf 3375473) (lf 7674701321951836094524) (lf 106501)) (node (lf 11745452195) (lf 1116991674238566452) (lf 11745452195) (lf 11745452195)) (node (lf 936862535504150670) (lf 9298239976024551850036) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114718383) (lf 1022413883442593828) (lf 17114718383) (lf 17114718383))) (node (node (lf 9463480452) (lf 102263641554988) (lf 9463480452) (lf 9463480452)) (node (lf 29140480991253) (lf 95662612267052) (lf 29140480991253) (lf 29140480991253)) (node (lf 972895731106496662) (lf 136355548954736) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114800375) (lf 855760901323079692) (lf 17114800375) (lf 17114800375))) (node (node (lf 118207768879251) (lf 15033171973) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107771) (lf 1117015860944044076) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401323098192) (lf 1026938369496236108) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195149) (lf 7674692292762348781588) (lf 3195149) (lf 3195149))) (node (node (lf 1843345) (lf 136348368306260) (lf 1843345) (lf 1843345)) (node (lf 127008023109831) (lf 9298239972726016966702) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 1080989262411497556) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 96768029491236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204807) (lf 3424633) (lf 1044938474623057980) (lf 204807)) (node (lf 26941189349415) (lf 927843788423544890) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901350691461164236816) (lf 13825065036) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919390896) (lf 124807858077766) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7600842271574581174406) (lf 139647037456428) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 134702591025317) (lf 1080962874132037676) (lf 134702591025317) (lf 134702591025317)) (node (lf 103972048106303450790821912) (lf 8265069188806141919290) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641238713) (lf 8559955861018387841038) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1253527) (lf 102259682131973) (lf 1253527) (lf 1253527)) (node (lf 12819226783) (lf 8264952088618760306734) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280612) (lf 1117019159478976588) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 118757188632596) (lf 3326231) (lf 3326231))) (node (node (lf 88253503491431971867082756) (lf 1117018059967332359) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 7896044232040197341236) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 9371972927815693402198) (lf 909355) (lf 909355)) (node (lf 3408207) (lf 11006623780) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1187973) (lf 3441023) (lf 8117504248913009967172) (lf 1187973)) (node (lf 8781505959783715651750) (lf 1008919576832639054) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 136353267253326) (lf 1761491) (lf 1761491)) (node (lf 2007219) (lf 6124985642184786214924) (lf 2007219) (lf 2007219))) (node (node (lf 1450129) (lf 837768495663366196) (lf 1450129) (lf 1450129)) (node (lf 11511308765289616048152) (lf 927843783054671916) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832722075) (lf 9150548933142830039098) (lf 14832722075) (lf 14832722075)) (node (lf 14020088513050138345532) (lf 7010591488410552565774) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10671579275) (lf 8926167116) (lf 10671579275) (lf 10671579275)) (node (lf 104466222612656) (lf 8264979110216524578862) (lf 104466222612656) (lf 104466222612656)) (node (lf 108203214782563297027211302) (lf 9150548944137946316878) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 103364159832086) (lf 3309863) (lf 3309863))) (node (node (lf 127005338427555) (lf 1144050653720461432) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695947) (lf 8486430114392524308532) (lf 1695947) (lf 1695947)) (node (lf 7584194661) (lf 9372063005305799114848) (lf 7584194661) (lf 7584194661)) (node (lf 3178841) (lf 7010591507102250238000) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 103365904662576) (lf 548869)) (node (lf 1035923583015338118) (lf 98966650126380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1008905279020630068) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 9372026978707803340900) (lf 7315693645) (lf 7315693645))) (node (node (lf 1384593) (lf 8926167047) (lf 120959433146436) (lf 1384593)) (node (lf 1450033) (lf 117658348077140) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 15301640276) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859763) (lf 8117234002149041668108) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 98961684070407) (lf 1812111379) (lf 1812111379)) (node (lf 136901614280857) (lf 1116994970222805036) (lf 136901614280857) (lf 136901614280857)) (node (lf 14094516378) (lf 9298167921729048674362) (lf 14094516378) (lf 14094516378)) (node (lf 139104597409980) (lf 103363622961166) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1812111373) (lf 131948912148485) (lf 1812111373) (lf 1812111373)) (node (lf 14161584323) (lf 963865983540887598) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 9298167932724164952142) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 114359276273686) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3408231) (lf 7305766438277950718008) (lf 1204359)) (node (lf 11879653541) (lf 95668115505198) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784527) (lf 9298167918430513791028) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 1022418280415428628) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476787339) (lf 131951999623280) (lf 1044953867785846872) (lf 11476787339)) (node (lf 3959840787) (lf 1117018062517633124) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 136354475212896) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 101164465455116) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980840614172431630340) (lf 12483338298) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855787295844221098) (lf 123151745450028) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701903) (lf 1117005965339246668) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195139) (lf 7231862348601457147924) (lf 3195139) (lf 3195139))) (node (node (lf 12819095707) (lf 123154228576340) (lf 12819095707) (lf 12819095707)) (node (lf 56630687948871) (lf 1144009971320127534) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 1080981565829988436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227961) (lf 108861986488346) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1220741) (lf 3506545) (lf 8560172059089269456956) (lf 1220741)) (node (lf 33538124898341) (lf 13825720398) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 12482871354) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 1022420481317765168) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81605370723237347941498886) (lf 8926167084) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568025198314593337380) (lf 1080959575597105196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 139654889193596) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 107761535320076) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 15301910628) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107381) (lf 1135033558256893996) (lf 12685107381) (lf 12685107381)) (node (lf 123709823844560) (lf 1026943867054456908) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260687) (lf 7305766418486741418004) (lf 3260687) (lf 3260687))) (node (node (lf 2886000675) (lf 1035945568885194757) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 12080283700) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063144) (lf 1135033558256894036) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211591) (lf 7231979450987862016036) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598021) (lf 3219847) (lf 882809986878046270) (lf 598021)) (node (lf 34637770711055) (lf 1144016570537721914) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353681) (lf 15435874380) (lf 132506252353681) (lf 132506252353681)) (node (lf 958547) (lf 14496325720) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 95666437783598) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 622636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 9371873833230728282170) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521802424) (lf 84671925010446) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563877013) (lf 1008908580172857402) (lf 14563877013) (lf 14563877013)) (node (lf 140200551768223) (lf 113261375242286) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108474179749) (lf 1135043453861691468) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490077) (lf 7010456384819777716246) (lf 3490077) (lf 3490077))) (node (node (lf 125906229469349) (lf 1080990363332509798) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399365) (lf 9371783757939645825076) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 9372026971011221946454) (lf 1941731) (lf 1941731)) (node (lf 3244369) (lf 96768163708966) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 7674728336952530599984) (lf 155659)) (node (lf 3825541159) (lf 113260301500460) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 1116991671688134708) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 9298240003512342544486) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646761) (lf 98966650789940) (lf 114362497499206) (lf 1646761)) (node (lf 11216124826914795094032) (lf 131951999451220) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133264076821) (lf 16912449620) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389599349) (lf 6493947545257412608012) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 1026919680013271092) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 5637767212) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 9150611983537613340730) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 108861181181966) (lf 2089087) (lf 2089087))) (node (node (lf 6241345549) (lf 139646903238732) (lf 6241345549) (lf 6241345549)) (node (lf 1613893) (lf 1135002771931103278) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 9371972923417646891086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178801) (lf 127553416003606) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3342697) (lf 107764488110136) (lf 1335435)) (node (lf 15637815465) (lf 1135002774213197870) (lf 15637815465) (lf 15637815465)) (node (lf 100949364581849158054887438) (lf 9150611980239078457396) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114734831) (lf 9932922900) (lf 17114734831) (lf 17114734831))) (node (node (lf 7453250302387237781643) (lf 95666571690028) (lf 127558113624156) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 1144040759793533030) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 131956697071716) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 8117414146134136815628) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 13825515598) (lf 98966046916740) (lf 98966046916740)) (node (lf 855786745484361882) (lf 138546787287084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 123151745450060) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 6936768486617095995412) (lf 3514795) (lf 3514795))) (node (node (lf 87421577519247) (lf 125351037140999) (lf 87421577519247) (lf 87421577519247)) (node (lf 118210990497987) (lf 9298122879135705120814) (lf 118210990497987) (lf 118210990497987)) (node (lf 136905372803303) (lf 1026943867054456916) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 10335535130) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3424627) (lf 108864268189756) (lf 188423)) (node (lf 33538393350157) (lf 15302115428) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192781) (lf 123157785346106) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 1022424880169648188) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 113811198713999) (lf 126450682658821) (lf 113811198713999) (lf 113811198713999)) (node (lf 103916265447603) (lf 12080021548) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332287348761) (lf 1008908577555447866) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466164312) (lf 936825694615896076) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677910037) (lf 16644087928) (lf 1677910037) (lf 1677910037)) (node (lf 138551150198964) (lf 1135043453861691436) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 1135030259721961548) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 104463537258516) (lf 3277077) (lf 3277077))) (node (node (lf 11476983971) (lf 1035951066443415557) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 126455917625396) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052578913616040) (lf 1144046255204073556) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375437) (lf 855774095462613028) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598057) (lf 3441021) (lf 114361960628286) (lf 598057)) (node (lf 97318524477583) (lf 126454441230412) (lf 97318524477583) (lf 97318524477583)) (node (lf 1080987069898670224) (lf 17046683724) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974899) (lf 15235514460) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 1080959577006932014) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 15033172012) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454570696) (lf 1080966172667183162) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1024123) (lf 6936723447322287325198) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 1080966174076698682) (lf 1269787) (lf 1269787)) (node (lf 12819308721) (lf 125356003328046) (lf 12819308721) (lf 12819308721)) (node (lf 8707908163813707907236) (lf 1008919572671791182) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227941) (lf 7305658333195195957270) (lf 3227941) (lf 3227941))) (node (node (lf 1026919682161262724) (lf 1144040757645852677) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638077641) (lf 1026919677798481972) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 8486529217773582450784) (lf 1958091) (lf 1958091)) (node (lf 3424597) (lf 7231979452087373643814) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 118759067680816) (lf 548883)) (node (lf 7046766629) (lf 126454441230380) (lf 7046766629) (lf 7046766629)) (node (lf 100344827885064449117683724) (lf 8486466143189543338036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 9372081023002843512934) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 102265185673274) (lf 13288325190) (lf 2885787659)) (node (lf 16174686383) (lf 1008923974879150166) (lf 16174686383) (lf 16174686383)) (node (lf 102762089264516544363790356) (lf 126458199326806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566565) (lf 7010501415318493364236) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 1080962875541815348) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 131948912148524) (lf 34638576115739) (lf 34638576115739)) (node (lf 68725718556749) (lf 9298276008120105762874) (lf 68725718556749) (lf 68725718556749)) (node (lf 14093884496544365527102) (lf 9530228750) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6241624085) (lf 1026933971449659397) (lf 6241624085) (lf 6241624085)) (node (lf 97926681079912863791333380) (lf 9298086850338686091310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 9150666037728258162766) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309873) (lf 7010591495007622332442) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3506539) (lf 120958627840056) (lf 1597603)) (node (lf 3959791659) (lf 98966650322996) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300559) (lf 9298194940028278063156) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 124804636852246) (lf 16040911055) (lf 16040911055))) (node (node (lf 5167751181) (lf 1089580) (lf 5167751181) (lf 5167751181)) (node (lf 31339638579237) (lf 1135043456143425656) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 131956831289446) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 7305766414088694906892) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777027746147745798) (lf 1106004) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570860085) (lf 1117010363385823276) (lf 68723570860085) (lf 68723570860085)) (node (lf 12986944728738600517712) (lf 136347495596108) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260681) (lf 7231952420594004721684) (lf 3260681) (lf 3260681))) (node (node (lf 1302673) (lf 131950321729620) (lf 1302673) (lf 1302673)) (node (lf 118211393151171) (lf 8855473078959908634670) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803301) (lf 1135030259721961556) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522875) (lf 6789194542823244169252) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1237127) (lf 3252619) (lf 8560262131081817030716) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 16912728188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553310987325458780586000) (lf 136351925076026) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587536) (lf 15235268670) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6420178585566483398790) (lf 138546786959365) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447573) (lf 98961684070444) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865689) (lf 1135009369000869946) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775456441) (lf 9396011020) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5972893717) (lf 16912539772) (lf 5972893717) (lf 5972893717)) (node (lf 12819325103) (lf 6862999539014284247086) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 1117018059967332428) (lf 1876069) (lf 1876069)) (node (lf 3227927) (lf 107762072190996) (lf 3227927) (lf 3227927))) (node (node (lf 29140078338083) (lf 1080989263820882020) (lf 29140078338083) (lf 29140078338083)) (node (lf 7047028805) (lf 139650057355316) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 9298167937122211463254) (lf 892971) (lf 892971)) (node (lf 3490125) (lf 114360215797796) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253511) (lf 3359103) (lf 12751454270) (lf 1253511)) (node (lf 105015105904783) (lf 139648580960332) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839167571) (lf 125358150811726) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 6493893502061884063756) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 12080021509) (lf 1187981) (lf 1187981)) (node (lf 1405154423310975000) (lf 16912449580) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9150593986187843141784) (lf 8265105217603160948794) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14020088513050675347548) (lf 7674638246268285353998) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 102815008776339) (lf 1144016568860000314) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548473) (lf 139649654702126) (lf 1548473) (lf 1548473)) (node (lf 57731273252903) (lf 1144027563506171982) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 7305757412386998288406) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 1144046255673950320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996995) (lf 1144013269854945332) (lf 5167996995) (lf 5167996995)) (node (lf 1663147) (lf 8855473106447699329120) (lf 1663147) (lf 1663147)) (node (lf 3359063) (lf 120957419880486) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 7010609525898806263864) (lf 1204357)) (node (lf 11342766245) (lf 810743601041932334) (lf 11342766245) (lf 11342766245)) (node (lf 1695823) (lf 9371909858729212428340) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 9396051980) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403029131) (lf 117658348478550) (lf 120960238452816) (lf 10403029131)) (node (lf 1466419) (lf 1144031963700510806) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 139652339056726) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 6936768482219049484300) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 1135006071070359604) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 113255335444524) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980386013) (lf 963883575726948428) (lf 16980386013) (lf 16980386013)) (node (lf 17114775742) (lf 8559982885914686996500) (lf 17114775742) (lf 17114775742))) (node (node (lf 10478164998019837231116) (lf 117653516222469) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1026930679425286276) (lf 1026916379263664174) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 9372062995410194464846) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473717) (lf 8117423161029972967450) (lf 3473717) (lf 3473717)))) (node (node (node (lf 172037) (lf 3408241) (lf 855787289602146364) (lf 172037)) (node (lf 12550791339) (lf 1135006072748081204) (lf 12550791339) (lf 12550791339)) (node (lf 8781587041621250719886) (lf 9372026952319524274228) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040714415) (lf 1022418281489170468) (lf 16040714415) (lf 16040714415))) (node (node (lf 9664831620) (lf 5100634117) (lf 9664831620) (lf 9664831620)) (node (lf 33538930286629) (lf 927837185984806956) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270019068054) (lf 138554572243056) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712130791) (lf 104463000387596) (lf 16712130791) (lf 16712130791))) (node (node (lf 118208171548823) (lf 15033475168) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074925) (lf 1135030259721961516) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 1080981565829988428) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244301) (lf 7969840197942238478356) (lf 3244301) (lf 3244301))) (node (node (lf 123155906756752) (lf 136347495596039) (lf 123155906756752) (lf 123155906756752)) (node (lf 7896134315035445444742) (lf 9372026949020989390894) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899561) (lf 1117018059967332436) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227973) (lf 7010591500505180471332) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598023) (lf 3449251) (lf 12617236540) (lf 598023)) (node (lf 26941189349391) (lf 102265185271866) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178595529) (lf 688204) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367650955440) (lf 15235334214) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7600842271574514024582) (lf 810743599364210734) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702591025301) (lf 1116991671687872556) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048137830297584074776) (lf 8412643141396086767674) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641107641) (lf 81373390077966) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416393367) (lf 102263507484730) (lf 12416393367) (lf 12416393367)) (node (lf 17114325167) (lf 8855247898978539700270) (lf 17114325167) (lf 17114325167)) (node (lf 107598382910851810972958756) (lf 1135033558256894028) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162395) (lf 8560280123490093989908) (lf 3162395) (lf 3162395))) (node (node (lf 88255274378863047984037892) (lf 1144039658134208517) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 8264979113515059462196) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 8855473100950141190230) (lf 811083) (lf 811083)) (node (lf 3440975) (lf 127554355527716) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253509) (lf 3473791) (lf 8560226106682844512324) (lf 1253509)) (node (lf 8781442908838841073806) (lf 1026933975342153806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 138552290541646) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 6493920523659648335884) (lf 2023651) (lf 2023651))) (node (node (lf 1712273) (lf 98961147199493) (lf 1712273) (lf 1712273)) (node (lf 12416622761) (lf 102260219002924) (lf 12416622761) (lf 12416622761)) (node (lf 14765670602) (lf 9371909862027747311674) (lf 14765670602) (lf 14765670602)) (node (lf 114852565098911132447113276) (lf 8560117990604973473806) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550660251) (lf 9060384844) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 8412553062806469427246) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 9298122896727891165262) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326247) (lf 7231979443291280621590) (lf 3326247) (lf 3326247))) (node (node (lf 783718705347707014) (lf 1144050653854679160) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 8855364995867386429492) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 9372081019704308629600) (lf 8389533805) (lf 8389533805)) (node (lf 3227993) (lf 7674674293757002055728) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155655) (lf 3277151) (lf 7231979457584931782704) (lf 155655)) (node (lf 1384489) (lf 1294380) (lf 1384489) (lf 1384489)) (node (lf 51132458688525) (lf 1026919677798547508) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693613) (lf 9298276031209849946212) (lf 7315693613) (lf 7315693613))) (node (node (lf 1646737) (lf 136348368306183) (lf 13154107460) (lf 1646737)) (node (lf 62125695688749) (lf 123155906297940) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369429) (lf 15435874388) (lf 48933972369429) (lf 48933972369429)) (node (lf 1728691) (lf 8559955859918876213260) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1008905281503756340) (lf 1812127763) (lf 1812127763)) (node (lf 16711622825) (lf 1135009369000722476) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 9371954898024021098554) (lf 1810525) (lf 1810525)) (node (lf 139104597278908) (lf 8560145012202737745934) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 4093861909) (lf 136347495530501) (lf 4093861909) (lf 4093861909)) (node (lf 13624729795) (lf 1026916379263598638) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 9371954909019137376334) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506477) (lf 118757322850326) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335431) (lf 3424615) (lf 7674701319752812838968) (lf 1335431)) (node (lf 12416524453) (lf 963865988372807726) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534087) (lf 9371954894725486215220) (lf 52232104534087) (lf 52232104534087)) (node (lf 8523735087) (lf 1022420479438716948) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624270987) (lf 136350046027781) (lf 14496284760) (lf 13624270987)) (node (lf 12550840499) (lf 1135032461027147876) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 138553498501216) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 7010609501709550452748) (lf 16980549861) (lf 16980549861))) (node (node (lf 810731505810817156) (lf 12483354682) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855787295844221082) (lf 126450682986540) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418639) (lf 1135020364117164108) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293443) (lf 8117306064141126238228) (lf 3293443) (lf 3293443))) (node (node (lf 10671546511) (lf 123151745449991) (lf 10671546511) (lf 10671546511)) (node (lf 98530627489893313900199942) (lf 8486466139891008454702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487591464) (lf 1117010363385823316) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277113) (lf 114359544709146) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1351813) (lf 3539313) (lf 107764756545596) (lf 1351813)) (node (lf 24741897609229) (lf 1294420) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 113262180548666) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 15235153968) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961593105863934074886) (lf 123151745122309) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 93091568025198314593337364) (lf 1116988373152940076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 927843783054819386) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050661371723990) (lf 108861046964236) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 963857191877664902) (lf 15301927012) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16980091067) (lf 1144040757645852716) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 1035951066443415628) (lf 827491) (lf 827491)) (node (lf 3293455) (lf 7674701299961603538964) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 1035945571099918422) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 117659824472116) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 1144040757645852756) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227975) (lf 7305766427282834440228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 204817) (lf 3375485) (lf 107764890763326) (lf 204817)) (node (lf 91277957943850287122169894) (lf 113260301500492) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069898670280) (lf 16107044940) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 958515) (lf 15235481688) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 963865986829303854) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 13825065004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043033) (lf 963872580610719802) (lf 136903762043033) (lf 136903762043033)) (node (lf 9187586568371679461560) (lf 7010501416418004992014) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1515673) (lf 1026922976333217797) (lf 1515673) (lf 1515673)) (node (lf 12819341497) (lf 11677630510) (lf 12819341497) (lf 12819341497)) (node (lf 134705543946405) (lf 1144050653250650188) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522845) (lf 84672461881366) (lf 3522845) (lf 3522845))) (node (node (lf 810740302977712260) (lf 1117019159478976517) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14564270277) (lf 927840484519936052) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 9298276023513268551766) (lf 1941707) (lf 1941707)) (node (lf 3260753) (lf 8560118003799113007142) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 107763951239216) (lf 286731)) (node (lf 7046766631) (lf 10603888684) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 1135006070466052148) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177957) (lf 9372026979807314968678) (lf 16175177957) (lf 16175177957))) (node (node (lf 7379454317793767374980) (lf 1294341) (lf 972886377472131142) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 136350046027860) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972254741) (lf 17046683732) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131109) (lf 8559982881516640485388) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161191059) (lf 1026919677798285319) (lf 14161191059) (lf 14161191059)) (node (lf 34638710399027) (lf 117653516156972) (lf 34638710399027) (lf 34638710399027)) (node (lf 68725987057741) (lf 9371972912422530613306) (lf 68725987057741) (lf 68725987057741)) (node (lf 69826438225983) (lf 114358739402766) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6241624091) (lf 139647037456460) (lf 6241624091) (lf 6241624091)) (node (lf 55531042054213) (lf 1144009971320061998) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 9150621001731984375886) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 6936714446720102334490) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3359083) (lf 8117504242315940200504) (lf 1597579)) (node (lf 15637881001) (lf 1144009973467955246) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465358) (lf 9371972909123995729972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 15234924564) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 98959536521221) (lf 15570108510) (lf 1155085)) (node (lf 12550824083) (lf 1117024659587399792) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 136354743648356) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523817079) (lf 846753702068322316) (lf 8523817079) (lf 8523817079))) (node (node (lf 98966248267908) (lf 13825531982) (lf 98966248267908) (lf 98966248267908)) (node (lf 1548349) (lf 139646433132588) (lf 1548349) (lf 1548349)) (node (lf 53332690051153) (lf 125351037141068) (lf 53332690051153) (lf 53332690051153)) (node (lf 3383707) (lf 7010555462912068419604) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031887) (lf 126450682986501) (lf 105014032031887) (lf 105014032031887)) (node (lf 118211393167559) (lf 8412724199592309817390) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 1035951066443415636) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 127553684439066) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3473779) (lf 936852082894962748) (lf 319495)) (node (lf 33538124849165) (lf 15436333158) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418129) (lf 125356808634426) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856689) (lf 1022431477239513148) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 96217938911371) (lf 131948911886341) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 837768490630152236) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769429) (lf 1026922976333365306) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164280) (lf 114358605185036) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825410071) (lf 16643981319) (lf 3825410071) (lf 3825410071)) (node (lf 1564735) (lf 1144050653250650156) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1144037459110920268) (lf 1892579) (lf 1892579)) (node (lf 3326229) (lf 7674728321559367811092) (lf 3326229) (lf 3326229))) (node (node (lf 12013854883) (lf 1135030259721961477) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 131953475846196) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 1135043453861691476) (lf 909421) (lf 909421)) (node (lf 3391821) (lf 104464611000356) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 8560262132181328658494) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 131951999451212) (lf 105015240155279) (lf 105015240155279)) (node (lf 8855446076609906933904) (lf 13825114190) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811059) (lf 1859678) (lf 811059) (lf 811059))) (node (node (lf 1187983) (lf 1116988374025961518) (lf 1187983) (lf 1187983)) (node (lf 1515577) (lf 15301640236) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 1116994970223018042) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 8560036925811680657422) (lf 1040507) (lf 1040507))) (node (node (lf 3959644179) (lf 1116994971095728186) (lf 3959644179) (lf 3959644179)) (node (lf 1564857) (lf 131953073193006) (lf 1564857) (lf 1564857)) (node (lf 9003056068993060733092) (lf 1080977167783460942) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260709) (lf 96767089967126) (lf 3260709) (lf 3260709))) (node (node (lf 1026919682362613892) (lf 1144040758250029158) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638143177) (lf 1080962874132234292) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 8855464099248444571744) (lf 1958059) (lf 1958059)) (node (lf 3473749) (lf 7674701309857208188966) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 120958090969136) (lf 548899)) (node (lf 3825606697) (lf 136350046027820) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114947084) (lf 8855401024664405458996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 9372081028500401651824) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033271307) (lf 10603823109) (lf 972891875030270032) (lf 5033271307)) (node (lf 16174686377) (lf 1026938373388664918) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632852) (lf 131955757547606) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 7231862344203410636812) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 1116991671687872517) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 136347495530540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 9372062984415078187066) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 127552879132686) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6241624077) (lf 1035941170838618117) (lf 6241624077) (lf 6241624077)) (node (lf 97926681115941660810297348) (lf 9371873826633658515502) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500754985) (lf 9298239990318203011150) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375413) (lf 101165404979226) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 12348801080) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 98966650388532) (lf 3959808043) (lf 3959808043)) (node (lf 114912858267791) (lf 9371981916323250487348) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911023) (lf 15234940950) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 102258474057733) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 810743593928343596) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 136354877866086) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 7969849200743446724620) (lf 8523800663) (lf 8523800663))) (node (node (lf 1252047977019793414) (lf 14362001413) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 4094124077) (lf 1135024762163740716) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401457348696) (lf 139646433132620) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293449) (lf 101165002326036) (lf 3293449) (lf 3293449))) (node (node (lf 1843359) (lf 131950455947348) (lf 1843359) (lf 1843359)) (node (lf 127007486173379) (lf 9298194936729743179822) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789388489) (lf 1144037459110920276) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309887) (lf 7674638258362913259556) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3375481) (lf 118759872987196) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 17046945918) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901283135817486237712) (lf 138550948364346) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919587504) (lf 15235317828) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7600770206283894702214) (lf 138547391594540) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702859493557) (lf 963869282075574316) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526963769417) (lf 1144016568389828666) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 127552744914956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5973155865) (lf 17046741118) (lf 5973155865) (lf 5973155865)) (node (lf 12819325087) (lf 810743595539005486) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 1135032458745249868) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 7969930269934786052116) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 1117018059967332357) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973352521) (lf 837768491838160948) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 8486529212276024311894) (lf 909411) (lf 909411)) (node (lf 3539277) (lf 118758262374436) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1384583) (lf 3383707) (lf 127556100358206) (lf 1384583)) (node (lf 131403384938639) (lf 113260301549646) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933443) (lf 126457662455886) (lf 5704933443) (lf 5704933443)) (node (lf 2007267) (lf 7010402336126691033100) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 12080685108) (lf 11879456909) (lf 11879456909)) (node (lf 11511308765289616048152) (lf 17046683692) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454455960) (lf 8412679170193105797178) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 14020088513050675347516) (lf 8560081961807954444302) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10671579283) (lf 1144016568994218042) (lf 10671579283) (lf 10671579283)) (node (lf 1548465) (lf 7600896323561772761134) (lf 1548465) (lf 1548465)) (node (lf 108203214782563847118798918) (lf 8486466157483194499150) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 7969840199041750106134) (lf 3227943) (lf 3227943))) (node (node (lf 10847144904496058220550) (lf 1135043453861691397) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167996939) (lf 927840484922605620) (lf 5167996939) (lf 5167996939)) (node (lf 1071986468854513834) (lf 9150621011627589025888) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3408215) (lf 11140841510) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 846777891324133432) (lf 1335429)) (node (lf 11879653543) (lf 11678236718) (lf 11879653543) (lf 11879653543)) (node (lf 52232238784583) (lf 8412724202890844700724) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 15234859020) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 125354929856612) (lf 13959413840) (lf 11476770955)) (node (lf 3959857203) (lf 1135030262003892320) (lf 3959857203) (lf 3959857203)) (node (lf 48934106587207) (lf 125359358771296) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852433461) (lf 7231916387398939181068) (lf 7852433461) (lf 7852433461))) (node (node (lf 3556941843) (lf 1144013269854748677) (lf 3556941843) (lf 3556941843)) (node (lf 94905178124557991190806554) (lf 1008919572671741996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913268957) (lf 1008919572671742028) (lf 16913268957) (lf 16913268957)) (node (lf 17114710206) (lf 84672327663636) (lf 17114710206) (lf 17114710206))) (node (node (lf 1279072875734794252) (lf 117656670355540) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 125357547602052) (lf 1080959575597416494) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500738601) (lf 9372081009808703979598) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506485) (lf 104463939911706) (lf 3506485) (lf 3506485)))) (node (node (node (lf 303109) (lf 3441009) (lf 8560145037491505184828) (lf 303109)) (node (lf 11745452171) (lf 1144013272002838580) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416656526) (lf 9298276004821570879540) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1974385) (lf 1022420480512458788) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 9060319276) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 95663149137964) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 139654083887216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130775) (lf 7674728317161321299980) (lf 16712130775) (lf 16712130775))) (node (node (lf 118208171532435) (lf 15033171975) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570810925) (lf 1144037459110920236) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305049) (lf 1117010363385823308) (lf 15101305049) (lf 15101305049)) (node (lf 3162383) (lf 846758100114833428) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 138546787287045) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 102266661453876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 1135032458745249876) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260741) (lf 8560118002699601379364) (lf 3260741) (lf 3260741)))) (node (node (node (lf 139269) (lf 3473785) (lf 127555966140476) (lf 139269)) (node (lf 34637904994343) (lf 963872585442574394) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353743) (lf 14362001484) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085497268139327664) (lf 13959454800) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1187857) (lf 11678031918) (lf 1187857) (lf 1187857)) (node (lf 103915996881045) (lf 1135006070465789996) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 8855364999165921312826) (lf 123709622509769) (lf 123709622509769)) (node (lf 136904835801273) (lf 7305586271203111387150) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563877015) (lf 102260219002885) (lf 14563877015) (lf 14563877015)) (node (lf 17114325151) (lf 9297969756748374245422) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076771388835266596) (lf 1144040757645852748) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195163) (lf 120956211920916) (lf 3195163) (lf 3195163))) (node (node (lf 88255274414891845003001860) (lf 1144039658604183652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 8412553066105004310580) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 9371981935014948159574) (lf 614443) (lf 614443)) (node (lf 3457359) (lf 6789194543922755797030) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384581) (lf 3506559) (lf 114362363281476) (lf 1384581)) (node (lf 8781505959783715651726) (lf 1117005967889727566) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 139651802185806) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 6936642381429482881036) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 98964972601396) (lf 14027202705) (lf 14027202705)) (node (lf 12416622745) (lf 963872580610506796) (lf 12416622745) (lf 12416622745)) (node (lf 14765670554) (lf 8412724206189379584058) (lf 14765670554) (lf 14765670554)) (node (lf 139104664395965) (lf 101164599672846) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627475) (lf 123154362794060) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 8855274920576303972398) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 9371909873022863589454) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375405) (lf 7674701301061115166742) (lf 3375405) (lf 3375405))) (node (node (lf 8486285992611741450374) (lf 1144052852743716988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 9150512901047276126260) (lf 1663171) (lf 1663171)) (node (lf 7584194637) (lf 9298194966416557129828) (lf 7584194637) (lf 7584194637)) (node (lf 3277145) (lf 8560118009296671146032) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p31773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209c45588b9119643043019178a43b23dc1a786ed0092209c34c8925128a237c86086030f5621dc433921b8dfa485628d892a80e301c435282a723d101c60248827242a251447b88df116a180c0ec8233067e487412888df00e201fc00f81fd008e486c12f8fb2a43b1bb43c487bb10e6431a90dc0471f9d48662a388170f2e156c162858f05de1b8a90bc6950c061bde37686f6a42b0d5c448520b8a9e482a8fac6bb23e9484e2a388170efe156c128858f050a195a908c79d0f0b210c3c2520f9f863d041609020a41b18bc22f84408df31bb437c50c1846e4302905c5ad0d7a47ba904c1d91f85481e317845f0cb548162d692038c56195a900c1d91f7544c637b8875a26221d23efc8430fbd45e68bc87aaa3d3011402391e8a3ff22048b5481d903a210c3ce51fd903621743c151fb8bde196a7a1cf430582408a8fcc1d91c7d47de317845f0ca947d6316871aa3e721dc3d58316a3e318b41af871aa3df18ac2c451ed8a3e43328f5c631052a195a413c54d23d51f76413885d0fb947ae35185b50ad147a618082e8a3cf210c40e40c38096030a8f2c61f0aed1cce42a873300dd470e22c91c300dd478e40d885d10d947868e891cf0dc9477e3fd875190c61d42275c4eb011d473e0b391ce909721ac42586728e9721943a551dd866a2c028edcae1066a2c228ecc1030269475e0af814088cb119404751d598ae47368e68cc4a3a71a74426c85d109a19ca3ccc86b0f311ff642a87fc8e7f218c39f47e38fc61cee432873aa3a305a48e7c0fb011d47361a88b72a3970ce419a88b0a39303f404751c78fd2125a39ac06f0e6a1ffa8e1d1c30e6547163fe91c390aa1f928e0c3730cad1db642a876c93c3277c4f0808ea37f03cc04751bd85320a5c04751bb8c6209fa8dcc47b07120ef28dbc63907f61c848dac67f09f9468e28084ff0bda468a8d9c6c10c661c6a8d8c2350472076a8c5d18b0e351fe642e87f8a35f155c7ea51ad82d608ac07f808ea3571eec3da4829908620a28d4c50709f921d643a87ab0e271bbc389866d062d469e8788866a34b14148d1c67f0e4146868ad85f6a33f1f3c8cec86b101d1f6643b87d88bab15242ea519b8d6a187c388519981e2035a8cbc3a50aed46563088704a1df144430680b521dd464e05a8391083146461f4808ea1bf1c1c384867b21bd1d76431875ca31f1cd403747a590aa1e92418c83110d61f6a3d4c8090f5146362c085c88e5f1cbc3bf518b8d020c928c4c6190e21461e318865a906720cc2f051858c5a1c628c0c51d2302179c3845183816a3b528c0c51d0e0e45fe33c84fca2fb1b0c38c515d8d0e0ab4157915d0a091ca63948868a2f7112432351798e5e219c37b5177847a0d54194517581a610fa874c181080243a48ba47158dde1c528bac24303020caa8b9c087011606f28b3c62f0ca9204e316871e8e5b1cb4409414982220522278c60b22ce1c42276c4ed011613c28b8c3590e3913060be90b88977130433f84baa2df0ff41fc8036a2db1bbc37a913f22d71bbc35a861f0e2515ee2a4857aa2d3153c31a83bb0d8a16328b3d13f0df54596111821d0ad520be397882f0bc1458e3ea88150f0d4586200915ca2bf02ac0bf915d87fe00da8adc5510aa600da8acc3570659455e35b85270e21455643787d390861f4a8a9c17d06514546300844907e602d420b514f8c8a4536434886b1079452e859883aa29318648a3c6ef0e2545162a686a70c2615aa8a1c0d3047a0d8413f5141850e191a89fd13110e944f642e8826a27708cc1438266a27317bc1a383248bab0e942bd425d8baa177c323825d085d44de23a84a8a26b11ec27e47118dde1c42899c87510ee1f32898c87710cd1e2e421878aa25f07f431b8200a25b0be403787a70e6b20e439a512b87020efa176c047043a071c0f542e385c619ec176512988f613fa086c10f021a1a22893c2a70649449634086870971446e2c083e32235448e0e381e8873715342a8839aa237015c88d512180ae088404741278216049a88fc21705e91dae108800f000209240ed876b05154476043808500e6446e100803507811e3e02c83e3011d02e602180b88ed71e3c432876aa22f015c88b5119843a015c0e38200a22f080400f808ea22b015c10f82028f87218c3e151138d76444631d835d0e35443e0ec833d0e55443630986a70e09442e1838309011d44261f6808ea20f0424096472b8a2e0e4434d80b50a8e157c40d872b220b1e0c3e89103a18644062ef8418a1ff020c27750fd8faa17843968834a1f711d426384a8a1f318f422150f782ee05ec01b50f588f642ec28290f387fe0efa878c8770f5511b6867853288cf119c043846ca1df111c1f98416a1db0ca419390eb8bd219ec38250e98d0e1412873c32d21cb17d41208243216342c428250e3888e14e2861c60d218542fe2a3869d0c0e42fa870c34706ae1c1486fc5e90649437615382eaa1b7131c29950d98a9a15a286bc5e90e1543563aa88550e85434e18082e6a1a30f9c37050cfa1662032866c47b21970fec27e50c987f61412863c6990c160cfc37b50c590f21eb643587aca18702d412b50c1853e0c5a85fc1d90abd42f62238532a1770fec85cc47b0a0942de1af871ea16b0e041ee86a3073942ce43b8874a163120424180368b8b14841f983a50855170e2e1808d0b89) (ReplayFast.packedGroup 6 0x133c366447f897612e423f8140a39f163c2ac51b18d46171a8cbc3910ab144ee30186fca1eb132c366431f846e0c7a879c22503cd430611685ca90ef1aec42e486b81e2036a432c233106510ee2f6843a90c740dc36590a690bb18e438c485b89921b3242ac69d2431214e02890f284bb18a412e44f18dda13c2052c053014915a62a6856890a31ae48cb484f80b243d2395c60d0e55171631085c490931bc48604843809a4762420c54923c920e611591ce904700fc8d848198c3a44ea18dc6f1063515662a385588aef15242bb41dd807e07720efc03f03bd076e01f81da872b01041ca439380820e4a1cbc041072d02de01d80b6826b013409a4139809a04e209bc04d026d04ce0268132824b00f409240c180960302062c04b0189031e02580c683eb013c0fa41f7809e07da0f9c04f03e507e602781f8875301441d443a780a20e9a1d5c051075515e62a485788f0321ac3c047cf90d61f3a3f5c86b0fd5205643588188e7321dc39c47f590ee208a3f3c8770fe91efe41c87be8ef320e43bc476f90721dba3c9c8390f251d1641c87448f9320e43f347c790721f223dec8550f791dde42a87768eab21543aa47bb90aa1f1a3d0c7bb0f411e263dd87888ecf1eec3b347f1902a1fc23eac8150fa91d9640a87649067210c419482d9086210240dc85d10b51e6e42e879a8fdb21743f6480b90ba206a3dcc7b910151f063dc87c090131ee441648018f7220023e5c7b90f951ede40487b68f2b20243ca477b90121dea3b8c8090ee11c9643287248ebf21943af472390c61c8a401c86310051dd643187748ce7214c339483790a219ca41ac84f0ce51ce642486728bc320dc2f04737906a1782037c73900dd1cc639b806e8e4f1cc403740198e4e0062392c72500310c5e3788316863f1bc418f43198de20c6218ec6f106391bd637686f48dfb1bb437e46fb8dda1bea38bc6ef0e2d156e2a3855a8abb151c2ae455f8a8e157a887c60d221d10ce02c8432a443014c91051ff8aa247fa8ebc05523ad47a635291e8a333014c8cc51ef8a9e47ba8dcc059237144be02b912ea2cb15348b2512b80b244aa8a1c63d2285052602a8148a2af18948ab5123843a448a88dc2232235049e0228126a457027405c41fd80ae07f20ffc05703fd080602b8200840b015c10243c180b20f021e2c05907890efe02c83be877b01641de43c380b20f0a101c057040507a602381e88177010c05d41d18aa607421c5c551071504b6022812c8253011409440d980a6036206ec05301b916362a7858ca20f0114883414380aa050a0a2c0550289051e02a814681b7014c06d40d580a6035206bc05301ad02f602180bc82570114095414180aa0502097c045025d15ae2a6856a8adf15342b7458b8a9e162a2c4c54f0b11161e2a7858683cf011c0f341ef808e07ba0f5c04703d507b602381ec873301241cc439f80920e7a1cec04907390e8602483a0a18f1bb4863456d8a9a15b22b8c54d0ae110d602984349f43011c7d048278c1e209a1cdc049073542d602490b4906320c42f05229849a092474c51c387f617da391c723003143ce07583cb2385029606a80a5014f029c2fb4389878215441c4868882371a2408d90f2a44f17cc12182410d12488e23e847f006d43ce2f985f1015a456a21ac0f3086a4882219c43321e5488605380d69537014c02b827c95032a042938a9aa43f1a8c2da86e0a43b181c0ec8250a437016425d442f87e6111c2174dd59e1209847f84d859b0a14942918d7c9b0b36142938dd48ad31a8c8688568a4271afc25e86790dc91bae313861f176d1ba637486750dd547fe1f083e7071513ae27484ea9f4301dc01381ea9e8b3b647a384231e8923a628b83911ea23e840c28ec088e718bc2df845d0ca901c6040807f008e011403d807d12a601c48f585ad11d211cc19792230f570c04171447380e20a54318865b23d616b44a98049104e11cc352830123d20a7434086870dca22d43d589448f6b1ed43dd91fe8f57182c03d807f00fa020488b82950c621bb43d5823524261a548bcc6ed22f1484e18b831d069e05b413d85f50a09244628c89c28f57020403f807b00fa23a414a86310f560a0413d85f50a8606f40d185048f570d6c44a447380e2254c0248827116a251403d807f00fa47ac2d68081222e0a5431888e90b1e444c488827b046217d4492895711ee1a542a3860b0dda076414f855b2426206c43b894910ba1eac42486b510da0c7433986fd02da11cc8f9c5070a05244634a860b23d616b431891130dda0d3c1ad8895046a47cc49089110c3e44c28f9c23503b20a7c8f9921291d30a54318823d06aa445c13d407192a601244138045008e01c447486a5060247a4171829d065e486c1a791f5124a489446f521b8dda22d43058925046a0c5c3d5887710ce25143768695243523a64a980710092209c911921d23ea23a446e890d11f624843018695046e4882474d21d23ea254c03892230092209c34c921f0c16489c474896913be08cc910c3512441489e4a980712446487490f88df23ea489c02381d91f9d487e90f88dea33b14ec434d19d10d1487e8fa8071243e489e492922586a2255a90ec95300e2488c90e521f80e2487a911d1cb11f60cfc45c52218c4e44c63769130a25b054c896472f8e5e1eaa90ec0712439487e34c86ed0092)) (q (ReplayFast.packedGroup 6 0xd2c38353d78c3217fc2268642a7ab08d418b53d38b1e0a14322514b8c321abc2cc914b228d49ee43e887b23ce206c2ad86cf03a649ea9e8c68105c94f369e685190a362e0a9e7c17f21ba0b940b18128a79b17f437d86f506861a5c55f4815902a20f29b9d37310f54f2e2cc8558a793205442c48478f12211a9e3c51306761bea9e2c5910ab14f0e33f86e6a7831a6419a86f6a77f433c38853bd88f61a228a5d14b0c854eee28586970de94d962e08071011d04ee018802b02764d929dcc10d27554ede0a293b5822a044c34453b3874e1d263e5874881ab060c97280d4a763123c9d7c10302494eb6156824106554eae0b081288efb0574110830a83eb15d40fa83ab0f961df29d4c03b01d21c9a9d3c16701de46429d2c6ab0ae111063e5875a887710ec22053a381fe11c29d0c133002607ca3a0c0990e824db29cfc3e307852cd631d83650e3d2c8e59a84cf09962c8a59acb2b098e2cd29cec4a71f0d4e6e0b484f4a733190485753978222475a9cad35b025213dc352810ca6f317f49bc5393842600fc026814f231d4e4621b80d8a71f0e841cc84ef09e600a42de84eaa71b15941ce4117822e1a229c5c1cb03d54e2610e81fca70f12c40a25385821604a23a0c741016d4e0e3a288068e831cec3a053818d861c6a062c091018928be5148a230a4a28ba076c09b01da035a389d0b321e21c4a9bfc6f126fe20cc3d8887d0e254dfe334866f26fb451c9bdd0c5062d4de68a786f4a68b45bc9a253778d2e142c37c5191809246429bac47b09794dce40d86ce9be337c42638dbca6e3173c8a3536f8da21ce442b536d8132030a9b5c755026507e610581f8a6d3182c34b86f6a6cf4d9c620869f1ba14d9e348869318214d9691184bca52f1a6494b53638d021a1c25e5361903621ea9afc34326bb182c37d535b82ca04ba9acc16909de021c0de5357a27e1bea9aac0b5033d0a8615081d505914d4e157832aa6a3131c091934f88ea125a9a6c0f501794d2e0ad8146a69341041b7902081b703bc06d53478e961d4a9a2c6350bed4d0e2b881d321854d0607680bca67f189c38b533d8d520d241538705267717a41955339888e34f22e2c44721de17143ec87cca66f08548c753358d1a1be2999c34324b71a5c92d53318bde1c6a997c605261136966e48da5099e37826e4c4cb098e3722996c6a10dc11f8e3f180b6a65704440a1532999be111c668532783a60e342b85325816a4c8e091819ca643020c094531f823a0bbc173531d8c6a1b141dd8586a637076434e855aa63319b438b5317866a212298ac6970df14c4e3548704a3170d641a392d323161c12988c6b110994c3e07d81bca61b1aa41a58704a617076416253098722157a983cbef088e2ff2913c2a7244e449a982c3210d114c0e3f58878a5ef138497b51a18e3a1c7c34091a0a6031b1434452bb8c6a4aea97fc6ab21b14a8e35192a2a5db1a6430592ec8fef1fac3fb52fd8d761c7297dc60b0de94be635e92f2a5cb0d5497252f78d7e4bca943c699250d4bd635d92f38d4a0c0437252f182b20502977c2a706554bb619f86fca5d70a9c19348658c522192974c24306514b9e2c78588a5cb08f495a52e386821a6437c52e18ba21bd296fc73910cd4b76046808909ed49063469240a1a71a9486952dba5b630ec1998d12a5b70d0419d8be0a5b31e8433952d78442080a96ac085011206f28c5c5e30bd2462a969c6750cf61c6c8d0c5ef06490c8e0c0817f06464682968c72d10c14b3e15382e6a59b056c0a052cb853e0c72964c63d0bed4b1e23a8492a58b0a9c34452c38d2e131c37c88690a6d0ade3f6881b109a125c15b86d0a583180c34a86f4a57f027c05c52bd82ce023a951c6bd25454aee1dd8438a5731a5c35b84c7256f4aa429b52b5868a449a959c68925630e141cc52af8d8218cc38c526386aa498a956c3010dc54aae3dd87e4a553203c406872921661bd42e78710a54f163c37052a58b1e0e8c2c352a38b564a4e2c3858b0bc618dc8b2929303f94a862c784c50d994a7e89f86f6a53b18dc2c3529b8d421af42d58613221a48b42b5834b060e4a660e581e6a52f048c1a084990dfa4a563f88870a527071c2b5529187020ef2918c50f2482111c918887086331bdc8d38318a51f1814263869b08ea14241c8849308224a363e987ee819308fc064827ea517088c0fe5289891e3d82943c3410df94a161c987c100dd4a0e30986a70e054a061f083e30dc149fe42886cd24fb1fd442b45698b7615a293dc2ef05c9495e3099256a4f3028c06a52778d4248b41f786e4a4eb1ca442c527382ba0502938c033077d49be0dd910aa4db08bc2e3526b8d1e164c367526984fe0a0411d8200a4cf1e54398526582c604aa931c23d064949860ec885481bb028c06e525f8e621e54146525d8b26465e302919690c7218c857525b8c161bf292cc1350ea21c9a92bc6a721b146c635f808909ce1ba48d886e4a4ab1a9c30992538a3a1c0a928c0a301ad493e2f38702a49b1aec38c524b85260a4404752498b1e1314374435d86ba491e31d871ea48b1564921c4930fe2207a920c50f247f182437a523d8d86444291dc4470b8948e61a3910ca46f18e48be52358996429a919c0fd037948c63968532a1b7142c86d522f844a07ba916c6a10dc5486611685c6a3cb04440a051d98d22) (ReplayFast.packedGroup 6 0x38406154758b6a183c32b547387c20ef2a38c4a7074d51be114878ea8db43549b6546b8c721c7aa34c3eb0a8613d2a33c10b287151960868128a8c70f2c20f8454a8c3020c04384f6a8bf0fac07e8468a8bb18d42c4545b813e02842fb538d87d24e32a2cc2650181515e10e9436a8ab108c061545384c203020d7c1af24f11f8e02180f5011d115e1e880e5081602443f18456a8a318e4390544f8d1a1bdaa26c385073d47de30791f684d709ac13885f6a897129409a5449814202e2a23c089011616042e55445841a0bd2398c7310f520bd2a21c089011a0e74019812aa88300d4018839d011604aa99bc03f02a201341ed9336a873059409450ff810e43faa1ac22f044e15aa002c7c7231e00141d3510981fe4422724c3e5073138f604c80c083d71aa435381ea9c4b028c8ad4e239c4638f472482c31c494e1e2ca8db8a55705340818132a50316446ad52678a9a153c71fcc29185a16546154e2782ca13da0acc159021204a261ccc391865388e71f8e27057a388a71fc2bf058238fa922c0f3013602e2011c02300e602e28c6c6770e09452e1f084f6a23b1d5c09a511b8bf6452a78bc4a11ad53c2e0b0812e9dcb36f42c88dc29ccf05442518e63826a477c26c42e189420b8272dc10b025930e62c88c389c6b03848c74df58e7e030253dca7b1bda16646fa4a7b8b2616546f749dba1e21e5a4dece711cce1b2c72549ad8a9e154c10049a78a9a154c11481ea934318141c892449237395c2478e6682c7058c097490f8a9a153c03c80770b8d241607c8470910f499c145488581f211a23dfc67d0cee4a023a7c3e10dc11d362938a7a8e6b05ec0bb915a8e171a742ab82c48db7396c73184a51c6916162a6854f011602242e345678d4e1c2a2b1c6190d5e451a25ac3e3110d001e02680071dc50e5e39a84d885c30f5c298841f074e4aac22a42cf8e621ea488f415d8bc617a413f405d858204ac76e405b82be4e1a005c3e109e5001e16780511e1a05742588f11096a0b8476e80071e1642d41c085830d56158c2b38f16800f0b8476e84b500a23c340ae84b11e223c5424e82cf009e3bc42478885000e241400583970aaa0bb4775855705823c5c77f86db0ef9002e02a85311e1e056c07e808f2242087477f82c11dd5001e247849d0016001c02d805d05661aa409289c10e9a1d3c3df880107261364287852d0a3e3c4a170c4b500a23c340ae84b11e220b3c0278ef1220e0b8416e86a50d563bac77f85831e16161478b8887844646322c2c6cb0aae276a2c1c381073912d60288f0d02ba12c47888f15093a013c778808d07660f8c1ef83dd2232080478b8f0f1e163bac01885310aae0e5c24793ab1db90e5e005805b00ba13641cb82db8f7e1ffa0aec2cf009e3bc40288f0d22363c5c25a8f1102ba022c04683dd028e051478580310212080476e8583091e26f44d084cb036e269a0aec4b51e220144786804f1de2446c78b82db028a05640ae8edd1dfe1ba436589bd091e3c2c1c0839885b70b3c0288f0d006600c408483c11dba160c2b386ab073a3c2c24789bd135a1b2c2ab8eff05b63baa2b3c2cf009e3bc43be8eff0d9626f448d848f05823c2c77585670739160e0288f0d009e3bc42c186750d4a42d435194351e163bac2478557135912d60288f0d009e3bc488d8f17059e057c1f0814509e6042435290b50dba1a8c76e8f0b1dfe0bb477582c10aae243a167c04f1de201447868e21059e057c25883e1028a00cc9da858507810b3e0278ef1059e088411186e91dfe3c4478b86cb129d0b3e71080511e1a013c778815b110e3bfc167814500624ed42c28200859f013c778815b00a23c3471084b7096a4ed40e7814104020684a1c8ee50efa0dd41678f05030e3b72443c15b009e3bc40288f0d1c42221c88e84b7276a06d40a0511d828a44742c293b4a87f0fec21f488782b6013c77880511e1a388444382010062073c25a8144910f3c440278ef100a23c3402a8e210b021614a1c8f17276a1b2c0a288870766023a25ac4b5096e1a22a1ec221040150ee0848159028950e62c085850dc150de0e381e69fc309947f0458b843e08b42c5543583d60bb41148588a8670ab41208324a51716349458586a86315c411490d89f1f3e3c74981851e4150be0c092e8a85b059409353cb8d1e4f2aa15c4cf0d5e4efe9df8536a85303bc93c4a2994461494514542780aa014c0d850e782fa45740be90e6a2bb1a1c8ae542586b2204aa11c65d28430de4374541fa216023c2e086e8a83b1b14913531386924c4aa0dd29f0e21197e8de865d8cbe178c32e48518a922142a0cc6a12329050e0ad8142a82f1bd493a86cca82b1b0c38e5413806207f29fbd3f70c8550461d18445087149fe30d85490b2a49faa07c7f510cd5036437882d0c854576282840122b9502e23d84b8a8130eec36284b8a80f13040be85f5065950162cc86cc813b0274194540382fa0c9a944d0872512429aa00c87b10361b329ffc3fb08714ff69e4855aa7f74f24366527d8d9a49f42bb53f98d9e4fde40d883ea7eb1b142c353f38b5218ac32a53f18c5a45f29f7c6cb09254fb69b09146a7d7156420893e98faa207a868c3a107d243429f3c22903dd4f961f483a0a7c7499437253e18b561b9a9efc3a522ae149c43e87df08554f7617784c50dc94f6e3ea8844a7b3))) (q (q (ReplayFast.packedGroup 6 0x516c05d55c38be21a228b0c2a922c15706a708688ab7f1a5c37684752aed56f627086bf26e956ee0fd93d2872b155c1ca552f8d4654ba9e1c679278556e61ec8732ab6f0e44a6b55b582462482ad9c58f071a4362ad8cb410b222d1aad7c6bd0b0d56b61f98832ab57107c2bb55a98d9a12149e555a780ae01642c655a583e61de43ab55638c2e558a2bcc6170b2a1ac42bc55a38d86502aad0c0410076106aacfc03d00821262acec5950d621b3aabbc5492aed566e2248f3b021b0434096559987f61402acbc44929ad565608b8182ab270fec8ba55918926563e3f88836ab1b15243108832ab171884417558982da0c7242dc69110b55536348954ca38718f48e1558787224f2aac2c63d0871216e359885a908f211c323558381121732ac0c78504a93cb679680f71cfd55fe2fd85990c851ede3db8758aafb1124321557b8c3616642fd8391089255e69e58815902a190aabbc6b910991dc63c5882d04ce19140f892e680331dc400c55758c661b042c455738992125aab8c02f0066060a1c2c3852adf0fa41cc556d8bfe17ec6ab55578722555aab5c1fb0d8a47baab4c0b50c1a0952ab3c3f308315596306883290a7107c429517b8c3645eaab1c5950c89558611e8328a1cb43948ae832aaabf13fc28086870bea0caa701ce030b263832aaec5991c21469619685ef0bea4692aadc67f0a095566a2d80b8aaaf17ec2cc93cb102a1912aaac739102d03de07b80bc87070e0c1cf439d87ce0e72aa9c61d0c8955462d586bd0b1154d6a9795350731553e1c18398a5471a8c2d592a3290e15baaa6c6b309921b42aa5c059077200daaa4c5ed0a09551e2c88e14aa8b09ec13c863d24a1550e0fd8036aa831654700553fa90e4364a9ec3e32a6d46662a685f707f610041ff91990732515c2b8519984f64664141553ba24a475c2615539873254dea1885cb21b154d6a97808d07d2079c2b555338c020952a5dc691297554c6872915d065954be2b8943103cd45d631e917486c308f41b0832caa5b3f3c1278ebca7a319d49e853d38c6e09ec9e98588aa57163c3225529847a449aa93cd35016a2caaa92c2850cb9548e30186950ab5458634382ab22c21412191c3fb0645548627f85010906547e2008036aa3b12041ff84fcaa3718bc21f55198b324dcc2b155178d761c6a9fcc5e30cea1c6a749d3f90c89027e05a833d1d25027605d809f01394f0619f8233050e431c90e88738f1221ca94fd29f228d11962318464a62f4f048d39316a7ab0a7c19893d4a70f16649c354f5845a53d29b2c5bf26c94e3e1f3938ea68b153c9a242db87a60b6a002c051000907d61e781f4a4ff1ae493f52c38a164b0a1c4c059071154560419384a9e7055ca7954eb87b653aa963c697258d14ae04c852aa96b1abca5a54538132514a3a0c0e10e8104ee03e813aa5e3042497853df8c4a4f7a8d8c08b236100a61f28028a39301548e4549b81ca526aa2ac0e528a9512e0a8944aaa27144ca5954bf87fe52fa9d3c22f274d4ec60a893b0a4d71ac493554ef87c653ba86bc34921ad54460b49468a91b088ca46550f87ce0e62a2fc54328bd4f2e2fd93ca90a3188442853f38c1e4fca062c0e101894cce28c9332aa1b08940f44843829a210a420c6b51081542e071828d2a1337d43c6550782c24e12003c04b000d160e1ee8582aa0b0f9c1cd529187ba4a42219c3df086544ae1ee912aa247011c89155038c7a034c14154e185565382a80c6bb230953fe592860d1a5953f61f784f6a9f719fc2814f1788523c5aa7cc22d0b9953de1eb80eb0e4d03e607c80bca9eb46f42e554f38d960be297fc1e725fe07a20eec20f0aae07040ee54f18d4615aa13bc23f04ee029aa77c581077d53b62f3843e887b18f421e54eb8436055c39954e981ee48aaa73c5ef0bea110a014c04901f2023c014839ca9cb1afc2615109845a4422055c0ab015217daa71c0fd08e153861548036a713071c9c454df87023922a6ec0f308d1536e85894d982fe00da8e4c15b23910b6e16d83928c7718ec1b2871a84d709ac07880a4a58f145496354d787e61042a6ad14d0c8d534e33c867f0dc953461ef83bea91f4db4083948e85031cfc3a880c3001a04ca13cc2810bde09e22b3c6130acd435e89386a921ad533ea5894cda95e5334543488191021c52a66d4af153f52c428c8a9ea9970a9c1a290d2a993120c27e54c7a2b642d41c08689055a00daa62c86f23ce157a9e2c5fb2789530e0779250a9830a548dd410f82c204a49c2810f0a0552fe01780330902060c28154bd81ea48aaa58d4af29621464a5c54bb8d72132493f54b9836e320aa5bc5fd278152d6346941aa967146c28c8d2ca96306dc6534d859b0a37f2a57c50d0a263232a56c62b0b0d52ae33f86790dc152a61e8837f083e51c2a53d18f0ffe1372a52c60f0ad504661de945d0781045e08c8116a947107ca41452f8a5e14a2a50c1c103e5527e02083d1231d52761f0808ea9370264a2a54998dae1b7408654978f9601baa4ac63f08cd524e29f949182d213daa47d0d502650b6e16d84d8a91b1604100548b87c60f02a44c42308ad521e1c083dd07314e0e1f384ee8a570394212852f01864e0c29554858d865142a41c3cb074d5206117808ea8ff053c10d947d82660be4a3dc7a90eb151e62f38442a657068499554778122) (ReplayFast.packedGroup 6 0x55ecac38517016a0e44639881f2b261f54222841a856b16642fd86af0d2245d415a829d17921aa493d42f3a92e520a065c0cb05e60b3c308930d0c7e31343788c6117923284b018517053e15243588c910246471a065c2cf05e618449868c4d0d222f246508aed053e0cc40919199193e032cb198b6aa333164c303963a81971a9c308930d0c6247ac06593fb0b6e12048cc823b2a694fee3538611261a0a5431891eb0196196cb2d85b7086a4664282823b2ae254d2179d1b305e632a22d0c58f23d50bce62682cf0c224c345e486910b42324423a84c905e6141c6308333024619cc57642f38c224c345e4893b127e18fcb189283065e327c1798aec8b4318449868bc9053e1abc36485a116d62bb4198937ca72f00c40c145a18c220a54315865b23d603f42d79397153e168409e53978c2247ac2d7862b052a196c25484688197184414a86310cae196c065965b07da034c23445a18c22168254fc0d32cad032e04280cb24d11686315829523d6196c2c0961308d112a623d939721750b3ead18c4d0d22550c1678ca719221acc4098ca327f6585a167c6c92a8613b43788691194e24fc49d8c91195211d426486b306a22dac525961710de21b4433882d0ff2206c859954d10b6455c10d8c7307f6564c069844521f20e8c25484ab0e1e2a7c0a78ca3299e399478885fd0b42191c15b80e3059d2a7e648886d1036216c2c782950c62318454f827f02ba09e4ae59487047615b4a2b81e525fd550e65394150d221b24aa1893d128232a465186af06a217f430c8b6b1496146437a886f10ce20a441690b32312599c65085950aee190c222841f2b2631cab33c6c50c6e56ec09e83b921ee598aaa1c6910d9224f44a08ca906a22dac52595431942152430f961710de318428f90cd18e659445765543852a550ab32d23f227e455ab2bc63d263a0eeca73843b04fe0fb414a93a2ab7708ecadd55438c6211ec09e83b90a3e13f489485f5080205dcaa1827a827b1b1423d84c30972161c09e94fcab471b24b2b94152b45595eb2b8c4d2cbe329ab31c51f225159860b69128acbf1a44654833b2c2e1abc43390b321e2451c2ed8625063657c4639565da3d6596e13c822324d159661f68468acaf1b24ad1c4ed2b45589e11b8628ab47589c64853fb90de21b4414881b27f646cc65053fb8d22165430b885b0aee1b3464883a3098a568a989c59927f64f2a1a4c349224e17a498956558a2e594e05a819aaca31bc411a956587e6559292ec69124b94e5e36283bb28124e5c26154078446080a8aec17d22ba501ab27c5950aed59363579188ac971fc424b56498c0e1cdab23c54f0b8639c2b22c5fb050e4c6c8fed1fd2439572623a95c8ac87206c3f68691093656cc3665641a69a39fab1fc3df08e158f6091829f2c77076498d881d903a0b2279ec4c91e7958e6580910f1999276e14f823503b20c744ed82c8aa4b02d41c8860723ce1f4c3c29197083655a42c784452a493c860f681d9067a3c82b1bc475099219ca3ebc4450ecf0a548c34673816a1a4424b87670fe5121605a81230c1a1a44b1b87d70ce6121420d5637816a1d9e3b3819eac6b1acc8e35633853e1abc9bec3510c4e08dc9be51c78d2211d42648739238d0ad62cc85fb0d5e1a4443e887b22ea479c40d855b056a1b3aad4c7c90f4d45d62cc85470d5e1bbc348887d10f6479c40d95a91099167e069863d22ea17d413f42f3853e08d435786ef0a8e181c0ec88350ce6479c3c287a123564c6c90e8257058a0c5c2cf859d01ce0bcc1a8925eac631844384562f863a58b687888168c5318a41f9882eac570a5413c56298c1e4362b0bc5192c2d4dc69b886f4ac4f132483856258d22135417986d0aa3f5474a8f84fca5434c749509408ab171524ac556238c3e15eab10c29f2b7d587e96e84bcac3b08dc18e561b8b3237b2b0cc217059d585e19d86f8a54b1acc26484750ff2206c25492a510b54da619c9368ac2b17ec4195613819609e206bc0ef01ad5816b028beaac23145491f55cb90da1fb443791e70d223244ae58c9f08ea4fbaa26c383289a1412b07d1350bda45f2b06d05720be1b2c81053098c0a4c22b05c6a70ad558262f690b8ac0f02d47505605984611245fc560399524fc4651560181f203dc32d55ff82fa44a2afec6c30d1156563619135225217c42009594abf7184438155cb8d22329c64895cb247d57e616886889d571b242768c611d563242afbc671093157d6859877e9d5702d42648eaaabe7011c02282eaabe305b485d530985de0e44348880b0fda4c248cb81d30d960b8c08e849aabdf19c418b55ed81a609e2151c2a505461c8c3b481da86c305f41b055eb8c4e451a54ac8672166158a3a6c74d15294a7e30c85fd253d57a60918f5eabcf415c823848f1e81579604880e1016d578e1f384f6abc306040bf915aa34b0d8c0be91a4abbf120c0c155dd87ca0e82aedd5db15d5552eaa5928aabb7281caea8ab8ab0753f41f79582abb30f9c1d055d7a1fa535aaeac6c30c75574e35395d18c2615c2921c509099e1a44ac385992486479c335885f0d99573e02480470ae1490e34883912486561a9edd3db0c8d57361f9958caae711d4ab955cb90da206caa655818466560443745598d9a122c2ac53efa32e0e449f753118a924c42ae4c4c910b6571ead98492ab8b)) (q (ReplayFast.packedGroup 6 0x21a437a56a986be4bf2b53c6af0e215a9611d91c2ad4705a404783e107d610ea9d0c0d307f643dc1da90f88eef1d543bb93a0ad430244060569f89f21a220a3c14702821afc9da569d8d421c0ab25d0151e66123c8075105816a1834882479fac961e7a121c0bb297a090c195569b876e1b1a964c23d25915a668a294570b11591e2a69646ac2f1a5cb0b439587aa0e52b4bc45f2a3553ce10d94f2a8a7038ca29413b80ea04ea96fc6b725bd4cbe34d932eac471ad4b1156118d2e58428cbc69b232d55b62fe956ca637181c98d53a780a64e9ab4ac61126190ade34982b6a98f0164a63568385fa5a0ab49c5931c095a461c8876723d611142c794d727d2465ab47c4492bad5a36199833715c146d628e91b50e0638a433a85ed0e3146d62f185e7236a1c62b45c35f03855a261af8812ad0f19d48c2568587d611a2b41c22905c55a061988b50acff02d4768567d839a0812b3dc6c110b959e633a8718acef0d2c8c056758b2a164c6155673a1de2ce2b38c1851da14f6635493d8acdf014402684aaacdb1fb440d927aa813502496056678c26573a8cfd19f0a652a9e558893b154d59061c896668e5f1cbc86153c98b2649749e491d8aa6718d4a9954098b26590295dc47b07f64334a04853d257502c630d80b0acd752f405d8401217159a606990f8abaf0fccaeb5667888e535a9fbc6170b2a4fdab2fc61b0896190ab2bc613261920c61f98830ac8349d48ec563986be46cab1bc6130d4e133c34887ed1036571ab19c38d0b1e495ab12c6c32c270d7c38e53f7a7ee4762ae3d5c723b1582611b8316a2f717fc8bd557f8c36112cabf53fb8d8a4feaa99d533095136a62658da8ac07147cacc55cb8896191aae4c44d0bfe191aad9c6190c8556b62ff8b18aacb1894ab25371a63a2a5a871c52521c5215e42c88570e5242cc9b84e6382a2398a20ac6432b661052ad1c6092b59566e2a386050de2189c11b8832a64f4c9c86155918de208d43008832aaf305b486454058d1e5012ab9c50d0a6d2f9e2268be6aab7410475e81911e992b6e19b833315b5550e2658532aa670eec09e54978b2a214288dc44d2235520e28e8c04a17b149485e53fb8776130a9fac51f21954f3e292844b0a654c7e3128bfca60318448f5524f89fe140433c924ea5bf18942938716a527179c2f68656a2ff0ccc5af515d8d8a18dc2c45055810a020c18544878112121a6fac5af0d8a18ac1d985868f1b151c1c89590885b288c98e8a2a862b1b1425e40b382fa13042fa832881630fcc224915122f6190c20b82190b1e02cc058905505160e8c3c68df508590ad623d86c5054a0c5425c401980320dac00c82b522fe32a215ad15d221a327c63082b5194618449868bc9221e2bb215ad15d00320d3c15a8562a4f71a44ae451c7867a466611982872ad1457600c915d22ff0d7c525515d994e32a43578019069e45741aa8b6b0c4e451c43c872926662bb28aecca70d9231348ae84ed1922132419d9056a2bb31346538019069e597a87ed60922f941be11b8337016a0a1c18b872f2a650a962a782a4a0ab18dc9fa4eabac7233fa714d17f0e050b1e0918333058d2a7e1fd955b10b924fe18b91a70df924ee3488391262519ce2cc9578803300643398ca7068e113c1a48bc9025a048c6308aed013a0cf405a8e7e8ce7250449e80190d2219cc5e485190682048c37c886d0fda20d4648915d149520d634895728ce70d14153832702fa292a337c5fd0de9121e041829a890b0a9c9e744798a8e4b7c9604477876a0e2a227c2af02fe0c9a187c24b1da50b3e0b381bc819713dc25f4019859e00646549415192211d426480cb0c264434941930d065e141c5768c61089e2f22065c2cf003232a4a0a8c91099211d436484ed0196328c8d98ca10b2a1ac42a48c4d0de21a4464f85c320de0c3c39c88172b0e3182187c30f053e41541a58bc8889f048c33941dfa1b2521c94941c38e3a19d438285e30e3d006635780cb189a1bc41678ca30c32466464f854d0d4e0064197834b15da2f2411a829f0246292c9be8b6b18c2145c0e18ca103be58dc64841df98c2328c3008a9f0d8a31cc233810d07e611248a88e2921f900661679199193e184c353854d0196328c30c86af189a159c2838c6100320d445b58a4b15da0cdc0ef8bc90246070c6508637090e471a0e1c123053e02d419b8a4b127624fc37886910a9216540e187630f3a217c41a819d058e0a84366962508f211dc0b882f10e46134c242844f0e4d121e6308ca3153e1b1463984672b35077e1679199193e159c62686a70c26032c651801906a22dac57683370a0e153430c86af03be121c9a68eaa890f318457680b5066e292c2a68ca3128224f437886910d9219bca9f8ca10a9216540e1885f106a1b3424384c52c82056425d466f8c6e0a9409e8315855245841dc90f683bf2bb419b8a4b06a22dac63086190d2219bc14e831503be328431b82a5238f571475542a588f64c020efc0b5066e16540e1876310be067498f959c838717fc41696510c8631cc2229592803331842ff8619127624fc2b1887d10f21e143d68aed046a0cdc9ea937f218655a418b83f507ee070c10881df054a00628ccc0cb1946313416786910bf616648cc832f06962bb4b1e8bc8a333032c6518c4d059e0ad42b1835116d6292c6308aed0bf6) (ReplayFast.packedGroup 6 0x1aa464645cf8d5e59349b094048b4f173c50986a910f221fc394872d14fe169c4a745cf904608e435786a90e22173c3138a4715561fac9dd4aaf885a289a555ca6325ca28b253fca910a264b02411c82310f221fc394872d1426253c30193c6929f08e43548a91099e55ca411c6a914aa08e435787110b9e4f1c3f5c23910e21cb4b608a468473208c6608a130c0608e428992c10d4a322c3f58c7a904708e4404c6a90a5a29fa3f5c86f0fa65904634476f8a3e42122d3c6032775166e9f496408627131c9a742398b361a9411c8313169d140e28a9333101221ba189ccc10d4a166c11c8d670686169a11cc23906261a9459d8db31426352c1c88cc10a2a1aac35486790a3e0d0c05a8ead208652f41c1850286271a9411c8db31426352c66086030dda151c354868b0cf20d143f58d03167621bc11a9565062508e63528c8b14263304352823910de1dbc96047eb865e146437e42398fd608e40db894e8473284c66086030fa614541c891e7265e208c11c868b1011285e22282950cb9253e3528a16848f1f4c1f982472ac9208e2ef824690130d0ca9247eb8d4a06dc538476f8a32146c69a4769816a3b022d3ca131982180c352859b1ba2146434586fd10de1f4c11c8391169e549405a91008b375a1c11c457b8fd6203a151c3910c0a1424151447988ea11e2249c6790cea130a23cc4c709250fde377862507e620cc3d8887d26320c5a151c4472bad09163b787a684731a9464582391aca091435286a9054614b429183f71bc247b46ca43f799820a8c35286a90a5a142c11c96cd1a4a119c226851f21390fd62c88aaa854708e435286a90cf20a8c189d3f51b050a8e11c86a518f6284c66086792196141c960886f23ce0a8c95d95330d4a32dc2c891972db10a8e3528cbb0d4a5b6464c86a514a609146608a132c2221bc8f38619232e166c11c86a50cf20a8c8648c7a85471a945098cc12c2221bc8f3894f048a1adc34585150dde11d423c88672166451c99788710eca180c2a382b302da05f48aa86ef06760c4c41983f707ea00fcb2a82a2847333046b2824514261a9429382391bc2384469f4239848a35943128a131982180c37785470d4a0acc33c8b4909fa141c960886f23ce1f4c41496db155e13046b08d1107220fccad19197265e535cacd8239042a0f64411841f0ed21dcc3ba88090b4e1ad40f9857aadb7284c70896d896931a9463483f11426330430186a50a2a0e44b088e1110de1f4c20c80b51691436ea5e85831bef02d47624de7898e379a6b2ccc114265b4c12295330c321a9443390b30e221adc64c82452a66219c859919b10e21cb43528d6514265b64b6d8e111b06436c6fb56db8a16113429c56d98d4a31a28aac6a518a93596122953314261a946b28cc118d238462fd851507224554b084cc18d4a1aa46604d658c32284c35586a50d5219e433a96d910fa21e48f387292db6432c28392c11aca0e448cb858f0b22384431a90878b0e160c84356db94261a9435496d31b355b6635287110d6e31ec35296d925763262b6cd19b0d4a32dab69c519258154ce3528cbaa1b71a94a9947158c321c5255ac44b277621a486d4245848a5b4c35486a515695b5e33a885c848b5b4c3528245151d45568aa9596ad9b1aa453fc67927e9091628c96cd0cea2174b6b8a132da61a943458719255e185453f8a710c061bb42a383910892565caeb87d10fa6202c437932f232e1bf42c88245168529fe3528a7eadaf5b4c3528aaeadab14548cb91e30df956aead58642ada75b2cb66c6a519855b2e33a961294271a943558caf14261aac64256c98cea4442b60c4cf0a1614da509ca132d825b2c00c96c92d6d4a8634586792541588e28c86f49427284c9579622ad8b17f49dd56238d5632ca43ac627046e0d4419d88752c2d500e028804f2c4546a601e8041093534261ab940294275b048d496c50c4e1abcb66834f228e21e439493332d9a34241ab86ab142546a668496cd06ae46a43558aa8ad9b34241a2867b064e1aac0be8a4c9a1346a4b6296c10d565b4c7008d090d5e189c1a896cd228d5b4e3558c4f0d565b4c8d48cb2ada75b14b6083512d9a45aa8d4c6750e321aac352862d0b8618542f6867510ba5b14b60868b0cf232b48d48cab0bfa1bd443788290dda15243588595215e503c9bc825b18ea20cc2138576a6630d6499892b4ada30d1419356cfa4ea5842969c359068a4b4ab66c8790e52585ab62d6c500325b2e35596c7836e2932b62d6c50d562db2b62d6c52d8e1a2cb60850b099e505c35886ab1966187cb648711255214cc43d8879088a206c39491d90dea163c2fc8cad0c620a5432c56c98a5a1aac35485250a4631d48f68c92ad8f1aac65556c58d5619d4b6254178d6217f42ca9416ad8b44445b6540f8bfa15e4a0786f4ad870d5c1a29402ad831aac3548cb0a70f0a1c50c53738d5e4dccb264ee5a70e3b92703c5950b22381ab5fc08b0112171c37456bd8b6a1972123c24708314a3e22383f3251d494e3509252ad775934b5cc44d08d95ade2858697099e1abc95b56b58c7210e290fc3e107811b9e35f86e6a35b183c2da9475243e15a432a91ad0dc552061f69480ad670fecb3450b78c7242da9a1c7ef0fa61e1420d8417071a177c9a156b189da429ab57d0ff2d095ab629186b723115aae22585fd0a66)))) (q (q (q (ReplayFast.packedGroup 6 0x29da3f5d1a7242d0b5e33a813d2c26284c3f5860305ae08e45468a5d14d2151c501883b144120c62a38605106210ba540d6c90279297e338831e94b71acc1d2862109a90b5e969813d85ae04f46474a2d8d6643d2510c61b14bd285e28d923e8b3718148cb85090b35280e37896268d571ac428594088a07465c8f3885f099e14248ec866b13410b5e09e86a9198a284c30182d7027a1a2c63696d506862bda227ccc1232d0e0e436961085af08e45098599027a113c1c18d630b26383c6e685150c06163cb088d4b10de37943e9931d1b32590416b8018889f284c1c186030472164c09e86a9089e357c6e385150a0637e42d393bb1a2221bc6ef87d32c8247b46c945038706284c11c8593027a113c6af8dc70b1e1a2c3558d9308be19745a382950a0608cc5dc46ab8706284c11c8593027a113c6af82d71b8d113e22786ab07061674509858f027a08e416b8d4b18fe4c7464e48658466140a355c44f0b3a284c1c186030b1e04f434586790d5635d4865845f0a0e197459780b506860a1414a86fd2b022e92355c59d07e604f450983830c061bb42c785470d162cbc28d80b506861bf443787d310ca105c50b8ba4889f113c1c1859d027a36dc28786ab0cea18ac2c785870b0647bc50986a90a3e42142ab91231fb1202632a865701fe11a2227c6ab0cea18ac2c785870b06167450983830d521454227476fa01e155c7dd4383827a1aa466242dd8346530a16bc51507e6284c1c8860304724b04abd8d4b10de479c3e9919724ba1064adb858f0706284c11c919707221aac33c876f0a7e420c365902d05ae0b7482381911ea90e0e09e86ab0cf2160c1c1839f074247fc33a894f1bca52b46ef476f888a42141c1839f074247fc2a246a5a4ea513a2cec13d18da156631996788773166430e828726f1091e31a83bb27f606b4221413d848e32dc2ac8239101204f21c7cd0318bd04f611c8cb70ab204f4291859c827b1dbc638876f0cf65b0c354813d18ae19ecb618cb71426180cb69851910de1f4c6238c4507e6464c571413d940601543b78cb70ab208e43578a130d4a1aa4159868b036e00642928c7d125a180c28593bb071e50244368c7918ee206c315813d23b20ee42c7966321ee21d4ab58b64940719d433c84bd09860f8435281b729212026292859c8edf202465b82390b3b06dc00c438fa58221b440d886f105a479c357859923b20e3a227c3910edd091e41185590b3a1c3c6b08cb70472284c35586a90cf2091c2278a45095229245408a42889f32dc5098547148658444379651140d091e2ac859d1ac219d4227824725ca2902227c34f04b222444498a41068a43a495a844f286617bc01b928b2a960edc216ca490a4e2912123c8230ab2358465b823914261aac35486791442180c2b986ef0a8e0e44b08851510de479c99791970b1e280c1238aaf085a2a0242bc351145916765538d61196e156411c86af14261a2c411860316ee167400c85a70a164eec42b886f10da219c95086d123ce1fb48598a6727de4c248a38671065e0d142ed893f14b51676301849d0d5e14b495d852914ce201c1c896110a2a340c3e4886f10ce479c3e990b3232e451c2ce85d908321044074845896ef284c4118cb704721abc3128b77228d2a9e5248d61196e156411c86af14261aac354868b0cf21324291852700322a045398a672196141c960885710ce216ca0290b30b1e29bc8a3845f0c4e197414a8a209503148c00c84c90d5e0e446888aa7150218ac22f83fb219210e486d8a189ac332dc11c8a130d5229545278d612c22290a6b0c86f23ce49745214d4b899234461c89611252a4b1a26ac59324f90e3e30186af0c32166468193cb0c8a190ca0295230d9e0e3c10880eb09aa1154ad482f49a07561c660d1e32c2132de2ac8cb70a4a14b4354867927ea31ba65bd4b9148d297e2cc957c9447095c07382508ab3156451186a9191a284c51186a90cf24fd452f88790e52544c9604a5f84721abc388862518dd288e11c80192d6e08e400c850d0cf21aa49fa82390032169c63e86af0c4a4efa375c87f0e5a14da2d3c4cf003115660db8a230ab2169c11c8a4714261aa434586eb196e33049728a5e99831aa411c85590dd659345584cb79a2659342cc917526e621f443d867123ce1fb49f78cd498d31aa464d46eb8ab2169c3548a6325ca15643548a2d148e284c35482390ab24b941a286eb14e60e4431586af0d5619d4313871110fa479c8cb858f210d1bae2ac86a918d608e435785590d521bac388887d23ce291c509867b24ba2d14121918294bf156411c8a4714261aa452f887d0ab208e450986a90c4e20b455885fb0b324e1c3224a5f90fa479c5dd95871719288e52385170ab21aa453945598472291c509868b1446180c3578593233621f443d887923ce206c39485592581288e11c86af0b4e284c33c8a5f10da21ec96087110a0e189431390cb1445297e5238a1314be2dde43c87292da5297e40d8a4704721abc2d386750e221854312862716ee4a9411c8a232542297c9728a269447296c9728a2296ef31449728a2a96930ed421c4b3b8c4a189c5bb494f8cf219d425c45a78d5229544a782390b4e291c00c8a130cea180c90b94b510da185430f8625148a293c95292bb14912aae1fd969694ff0cdc57a494f8676208e3548a548fd7) (ReplayFast.packedGroup 6 0x1534659937b19852ee61b48e5493fb19f42a6854f0cee4de437149ef8bfa180c70249a78a9e154c111820091b7476c68c968118850b162f2918c8053269c73889a70bd617944fe80290cae32fa014c9fd13de32fc115802902d60c2c34291c10be60db419282850cee179438289a705de17ac2a68655053201c41f591bd13c2280446d8e4f058927be11591c1005205ac4d385eb0d0a15342f2854f0cee0c04af98e0f0caa0a641f591bd13de27824fed1c1287a18fc7098301177a2ee44fe86770bca1c14722946e977b384c18094090a9a19dc2f291c10e0a51bc2f986850a9e2ef41b6832527760cd48888d0ea77747047294e45a3b6394a5ded3bb177a0cfc72251c1934e39c4a1e941d06ce0dcc4d391c1177249b6721926d1ca92ef614393ba977315342a78bb9177a16445d94029934e19f433b86e10052530aa0ec5eb0be60dcc1b3827a93fb17ac2f9868524c60d541b9827a8053154c2a689a70bca17ac32b829703d21a148e085f306da0c9433b91950caa19f43708e411ce227f4729824f1c3e32cca0e82ff005252b2a61ce0f1ce152e62a68551073d383e709854d0a9e32ecb498e0e9cbb397473852c18c061a54a6292c0a87b153c2a9943c9bfb52e46db85191bf952e6289850d1ba5397672185751cb951be2a6854f28dd52d616a8162a95b39c472b85571c81456e0ba817922b5524634d9490a4db097c72349a78a9a32cca568301134e2f5472081d915ed3936117867d0a9a153c33b926d23c23932a56c54f0a9a170c11793310bd617941bc865a92ef1e2412b4923a63658b49ea42c592460b144bb45038d36140aa4ec22f266127f62a6854f13fa2d0293ad2750df947062f585e5238150768ed941d1885476e8ed8e4f867e0ce45f24e4d8bd6179432d4e1b9c3639342058e4ea923180cb6a491b923638ba93ad27524d51a9635286cea8f3088c0ff51f9867e47e24fecb4f0b262d1a4f7c9ef0b2627f2a37d5471c15507670581d916a150262a6854f185e164461b53fb9c82391c1258e1ea7df390472582c11c5d046e33e86830d0a19dc0d481a502354f262a6854f010e02142e353bf889a2cfa709c54f1c254eee2a6854f2b61384e9dd85990b22384a9ddc54d0a9e550470453878c82391a9c0c54d0aa65432162c29f0d3a08d40ec921d24220b129bdc5932c8d4de637283ef243138960888e24a6e70fbc2e3535387d611ba9a7c2332c894cc61f68aa6a65b31040918dd0a633138499653099886048c6e952d38bd217bc32b5227827a57cc91352c79e9a3ccc1318edca37f0fac8df52bb80323292952c12303b23ca2950d0131faa092c767528b8bc653b24d2c0191349247619e891c861f010c0238fd9061e405a3eed23b0fba214293ec6090d1a1654a06923ea47b16fc2e0808ea3db178ca3c51a79e1e10a484651a58d1a505a8c1d09f212a108c78a51798d7e13da8bac07500f213ba660c3fb198145567678fa7030a3d62898c6252d4d44b636484f6a2231644628510187c20fac21c50f58c5e4ffa86dd51d21ee5482843c5ad2b5d420e1a08a80a087011ca37405b87c2016c2588033077940b61a391809d831ac49e44ead80aa01642614dfb9bf62942708c6812a7537ee629817d1bf6509c4a590e69bf70d5c6294de9a6ee33b26f0c1230b3a21c43b281988ed30e443b44dcd87223d426d9c5df04ad1c860be91a50d021a1c3904d95894212947c54d8380b252726b2c2a72da1358634d85090f1912a685c85ed2701091e23d83fb048e12a2511c87b0f3621f43c291e70c0e08d414f83310d3a076498d8251058a288c164855f07aa08648964d23867208d41a88d218c4e1982681c1231ea1330631c8442996f17fc30e8287108e55a253bc7d514ed31fe2d4960a98d70f7c1e04c69850a09e22eac6b90ba92ed609e85f1080257025c5d5c30a092dde35a871687fb19fc38c40d187fa03442214b698a8e585220dd1790639104e20d85d308252a9e2a7854d0b91199eb0891e3265d198689886610cce4dea330d1470cc244c2540c5fd0ded29de2a386f1046a592239bc5470c0a0fcc39b4a21845207a2509c2ad04820cb22eac6210ba924ee15396c290470ffc1c547918d3e048c16446a9825a396c9a9459d8a3618249434559902e42cc8a4438f8b4e37ec2638de885af04f4023804505d108e609e82a72be6507209ec59d027a288411c413d8ab204f211cc23905ae0e3c26486b3027a284c354868b0cea4614411893b1a221e42411c13d0cea461411c82d7071e1324354868b1a42349c6918519282d1676509823905ae0e3c26488230d16344452d859c9047208cb65813c8f23383452d8d968547151c151438f871e1e4416b813d14261aa433a93f126622a0453b8cbc95030b5c11c8a13071e04f49f886752c2629446818a42871f0e3cb43813c871f325c11c82d714260e3c6344a778c3a17ec91b854718ae31f437882372c1e31ac28383912d1d1e463c88a8116d24fc409e47918f22325c09e82d70472284c354923d17764abc5da8593089e2e2a2cec59d18c91e463c8813d0d5219d48888b728f23284c11c82d71a0604f433a911116c50026108828b0f221db4399800903b518ce319917c8e4355243904a258b262142510d6d702790b5e09e8675230a19d409e911105ae584c51242d78cea04f442e961305ae)) (q (ReplayFast.packedGroup 6 0x1bbc0218049125622d401c80b523d24bdc7628e1d053a24e424486b7109900e609188f68013445c379851f0ed201ec040830f0c7e11c488b89330d2e539c337886f105a17f430c9125035a09640218039008e01241598301127a41ec7e9902f1d96191cad981530496039c1ea8008927b24f4226892a8ed3445c37989330a3e1a5ca73830f0cde21bc41685fd0c3244940d680470092464c3b486a30ade163c321844d0246241a8c9c12311fd0d861c8851506c10c3e45a91170de6252c90a830f1121449645a9125008a010c744824f04963d041bb8f32a24b01140238f28a22f254c45a81ad051224cca6188f7221e24aa4b4c69b0c0e58f2496c13d2559220e226907e8ccf235c3b688ca88ff1864322444f8c225a721b0d2ed23c642fa196c60d23250a2602280472a6509360f8920a835b24cc0d6824d116a539c4a68289124a08d49b4886f1256479c2a386ef1a96113c92e95651272163c4a4931d12590a260d688b5049a4b9447b81d90cce24aa0d6c9452b3621b440d824d29ce253434686af126622440d6858f0d9a06dc2d341ad916a06b411a8289049a472cacd886721e223dc14f831d02da011c024856f0ada19e42f38504835b0a240238049035a15bc2b6867b0bd224cc19688fb06c22232196d59b10e21d9445a824d067e24944958355065a14540b69324835b566c436881b29ce09344a6868d0d5e163c36681ad099224ca0d6d59b10da206c126894d0d1a539c357858f0d9a1314437882d12d222d4305807d003e24944a48939047a0d5431b85a90d8a252c30c864527a60a14a46827f224a12ec0d6847e8513566c436881b10de20b412688b50c16539c4a6868d0d5e011c02482b3027a25149d2856f0c1e163c36786cd02ae00e449988831296134c30c8645051258624b4c24d116a182ca73894d0d1a1abc0228047222e21ec43c881b0e52431c37b832f067225a4ac086cf05de568e17188f6a22f445cacdc24d129a1a3445a860b06861bda4b4c90d25ca25a288bc94d222e56044a25117a9ce25348cd91170a4a22440db89a4ab03011c024858f0b2a15b4aabc60f1295445e436881b10de20a4a73824d129a45ac1a7919b00f601fc03e80810ae6445c34686af003a1b3442084c50746128449c892d0976535c0a04d038c3217f4a0d424d9256254ca61894d116a24cca73824d221e23da126c3910eda010c024807f01025a541a585cd129618642cc95571d86093482247698086012468188b10ed22432681c045009256041c88d02ab03011402188cb016a048c742557d809a4962abdc043009244c676b908908164282123c2472175433e85e90cf22611c2e38590beaad7076474c554b8a4a44c2aa3c5250c4a506aaa0c59513a51a9634682c305821a92a9dc60f0ae154ce1a587aaa3a7151c8e955238bf2180c2fe95cf13a954862fe86fa956b17f455a551393861db44ef8921221e2632187c295036e147c18754ed872202d474f54e786ba255aa6bc0d329ce540a9bac6c326e953167d496711eb52ad62908ab492e725a43b68972a98725143b68952a9731ac42ca91d8a8df180c30588ca89ab1a3c26a54178a8e20bc3bf921c93431a6c4d051fda6360cc48fe47c1ad9e216a3dac5a7282d1dce88788d88edb1a9cb33473d8f6a4f521cac89d0a4e22620eec0e7049607743b9876d0f821cf41ca8011016d38d601d804b1c695196130828aa4bf19041ec925ea87b0394a4f541da6b604f4a325409888a151248dce31071a246a9ddc5e50cee0ddc382538782c206f29bdc37f074d4de6ad281329c77081c10c82151c754d961e7918e9c7715342a981e91c7506be86a92aa81e303c40d7532b845e4642933c69d2c7547161eb8455238a136261cc54f24ce30e44fe8599186149b60838e62a3f30cdc5df51dba70e39c261cc54f1872499a53dca7b194919ce2fd86729cbb0244a8549c79cba271a8e0c5432221398623a8498937b26f465d8e599ce24e1c7304e57a1aa210a719c67d0d061a1433b8b8a9c6352e472b46db8db638cc25084a31c6138ce72c84a71c6546360ad932aa22305a40de4e5581ea06f2727c08b025139160d081bc9c2719f4341805500b212fa53dc54d0a9e29ea707c5e51c1d1de60a78bb905f21de43d34e0f8cee1c0a5dec4d90b4e13724d6c5eb0be6153c2a989ad25aa06940d1827f040909be42c86cc848b15342a98a20835f09bc0d741db85ee09140ed4bb9841a07ca4fec5930b2232ea0d6c1ad0659269e2c786e28507014c02b8282805300a41bb89fc80532ee41a7854f0aa600a4102926d16e900a60148bb9069e19f42f585f30bca19dc13d89a70dc6195c5de4bb98a9a32cc014867d0cee2ee470786e30b1e384c722834b068e2bdc5ea892318b13916662854d19661a543018bb91c1e384c197867d0cee00a4371858f191e5b546364e138cfa19dc01486e30dca0fbc4ac854d19661a142f2854f0e0a33140b48e451c26171a722c5eb0bca196c07e93649c1f2ee42a68cb3005217ac34285e50cee383c3828cc5177a195c32d93311c2708a41728af723f22f52707c36b1ca92ee65dc89fd92ae2564014867d0d0a15342a986771c1e1b8c37289fd045a16fc14c808f03d205941728e2317a9383e33b85e50e0a33142a680290d0a154c7298bbd052e2bdc0f4833f05ca2f525dec54f1972) (ReplayFast.packedGroup 6 0xa1c46c4043849a00844c6803900420934004807b008601fc14d960711b100862018021057f0d8c39040218012222c15f8021050e2222201d0b7003a006c0c18a9e857f00e485b88a4804300e44a58289004223dc00482bf06be222a15fc5fd069e4c5c1ac89248043011c02494510cea1aec040803900fe1b042e5856f004252141e082892a4623dc34c8639236e0fec28384390dea1114437882d1296002432386490c3a22ac477428983ba254a01cc24d12ae509401c81dd069900e61268039057e248435d8288857f077402488270012007c03f81fd2416254c46f88b5128a24ac4a486ed0466188c2014039929a23dc03e82bf01024fc42798489008a24cc49c80391e7912260ee8341123a235a15fc24d12ad0a268f8888c83bb226c022804703ba1eac03d889b03ba5064004807f05360afc46e88b1121a25720eec2bf0ee601f4022808109120774483891909ee24f448141dd8912077434582890eda1bcc022807f01025a542e688d30cce231447f8f628913122444d8289027a57cc340930d0bc61c6c023804506de0b8a244c1dd057e1dcc03e80430102241c48c84f71206133c0c88ed083bb0afc44d8045008e568c44d8049208e010c75880471f861dcc3b6800900f6007c03f808109125a542e681fd053611c482f8feb200a414420581dc891301f403f830a857f226c03e804700fe0acc4c482bf09123f0c160830b204112264c482b309110afe4c482b3113601f4022807f057e3d024c4c2890d76226c35087050bc61c624aec89b0086011c472d0051d42093c7dd489b8696226a462c009003e01fc0fe9574915723fcaa0489f8d3a4c2a44dc2892316226c35086bb11560d3c1af83670dc6163c44688950eda227c491888891574bf4144489b91ee1dcc03e808109ee22ac3b989a505120cbc3b68009008a257447289ab118a226c4bdc599269d2576091893d899e3d6a44dc89b2d1226d2455c76d13b226ec469910f131121960048237046a22aa144c289049a2192144c24d051227ec3b9876d13be01ec03f80812d2a173423889f5131a1664abd4289849a0a24432d51311b11dce3b98865122b18449294865922a1dcc3b6824d00f6008403f808110ca270c4bd89b50d762174957899308d626c41df85c70892164498c908b074a267a432c24d001246d447989f5122a263403d807f11b20a6c14388648ee71dcc48ac76d049a01fc03e807b010246d44f04773849a1dcc8da89fa90cb010c02494ec8ee709343b991b513851dce12691b510ca5a54490877313192196126876d008a010c024807f010217344fa859910ca3d4c76195b503220d2c82248ff8b32164c4f248cb8c2218b432b4865849a26341c889c28e5f18bc22f93fe85770cdc0ec872f27a9093645a8d21049a219447f890d127a232c0ec82bb12b9243648a8287116123fe126893d10ca01ec004807f0536010c023890d11623eec750824f200a0d1c54a88fe921b22d4690824d127a2194465807b001201fc14d80472401232e03d800900fe0a6c3b68045008e2754465890d050e3eec7998e51058240141ba90009ca30114021824f058639f24e9c33304cd219649e824d1a42189c4328045008e0d2c17182ef13a61abc4a594c3116a1a3c2fd8599050e3a4a4e9c93d051225324bbc1851f2525ce02380492b9e15bc2fc952a91f70b04751424d927a093445a8d2110ca01140219695057623ec1258eb11d120d1c47b81d9058225cc752835106ce3af247dc8b5049a0aecb4a8d21008e3f0c1a3895d11f60d441b58fce92bb011c7e18347008e01147948d2106d63f3c1a8812312c10aee02180472451093612682bb065e24f4a0c9695091301f403f82bf857e0c2c244468b808a010c0238f29049e3a2215fc045008e0af415f8f28891301140238fc105863cda15dc93d2d2a23da126c24d1279099e14f937c849b25dc45a8045008e01243b6824d283246547288fc31e82411c345826703b2240c1c888fe84cf1bbc48689d913560b0415d86af091e12249b7424d9a42189c45a823312ee1db4432834712ba24344b9835127aa0a7c3d8937d0f161abc35a826713b209344e9495d8dde348431388b5046625dc1a38043008e0124303895d152a0764a0b8e99080a3f4254acd210466189c47d8a952ad1257669082330c4e23fc4ae921d152b0d44389877e92ef5a5449ec95310cb25dc432893d1265219673d8865126624ac4a68a952c213b2e3468697137539ee4bb884d1256146c49588f70d3221942fe80470cde45b44338949126642cc9519149128a19ac1c892969a43002446f49778012237c49288650bfa0cec2f048b9824620d22f0c3511a41101e35b88b888070cfc304854703b2101c85f840325da21bc3c28e7b1065100e201840f12ee1782203c33f0c12205c410880b105e1e244368257080e4bb273dc40504ad387631590869a4308dc690466186721982432c865126522e6291871090cb252c45c8049104e1a5c00488df128a24ac43288b49173002446f894d0c4e1abc45c914706a2249449ec84d116a23dc19f90c710de1e14495800911be08cc03f801f03fa01140218039016a55a412f8e7a917321e43949611125521360228047027a0d1486e4769868a22e2187d189035b44fc3374009a22e24cc28c8933224a0c3ca7391170d2e19bc00481ad10da))) (q (q (ReplayFast.packedGroup 6 0xfc02086950abd26ee1a188cc936b053c477947b223d002600491be9363002471249ab8012456a08dc0090235269e0048e4c934b002491e499f80122ed24ccc0091b05264e0049530931b002486d498980124e824bac0092359197e004865e92e70024b5142b580120ad24b7c00921c925b600490f692c30024a8f495d8012439a4abc00922c10c8e004832288cb00242324953801247224a6c00929c1252e00494da92930024a7a49458012531a49fc009221124f6004941e8e6b002439a493980124e3a499c009268924ae0049222924b00249254921801249ba275c00909d5247600491e0923300248e84839801220e2488c00923792436004916e920f00248af4903801242c247fc00922411e3e004878e806f002401b408f8012023a47bceb104963f0a479cb7106a23152478c695227523be0a7813280430f5c01045cd82d2173215dc23505751de6106877891db0a9c91348eb8d0e3842471c68f14b5237e00c8c8291bb181c933471b8a1a1c6a333c0a90ccd0d8e224836291b3012ca1e48d7846a47f2469c15b1c892316346940e858f1a7c163486586622192426c68f10991fae29187ea88fb0f249bd42098412528223bc47d08ed22d607096a0916304f496748ab827a4b12452c13d28850b9609e82e485d704f417542e7827a0b9a44dc1a32851225634d969091231a6ca92478d8d361e32446c6b127ed222e3779564890b04f424242c7853e0b1a444c68f2625219634e89da909b1abca8c41f5841e07d23f5c50b25711ede2ff95968f5700241f7822d23a11dce0a68103094e15b488e40218a6200823b4d5071e991c863909041221a1d1c3b481d91f9e07bc113876d844a0dea3b4cbd7016a4d3475e4747867a2f7a390d041221a50cc0f68fcf2a5a092480594e921d91c6e34f935081971a8403a805900aa01e433a867901951bde284839120f51bce02c805508f61afc25f46a580b2015423d94e48d175b1489f96ac8ccf002412094d88ccb059471386650d7e13ba332c16527290ba609e82e88c9319242d38ca5098e2a62324ca87150a132c54745b18b62480a311c0092215180e00494808b9b45cc27a45af9d4a3b5c2c6c6cb1da115b63a287c7018600441d344d182a60b0417a449b80760384393435382661edc1a942f380a2134426382f2892b021c04285ca8777002433f86e129a608bc95e40d1801218f436283bb0b1a59a406881fb22de488c09f84c288070594a0e43b9801257849de436387e6186c21542d785f20a26a3d813684a31804119828704a1093640b81dd904243c43c4831d030a095a062c331046a0a7c0ec869d0c0e21bc43688670f0a1e6c87882570592061418e408181e64e4203fc0090d021a1c7568477006d01f60a8813480f711342248cda80e33afc07b900c8093126c3328494808f18dcaa894572545011630785b529e100860aa84a3177a007e8ef8842803b084412580e9084a098406287470f2a519200dc5af0ca90026126895705124854024801b00422534004829d05ae04f4af9836723662524177832f05121a543019274801301ec144833b00120bbc0248289049a485c436881b003a49ac4a492af12ad007600d894c8013008400d828900921a541b1824d0012011402382e305ae1a0400e897511c625bc3b4801f077225b48f88894803f0d8c144851912c100760108047008a0b8c19782890092219400e800911be008416b8681244a584c448401d8fd60c5a00dc07b00420a2402486950c0609340048045008e0c048f482e3053a0cbc432801b003a23ca00dc021060247a4340801b0c7e01242aa813d00fe020437192af0b8d006e03d824d0012007c47988ed10ca006a00fc07f0012007c01081fd027a093418091e90d021b8c038920b255e27d2038c0490aaa01fc04085c7008e0084022830105c60cbc8f4829d00f608dc14480490d2a180c126801b003b4894488893e8037077403885e7008e0084022830105c60cbc8f486870d020a7403d828900921a543018363003a006c8fa91f1069e060c8f9893e80f70d8c492404986c624940108047009201ec9d2894480f722d42018d21046e0a24010833900f647a414e807d0c3a0a1c2b6883d0f5a1ca43c0831d0df6063412a456d804247a43408301027a269c322407b85120ce46908009003e01fc0fe856d107a01ec03ed557128901ee010813d049a01f403d807f010218fc30e82870c8a25cc2c789e113b255d4455456d85121ca476586f688070a240108047009217e49d2946e86c7213401040398f0a21bc37d402186c623dc0ee8009008a011c20185cd236600e42b68649004223c447585fd0c4623bc3588f630d4a3f722b6c047009215bc9fc856c804300e400f807f00120d8c2e691b303fe199c010403986c617348d98039003e012403f80810b8e172ca8b85e32a5d199e83b82651ff119261b185cd2366100c01c88ab0c4627a42c889d88c47173497e83628043173400d807b0012008406c8f07003e01fc00483630b9a46cc0ff801b00f6008406c88f7008a011c7778ee91db6097c16182c11dee3c0c1b98efc8b9b0d8c1af889089134bf465d44038072252a1b1c24d007227d40108999080621bc416898d049a0024479836322f5100e126803913ea07744ff88f700871a648414021849a00e401089f50086093400488f306c7) (ReplayFast.packedGroup 6 0x8bc17441ad835a5ab23b5c29f23a50a2e12480e30422098c145876b2a11232617282a903f9231e01d80e7231d13760a884dd23be01f2461c525219d23062f385ed2b8922f628692ba916f15343518688913f0bbc44f47778d424382060c34511d9003e10c925e801b082c3bb8743018200340079378818f109406348b386a24cfa457c37b044a0b92453c23d06aa09fa452c6bd0b561a8c37148a187be10dca6e48978526188c4394889867a2f82439c6a1245a1eac372482fa83218444174861868e0d2c5f0482f8d7a16b490283732459207630f8b7690071fa43cb869f02460b1c9ee84968fff055c3984787823a0bbc173477f899e571a3b0c6110cb51d7614388d68e574354a3b467387da11c22bfc57f223100e630483430a3600e486142cb816a1f4c3c29327082507ae30986a7183a272c59c82350662350c0f5878721862a740e994f10ae20fa42de8257836a06cc04741eb9672184cb4e8c1d0662141c6d581231a8602d40cf40658c1a1e143e980b52205018e143955280c302ec05e802b264100160f5800500ca0cbc12b834512a2018430588b280c30c3447a8699000600040308063007600fc01e928710da21c43cd87650596067417c87a30eba05ca2ecc71b0d3e1ffa2afc5fd26ae5ab212bc1eb00ca0cbc01d803f04ae262c45e895b0c16157a12bc03b007e01042ec86730c124b0437d886f0fa61e1420989d5083211142ef8257119223042da860f22cd19ce01d803f007a25c440e88d48bb3176401d803f139e25c44f888d5046a17fc3fd916304ad176601d803f0082182437d886f0fa61e1420c85df04ae231c3fd88ce8abf08d42ec86fa80cb0cbc01d803f007a0d2c1a386730abe113cb4e92830bf21cac03282351006095a032c95b12c625ac03289668abf0cbc380803b007e01044d18979118624044af91050c1a08d4405855f218626a43c387d50ff6104c87789b3088a1dfc4c84673807e01043b0895b11f222dc34f867322091d86417869f0ce61d844e2482f807600fc01e88fd115e207611a90c310071e1c0cfc765033d1ffe23a958e80cb01949f487fb807601044f2477f8b6a459a379ce8b1da212947634673807e00f44ec45d990e6095a2aed5f7059101962fd855c80bf1a6c9e2400583d619cc4a88065000a250c1c189371252017c49844598b1e15da219c4e108650e0e27086f309c21afc35186e50dc216ec490406583d60e0c4e4845900ca27e222cd625114d01964dc867313ee116434b852d00c201944c386090a2a48fc8d4886f10ce13743e990b30ff627548cd88030a5111663f6886d2c22261a1c1c1eb0ce627dc4c389b900bf1a5c41787ed070500160f586730efe181402f89f70d2a270c40f87f1000a20bc4dc40058c0a19cc4fb89c3103e1fc43ea88170fea1a54296803b008226e428a8419082627542ec800488671afca05405f8efe07ac40e88610c0a270c40f87d5101621b43f888170fea1a54296803b008210cc20c841313aa1764002899d25ee1674480400580be01840328063008200f48d4849909ba19ac3ff87c9000a11642c885768867141c28a899d09c21afc89a940b08661512430c6950c0a270c40f87f1126220be020803d0a2a398240ec67312a11dfe0db88968ce719cc4c3867324aa275c28e93d9122e234488789b88ce71a8401e851d236a4a0c9ec844f2d3a1c1c2fc832f068e1cac339895b11fa26043bf89848e5700fc01e88af119222dc34e829f103a157a339c03d0e5619cc48f89f313ba1dfe2c8829f11b91cae30f86ef0a9200fc339823521861e0c3bf880b21e220bc1f9872b0abe1574489472b9216265414f95892b31157601f80410b221572339c8f912ce443c4af41eb807e26ec4f58861139a14740f589e70d42260c3839283065e2744466872b135d07ae4c188a113da07ac4f186190d5e26ec4f58861139a1474020928313a2222433984c5281107ae4dd89eb10c2273428e803f008200f43088703135e4a0c09e8517210a3d7c7ec88a5288207aa430c8610a1a26ba430c983114227b44fa89e713f6265c357852d137627ac020803b007e26bc4f487ef0fe2479c3e98861265e104c8ec89d1088a11342c786a70c2643644f1948721e927ee01d8041088e552c899841293eb26ec4f5803b008227d43b189c5065e50644f1844d08261f44405832f137627ac01f89af265e44344e849f5937627ac01d803f0082479c3e98413088a113422389e3132e18443178655135e16d499789d0938b00ec01e819e914327144f386bb2c2622824e2c9bb13d646d44e689830a2227144d789e9808200f42d38048938b26ec4f591b5139a14444e2832f007e01043f69105119927164dd89eb236a27344fa89e713d2278c308862d221a1c148be89d1135e19d44c189c510ba4a3c4cb49f5937627ac8da89cd0d421aec382910d130621742f189d1132e45f44d7928f138927a64dd89eb236a2734020803d13d227442b38507130626bc2ff844d0b4e5684946804893d326ec4f591b5139a00ec020868f2796166440f880b23ce1f5441f885f2afe28b44cb89c5219a141c4c189e5889a104a2afc03f00821a742af49df8592276e908825693b31fb43cd959f0ce20b224eac03b0082559a4ddc9af130618244dd803b007e010434b85190dfa21bc3e987850832177c12b88cc9387)) (q (ReplayFast.packedGroup 6 0x3f348148f4b20ca1d34835456baae213e41df84c321fd00162aa95d926b61b2428380050ad60f0e42783c28ad7115c2b587410f3a3c8a3a0c10502063d922b5c7410f3a15ac803906320463fb48308f7d0422054c02783cb24b115ae2b582130e9a054c7f790691efe013c1e492588f3b3d143eb8f2f04962b4a2b5cffb1d46092c2b5474d87a2084c0a982fb0f4e527c46c939300a23b7a3a0cfb11f7a3c8c7e28fc91ed2013c106815307a2496222bc92308ae3f147e48e951f8e522477344579e86115c47d8e8088af15ac1608f451e8e115c76c456ba04a409c7ca8efb0846102c3a042b18da6247c013802505625a7ca134473862e11cc5418aa10a422a72239c74d0a4a148c53c446188c20ddca0c4461a83218442278375245a1afc32e853d21fe15aa18bc611283218bc18b83770cad0c5e3088473098a0da41648065089e141ca0c832f0b1e1704369879d088a118445f8605126a24ec34d91970722268440b93eb0ce20c5a49dd695178924d62c7836905920194227850728320cbc4918ae912631a7414f8605232e0e4440b93eb062f43c42ef8316917f0da42a382c90de201942278507105e1a8440f829f12461a7445f8b13011e139c5868b0f08ea1ae439c8802903f5a545e047d786d63a023cec611283218bc1bb865a8e7b00cc01a82b08743023404484ee86d30da42da83a100890da639e8aef05920194227850728320cbcb4a879d0a3a02d41b48c2f1be637049ea81230f621ebc3d987d30fda1d94877819d8e3606746c695f11bb50da6227851d0d42506435d91f50c5a4fc442e836706d21b94b5787608f3b54046ac473d905e01941648aef0f3a5a546dc873d180d1e761648aef00ca113c2839419065e5a54417851d0f3a30a46f693d5024635443d887af0f6602d43e987ed0eca43bc38d819d1b1257c46eb479dad2a01941648aef0e7a2f2a2b5c65d0cae18bcb4243a18c221a841d090d9089e1474b4a8fa103de02340428089060e24f427786bf24590e86227851d2d2a1844a0c856b228a57641d086e907ca0dcc32e456b8ad60dcc87986e9006a543a2b5c65d0cae0f94317839908d200d404281e684eb09d421a85f68abb0d1c624406580ca0b241a8855d16ce24d44988a468abb20bc1a7806505920d442ae856b0b1e113c2839419065e5a54308851d0f3a24dc5768ae5140e18c414a965b0b36034c573479d8b1e1e744b48bc08f3b163c8cb881f0faa0e4405a910f08261f5c5a9456b8b6a29344a3891e8abb113c2839419065e5a5430891eb15722d4c14f869f02462d8c8878b6d008a24ec92b42c9889e141ca0c8347065e5a545718bbf18921a7c09182c9188a443c627804524ae074c1c691050fda1e6c2ae42c9a8320d1c6249695177e2b8c2da8c4f221e3112032c34f23ea50641a38c59069e47d4227850728320cbcb4a86110d422bdc5ea8c8f02460a7c34f894312a232cc86c856b071a074c164879d00ca31b24a8d10f18d9250e2c785b511ba32ca49dc38d03a601943ce82c8926f0d4455c4931923e4c02494c62f287d248643f872d21c5247e0d981b51349245e1a3884692270aa40f4490b837606e448589a509d2150c32f490b837606e449e89a508c6508a480c47b2bf90c6e11b8351063523f61ff899e90d314e443486fa8c771aec31d48f9871a0e442b88df2849b37cc2c782431a0e2cfc11a829f0662181c0ec931b049a2372366c5912635127e359913d10364c442bb849f0d9905d61578175064d0d261ab83488d9f4b44299455b8d1e202c40d855b0d9e074c17782e490e72d2c9df8b1a908f21cc1bd46a98d7a479c3c5931b25ce1aa411082230dc51aa60f881fd10320d3ca1944798e0e1c2433d933a84870d1c42396310ace11e4159918b0e0e437c384867b0d420d542f482430d52323c47e88f911a22e3a47ecb1b16962d045a7851702460e442cc8f5d27ca3d4247cc33d11a235646b1897b1acd211e8c58847191d23d61198cb6908f462c1a3884711ea44346ac48f588f2048c423851d0566462c1a388f5247237cc70494190d421c147028b410bd2113405a833d0d5239fc07c8f3a91eb211c8c588f50d4e0d1c33d8d09155123d68c58cb3068e46548c58cbf0a0e11e434f81230a3a169c30988f510220064226853a91eb1fb4b21866b092d211e2aa84790566462c01483470246211c58d88f50cf61a04156810d1e4123d66848a74902b27f440a93c4908f0e4423c910f0aaa462c1a388f5232a19ec42348f5a316147459f847902460acc01483471696113447e86a111ea1a0415690d1021a07b479c8f4f1e4a03e415e8e831e6a062c78d80fd02fa0b3a47ad18b068e211e6848a1a88f3462c23c884712765a54559484788f20d1c8c58c3d232a19ec6848a3e88f3462c23c8847205a309a423c47923164f6428e8ca888f323e44808509089a14b431f8347221a462c4238ae1185e02d41c8869b08261f4440587ed2b0e017c23c8c41186e307435086bd048e4344233907e908f23e44808347221a462c97288f503a62bdc284844d016a211c5d98391265e4fa42094847889a17fc30e88469203462c647484784660a1c423825291fb2cbc5a08b4b24862d3a47cd18b17ea24ec53a48f5868e121499e48ed9d6203e482848d58a125aea468c0b50246145c74248cf9f0a102c74548cd8452) (q (ReplayFast.packedGroup 6 0x15ac1a98a29258e048c52343539e2a40647c58f6104c6040c0a68352862f0d3c2f1910d230206f4077815d287e0c5c2d58fd48653033c1a784590d421c142f48005065218142cd460789461372302c5e9069e0ca49a68ae3069e06dc2f4832906f6178c2f392a10b5615ac0da80530c4610e488083e3295614122d5c5ab265234022d5c07b199a112c663459b819e2824067910d1466297452c910f14c1033e35087070a3a033a239ca0714622934523910f1485113e7c98fa70c823eba067c34f06f61164350934d0e0a178c2f485e7000a11cc141827b02ba03bc16780d3019e068c85c8505120612040fd83c50b360c4456d8f930622001423385ab089e3e922d5cfa7089a48a4572459b869e1a84382847302ba0dec07782cf01a6068c886944d000a119c785934d200a166c7548f3b030a3e622cdc459269a3ac482388f70b13102c5724473869e1a8438285e32a2e11cc802834f0d424d3422c87050bc6545c1fb847311ed161e04388d30a0915ae21f8443098303f4b1f4473866e0fda230c0d302b911661a7910d08b207bc183876c88b344341a7830106f608940f4803103964eac17344578de2317c6498aeb046a20c2227cca118e60e9464844279e1e22d476742838bd2178c14143f7926e2bda1e1c041007e00ec74b4373995231341a88b6a86d344345728beb199a235c6a24317862e0d9e1648a40862f2d4c55c81d916d90b261a88a568563080c47f86bd0b661d3c2c341dd846a0cc40ec88552636077446e41df867a3f0a024c04910f21eb40ef93d515c9077e024887d03be0a745728c4523ce0014350834724c61c148868c6716c6178c63186a90d9a31920efcae503be0acc1588c51068e1c841ab8a6c85630124158887d23ce1b346228347221a318a158c00519a20d1c15886810eee29ba158d10d1aa642cc350833d06cd077e00281df0562319a0efc6bd0d42184c2d581de8563180435e804910fa0acc35082b1199e090c1a386190e0a1c842f18355170e0a1c119877085631af4024887d0f16479c85982b30d4207641b3931b065e163c382922d0bc60c1c2c481ef03e220646228b6306aa3f3a024c049056221dc6364065839615c2024c2b100ca0014164829f06624f5487880491a92180418b916b1a8d0c5e15986a10d7a18d493083171a890d9e3039260862f1af41b34049a7aa43c400286a100925ab48a4916b0cd61ab418b850d10050c5e69582471a6101269ea87af0f361fb46998331053e1a842868123058e1e4438d82ef03a6076469e8d530d7e184c02442c985620194159800505920c5c1a3872106ae290a18bccd12d5a332c8b5824718a10b26666834712fe25bc0be8a6a85631a841588d1f05924b7c69c8317199a0d1c38285e7098229aa18bc2b11a3e019416492df1a721afc37780051a92186c30086a1053e0cc411a93d50f621ebc87888290f3649846a2854d277a4a6c6968d47058e1ad440e958d05de109c22c922c8593353c35d961314d50ac662d80650566001423382b10592001418b8d630d76584c53740498dca15c4262838d00910c5e18b8c6c86cf16acb4c43178896186c8898b630c024f543d8882d22810ac600282b1062e090c6688cd7089629641af906c862f0014164c5250e2a319a158ccc7068e1c841ab8a6680cb2c440028b1500ca2c2c1588b1b0a4a1c52158c6bb2c26282a032c06510ee2c6a032d6ad22d62c3c1238b12800b0c5ca0c832f00ca0b241b480052d2a2f041588ae4862f2454002836900ca5064b4a882f0d420c5c1b983670dd21b942c786ad0d761afc1e18bc9179a2f1c30f8523089e1c5a1b9c317000a0da40329695105e47d41b986e907862f342c7845687875a545ea4373a3ea0f0c18b83690c0a24542a382c900ca506419796950c2220bc1b98bcd1792118432b862f17aa08d45e1852507ed11862c791f5062e0da4032969517aa115e8b5844fad2a21f48f3919717890f0e18b969515990c5e00283690a8e0b243788065089e141ca0c832f0c221a8414f869d05620c5c1e1845706ce1ba4372858f0d5a465c4988817088a43c439c8767109211d4560445786d20c5c1c88065000a155422b86e927ca419a22bc37528310f0ea0c80050d421afc196c3750dc90c5ea0c832f00ca0b241b4800515d20ac614f892327aa163c3d887af0dd2479c3cd82ef0e15001623083692d2a163c4178065062e0b2400282b1103e08d4262844f0a0e5064197832d17ee22444d087b12bdd0cb628383f3078630248cb93e906590f0e1f98607046a1bc4ac588170f9a465c8779482856311842c786112d2a113c1b483170a8e0b242838ad115a6181456a9197112a205c5018ab6800b0f0c230858f06d201941648005089e141ca0c832f0c220ac21e1c3c30f6220bc03282c906d20c5c230858f12462b948f386f10c0a465c58e8abf164e0fcc11b958c878711842c7836900ca0b244918005062e113c2839419065e1844424851d05622aec55e8ac30b362afa158c9230ece0d6c2228a0b1262283a002c4612d2a5064308844f062e0d1c350837702d2517c32d85eb0562051c350882f28321844b4a844f068e01941648369062e11841bb853f02d24d34a2f865b0bd60ac40de80df01de1d9c8fa86d30aaa4f9c2df85c10b1e0dd4aec935b0c7e1b24101856b0786001422b849d08e6) (ReplayFast.packedGroup 6 0x124192910d15de1bbc3788243033d017e0ce81230d421c1c28e8049064a443457783910d3a0bcc06787050bca141c0028249024e151c35686bd07162cc4599855900bd09260ce81230d421c1c28e8049064a44345778391013e1a742a382f30e0a17942838243033e0ccc03886ad0d760e2c59c419f95fe2c2494786bb10ba2bea0cec1230d421c1c28e8049064a4434577839105e61c142f286bf024f4344086c10d1ea9027e02486a10e0e14745764071a1a2043479c40498d421c1c28e80cf221a049c04f80710092067415d82e0833b00140678127013e01c435087070a3a012415d80b5067a443c1a98cec80e30bcc5e0819d013e049c35087070a3a0bcc382910d000a02d40cf8071066e0924613968b065509263508005221a0bcc383851d024e027c0ce80b50e0a067c038833706a501c65f28bdd17b2444c35d844d07222d54868885d050e119c038419f816a14742fc850706222f745ec844d0722104c476819f0fa20924405932e862302d4886833706220e44a418353889a23b2195c8ed089a28e2188ceb1297a5134823419d85e600145e7409f800a027c1868dfa813f1a8438287070a3a027c142819d0622049c179828706562d6c8878b9a833b0d540ce837a8657027c1438311061a0bcc067844d0e420d541ab80b511da0cf450e4311813e0c3435087070a3a0bcc067800500922fbc1438b5706aa1c8204fc30d0d421c1c28e82f3019e027c024872106ae28d2078c6bd2459027e12181270d421c1c17987050bf217a4886800501e2027c5e280b5061a141c1c88dfb033f186422693db082503c609386a10e0e147417980cf0e0a17a42f385e3221a001404f94831212308c1c880b501e21f44405919700be163c61086bd12de434491694bd1d660db474f40f1816a2424283915108262fe4222896f087250fca5e85831d3e03c4759409f83b20cf405a832b297a3a74917809e824f049c88680cf05e60c343908357149906762f485e306aa45dc54d815d05ba03348a191730c45049e350870705e6033c283910d000a06746158d0b024e354c6dd93d5016a048c0cf87b2833b1a84383851d05e6033c8868705033a18641e1831100924434202874706a510162fc910d066208d49bf905111da1014aee904686232fb45ef831106a50f0e35087070a3a0bcc88683c317da113460f43c3888a1a84383851d019e4434024844d089233fc6c0829f20de2934ac98bae833b1a84383851d05e6033c8868bcb009210840ce844d1be6444c5d7419d8d421c1c28e82f3019e1c142f28507221a001402484210786444c6878c8f1be60cc49ea80b502461ec43d787b30fa61fb43b291510339108606786a10e0e147402482f30e0a1794886828708421d1c6758d0f016a048c35d810d1e59108606786a10e0e1474024829f20dd0f0e5be8b9d17660cc409186bb10ba04342338f3a86a702d4476432ba75a0cac0f68681055e0d4c9ad93e2871711d4ac78e6086d304340b1812f0d7a5afa1a9c33d03b24d347c7432585e6033c0248ad085e70c0435087050bca4434383800505e60d4c173832525f21ba451082290b8e00c472743538d020aa4510922c864b0bcca1c840302ca00c435f81e9011a14fc27742f386024f44171840325e5033e35087050bca1164067830127a20b8c20186e485c33aac674429395e232b4644910f18cd077e2248b1e819f1a84383851d019d049e577833d1855033e0678459269a443400281df024e0a4c56d831105e60d4c19b8ae505c20c948d742e1a21a2b9419282e120fd0d4e7ee90a11dae093c5728325889a2bb2179c0cf024e00141794311866e2bba149c127019e001414982f3a7460faca104293824e417c9a68eb108b23f0c067910d20a20a4c82382e1abb25082149c40b0aae318a093c0cf0d421c142f1910d000a08b409385c70d7a569c48e41278b1e077c18680cf050a11649a6910d000a022c1e382b107de0fb41f183e904b20f0c18886bf0daa45cc09390211f8641447589047209a415c10980e9081601441bf81570e660da494282e10e860bcc26388b50842115a093c1df0d421c142f38293024e068c21e83251eb241fc846909b213e3c3c2478f16864b001456d8325089a11246394325866e2b92188c34f019e01e41bc884685270c4422c934d05263a447d18fa7049e1622149cfc306223e420efc0cf069e1a8438285e90bce077c141829328660c943408687055e225c2b583e307d20e2c1a9456ba8661b848ff8353a85e00da149c0cf06f2033c1a781df05260a443508705050611649a685e7221a001442386bd06a61ba490c867322e615acac985aa8ad73b3c7ea90512062093c15e8ace86a719fc36486d326b624641f5917307c25acc2c385ab1f0a3d6485090310653040ca3f41df8d420d3c22c87050bd244340ef83250d020ca403b8307122d0ca600280cf062f03ec14d41df977e2b8c62781d903bd0ac6043808d0535033e22c86a10e0a178c1a785e90bce1c1c002837b060e0c2406780fd0a8219cca7181bd08ce01e41f583df07ca118437094ab07160ac434081d112da1412067c0cf08b21a849a687050bc6179c0028329062e06dc0d1856b02fa2b8c2d592a0862f1a84383851d0d421c141a780050bc6545c22c837b0612033c1948317048617940a381270bce06f4077815d1462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc920f5c6a10092017c0ee8459007e052c091834b000a147438192830bca179c1248d3b10ca0db40b694fb0571052e01f845903ba048c02f8049069600140a58b0f0a2e05c6350851d2a3a1c0c941839f0bca2bbc1248dcc829700fc0a5925515dd052e07886b703ba116414f86f102461a7c0a58ae482df074401b414b8a8e145c1c8838a81e300fc22c829f0de20774091869f05260cb402f80f116722c6c23a85ff0a2e4954577854707220e2c24c86ad0fde48b48f391ce81e300fc22c81dd05260cb4024834b065e00140a580f124aa00a435081230492356428b851d1ebd03c623a829f02461a7c88788dd0ab2163c0788d5e8297077422c805f00920d2c0a5403f88b2077402f80490696157401f8b39029707ac202403f8aba11640ee8293065a012419786a108ae00fc0b78df90d72052a0b7c6bd114a0934916414b88ea0a7c37881230d3e15242ac87391be61e5c3f4861325061e4428381d31a9e23e424c403f88ae08d40ee84750aba116414f86f102461a7c196805f00920cbc28684c706261fbc3f487f30fa643c43f387a1063a0b1c3c882a102da05c40b7803f03ae160c39c966f0a92152c39187a3029619fc35e90c91b2643bc6af414b8d421b24372927709de052c17c4583865a017c35086ad0dca49dc2b4c16909dd115e0ee84750aba116414f86f102461a7c1968b3f0a1a131c18987e915ca15a435686b9245a2d1c2c788a508ae2bba2b4c7391ac2152457788a5168d157622c81dd02461a7c149855d0ad615a4576456b8a1a5ab498183128ad30a4c2ae86010d6e077423a84590d3e0cb4024832f0d4215a435e88a506a6327a2b4c6a100920cbc14981dd08b2157465086b708ea0a7c37881230d3e15242ac87390f2e327c3c886132506074c2838571071a0e2a2aec05f192215a42ae845903ba048c149805f00920cbc35082352506141c3098c5f05971134165876326a915a602f8aea8abb017c5758459053e07740918293065a017c024832f0aba23742c78591245a1af464a455d80be324a2acc547053e1bc435c95550d990d4e14f86f106a5116622c8049069606dc5184459852601241a5805f03ba2f545e08517179211345e38421898e5ab4291846c86d3131cb5685232d7107760ee804906962f120eec1dd15d109269ad836883bb07741244415a6361b342c780f118a107761968293082a01240ee86bd046a07641978c870d9a208462e8789218507762fd86a1245a163c0ee44158526017c0248347065e1a842108ce715fa33cc67592830a0e184c30c86010a3a332467480b5089a5ab443e87d3105a0b2c2ef84148843323c1498ae900be012419786a10842320c28e92831909108611a8c851902317430996ad0a221082149c005191201241a5800505262f3a22bc51713410a4e00282930d3e115c14f86f1065a017c65f8c97195a1adc23a9283114a32d428e854919460fde1fb88368787048c34f829f0de211d435b83c310050a4e00285550525115e0248347000a314a21ec51d249d108622682cb10f910166ed910f1a85049e31e812686a7151c1a943f78fe21c6a1e1ce2d0e710db609181d91e4d0d4e39c9260865b0dd4024432b87ee2b8a192c7030bce13f2188c29f17a90bce119844d196d0aee35a86b719290a8e14f8c4c83bf11340ef419f86a231b2086c56527cd019630c931e80bf067c0db804906ea067cb12805f191e1afc916858f0546017c024834b068e1a8408694ff164a30140ee80651b59077614f81dc821b1afc35086e509ce48b493b819f021a017c024834b000a0aec5948c0b136e02d49a681b5011e16f4114956b1b750aee35f86a10dca1314916810d0b1e4f5c422872d089a144429d42a380be09262ae804880cb184c032419f80be291a086c05f18b9033e1a88b6680e3509c0d880ef011d017e086804906962f04086807100be1afc024834b000a1a8406790d1033e0e4412480b5217652f47624249872214b423388830a5a119c1c88e3110c22ff405a86f1046a111c1518ebf0dee185405d870128b5067e086804906962f2a086c6bf019e0ae402f824900e201241a586a10246043405a844d05761b949ad819e857702d4a5a819e857301241a581ef27ce0c1c916410d8d4201241a586bf00be043406792a518c5092600280cf0525067e74480f91eb101c635f804906960d1c350819f04922f740388eaa84931afc02486a10491067e35f80490d42067c124c4e10659067e024834b04922fac28b805f033e180411a86f10d7e0cbc00286a1019e307c2a3869b072238c49de829d0572091c85d8c2102da58bc9e242b997d62fe4b02861b2bad092602482490bce1c0489a424980be09248878c60849301241a58347193e019623d86bf0d4215a403288b6833f017c35f804906960d1c00286a11846352488780711bdd067602b8223011d049e0699268821b4d6ca5a86e480bf017c09180cf0d7e2bbc024834b0d42434457283911c620432067c6bf00920d2c1a386a100e31534309856900e1027e96c879080e34ef4032c73d2a6a0e64032405f80920d2c566404980920bcc566805f00922ba202fc09f221a0124577869d0d421c1c28e832505e6033c38285e50a0e00141c88123033a049c02f86710cda12643f787e923ce42cc99782b900e21aec57b914915e1049e35087070a3a) (ReplayFast.packedGroup 6 0xdc497e89090b9a0dc438e867f0e3e17b447c4117822e52f431f8921255e1f5ca8889090b9a14fc3a74921822e242492685ed01ea05a491581bd0a7e1402208c411234e460a48ed2fd09d92426b5489088fcf03940758ef88e9f21544238189089d045e08b891d0c7e0a6e1ae874f0fce0a6a48ec11709da18fc95787d72a2214fc48bc86110aa064c4234591879e231a13ac59115dd029613a80a4922b039c07490128e43039c3904909836e13b208bc1170602493435d8117027a1b8c48483ef05ce1a1c2f688f90ad1244e109820d1f65072620f81c892130dac97e48f7800a0d3208bd2fd06e2045a472c51b0a3229a208bd2fd11ee49342f585e310ee1aec0d2816928be24241f786d90ad2045c29f835906d606eca8e8183127200b4a9a8a2111c9242647b924d0bda4bf435d836f0dc619e40d2935911f314fc27e48f791f214fc47b48fb9f563d7c0c28ed291f320bc47bd24d0bda1402472c4090716282a46ec94d05d5236607480eb01ca39d246bc64120fd07360e681fc917f06140c38eb0915f3c740c88e8e912f3e347b786411f09225632090768f3f3cc43cf85591ff922468098ff320623e144458f0e801b038c006488b81c62082441c30105c9219682c8fab03163b4a430cea11dae190476748559e663d8c3208f58908f427480b86412159211680b8f330922403a3b7c76f203520c631f854f0a9a4dcc72c482f800a147a411c8a522310b4616892989043053c006481f940e0a1c50f481990320b9a24cd43302ea126240cc91305c5205e4a682e690171a3493f474f811a1d3a401c2a905d11f9e043808309e51dc6020803b0ee11f5e1f785cb0e9f022427942118e9e08447da82151ffd1f460b5830a8f2f0ccc1a08c568def1e5c37b85fd233a1bea137c693109609ba3d9c5990b2a3542347c5470a9238022fdc5fb0d1e4ff4a0247b1994e112c63e47af8c7e59d42cc8c288f3f3cc47fe82c11f6d1e762fe86012b591e262fe940d0f111e5e703955d1bfd1e2634c8a808f0700f4020803b1d051db60f3938b0ed9077e0ef8ae48eff18fcb02844b17cd082e103820304151dde1e096b48e9f08443a747718ee23a7a1fac3f5154a165455143f58b320fd23b9c5cb0b8608a4ae84749809a1d22108c2190422085c3b18fbe8ee33b0c3208ebe8e9f1d8c3a7476d8aa61a223b1c207286e082a3a7c21304363ee23a6c57517991d26028804f1ed91d1e02b821f011d1d06a3b936d1d191cf607480e11e1d1bde37b8ca48e73391c344472380ae023a390c0e101d23bd238bc22504560b8a385cef9293640420f0c1e105d11bde2ca961a8dab0fbc27a46b58c6e569a053c23f014e09f21eec05907ba023a354c1071ccd16462cc859116851a7602893648cd7041c4da401380262ee2330d1eb052a0572302c1692705180e17e88ae8b8f155c6ed459b8846526c3a4847c8417166c2e3821904163f9a2e3c59b1fbe083c7ff459b841a086c10b8fe28b133fa410590008b07086cadc456593320fbc94e43ab894a512c22083aa8abb2f6c60e835116b115660a692ab0a9751ec17a4499a5d200da22cc6a70c2654f492b400d84c2003222bc4290ee510361e5841f0ee5102622b840d1da61024762440d881610348424457a0fe3b3c207909c882b3be421190108823460c212841f1e190f0e10982171f750e2e472836da45223da1a9c9771d410cb634684cb2d550c962e183e3225654da170c3e508e10b2e29286250c120ce411a84f10df619a4445886e858f208c01b42b99242552a150c6a312e90a4e2ff882d0fa61044b198642849b059c07e8602849308d433041eb827a57e20eec60b1a450026029800883930f2ca3841718392079a0a5c10707ae49b42d384dc8153028c054827e8003013414080c300021c9a078c565224501ee9da814280bf1c6c94a92e280931a443bf403f853e048c3cf8790800b0cb400286bb0d421b9493b805f0ad246d4002c049068e0cbc350829303ba116434f8123007e01ec0028b0919ae180488780b50a2e343c30992830a3a341c189844d268500160ee803f00920d1c0028517188900160028049068e0d2c196829303ba116401f80f102961f4462281230a3a4a0ca8e839f0d421c0c2f282491ea205c48a8839111a23374a5e959882971a8428e87030bca4a0c12481231016052c28b8171269a23420a5caf9082a333a078c29303ba116434f812300f615ac3778475007e0cb4024834705c2229462880f1054655da078c03f00920d1c196829303ba116434f812300f615ac17088a518a21524309854d199a145c58086b70dde0d2c3c187d1238e45445bd8cdb23860a8c11d838b071a54ba03dc049068e00fc02f8aff08b207740918293000a332c88780b519ee1534309928301e208c41198b79199614748e1846700f63d640308ece81e300fc02f8049068e2bfc0ee84591996443c67b92830c26145c0918293065e1a8428e82cb19e900fe22c81dd02460a4c02f8049065e0a7c0a58601046a00fc2838517250603c469d81d910ca1e440c689da81e30a4c078814b0d6e077423a86a1007e141c38185e72506145c30084590d3e012419784fd0cfe0d4c631403f8d4201241a5832d03ba116407881eb054219fc126803e85431b949ad83c283d7077422c803f029607ac887851d25065b1a126c6a10a3a)) (q (ReplayFast.packedGroup 6 0x59723c9c60b0f251e6e305829f0f2708d420d46fd8c5e110a2dac3ef07d619721dccd131876099c5dd4105800a0412122c5f10e6a42e2082c1050d0a19dc12286bf0d4a0ee4b314245869a0c0408286850cee1afcb31946705d20914371453ba356220224bc05300b210ea082c37702090c0e28992e285a31a6460241f98606023a0a3c52518f1041608280050a3e583a082c0050a76147c24b84e50d7e14ec0fc82d1068a100c27386d90dbe4f9c002851f0d7e11ecaff9305028e533c0824497a52644d21b0c2631cb90a3628c933311e22bba0fcc3610d7e14ec201800509ca147c47b830105a207e42da8c832bb20acc364849d0a26405c8428f5f206a085c0a982fb0f461f0c3a8897f096242ac3cd909283f3139435f853b11ee0b44aec813d06021b8c2d6858f000a147c1b0815f065e16d40fc94b3092e43343778c610d2e1824a4886fd15de36046f6886f046a57320fcc6bf027a0c04371858f0566100c27384e50d9212749bb850d108a42147af903510de219c10b815305f620a485987a30f4e1f0c3ba8793104e314443a81f9051a3fd406f819c904f466c420879b8a4a11f22dac6bf027a0c04371800512aa247c52a4497999a524467f4417a18a22ca1b0c6bf0a76100c00284e709ca0cbc2628dfd121e0d14482851f06c2197422280f905a2576424b8b2f182234dc6e0860b25da02d40ec886f0fa61e146d98416892f125c58d8ae115de37840b688e8892f1a5c999886f10da1f4c3f6879b092e30bc5fa8391016a104a24bc8d1092e3562168c6a30c1e0b44a1a895086c300146fe8361165e304497691e313090d862da858f124601cc48f894706c2209a4c2c58f0b6a4c6c6e044978246076424b86710f2124166fe86bf0806374c621930916a2147c6b4890511a203e4b5e490f800a37f435f853b09ce1394197890f11ee04f418086e30b6a147c4c28b2f1b6e34dc6e088f110de1f4c87790cd1ae9261635f813d06021b8c197892300e6247c52b4963805a4e5a4a3cbf5292230ba491c5b50b82163c4d289e12922263a487c005198924166b48dd32bb23734705486ba69a3b4a29dc86b000a057c19784c5120a533c6fd8c8919464ddc438872d0a6e14ec292844514a22bc463c81dd2b262dba482c15f000a32f2435c15f197d209e58d949115dd0d8653a836115510b4602286a3104e0b44959427184e221aa37bc94712c6112c694415f86ee057a350c5fd229e54822c2c5fd29aa54821cdc6a109ed09d630c86171559057e0af839b0c7e161472c83eb120a15342a78553000a0d2c0f68e7127f609d21cdc39b02be19f42c291db0a9a153c33b8507065e131473889850ded161631f815f2a0a19dc2f2854f124616141f793c9121e023c33e8685000a2644a3388cd07720d324c8c63f02be541433b85e50a9e264449148a9a58e244c80088a9133b0b047dd49978bce42e24a3c44d12c5244e6ea825f04c63bc2213cf59084e395c7c248a9a002244c3cfd0011ede156479943539e9a3af40c28f9e83d70d4c799415f873622a43cf83ef0c7e53f4ac1808902be172c362851f128e11ec37f870103d615c24cac40101b10ea61bf83c9075107ae9de81eb2531264600296628f3f22a43cf83eb0c7e5184238498b918242e23cfc8a928c2262c4c188610f3e056442a81a113111e7e1cd8897009a1274430851f29260dd404683c707ce0d2c108925703de4d6c42a814d10861d5c3a888c727521e7a4c5c8a9126d260e9158982931306142274987a68248ac0d8498586ea1b8a4c1c0b9014242e2454c82f0735228e454940311452606522852514ad0e6e1cd8e0f299e39b24afc0f5222124ee7ed82c11ec10e6e1cd893b126f5184888439b8736260436c84e71276051a1cdc9810db200144af84e70d7e139449d849d299e06f407a80ef080623ec23d839b081225fc7699017126e3c4a4c0c95f108e0014a67497f9ebe210c7c4411b8356046a26ac6b109a925ee4c490ba86230c4462c40c781ca031a031c60100c525e62fe965e8937012c24d44d1842613424bbc14d275d25d60b08e5492e3184463f496b8cfe100a23bc05313610fe61fc8476816317fc05847b58d221ed2007c0eb001d076e10981da92cf185c93e42b5827a0ad24b1cd870892353a44ac89520d90e6e1cd950f260a52fa4afc63f219a119a4adc41d0e5524ee49d912892a31a8c2de86e2928f4ac4a4384c2928703f4237493d80b212bc4cf49359ec224d481b493ba19a44d42f3847b127624f43818675034205a48a584c2927b18fc2338169296253f4423493ba26a179ca8e95ff08f61a9435f969d133e0d3249cc8df19491cae7698f5f1e263e2439588428ec70f841df42118ec6084249bc7530eae1cec3a295e5050e22d246bd08911ae403a130c2611d351b4e1f786d309e524d61608fda820b3d7c81a90171f123eac7ec8105058226d2498d09f27324062006cf8b1ec23c5480c8ff7029a0032484c8e514e6145c54848f39ec2064c76a45a587b216923d9c8f3198505963d9816484f7178c2f4827a8faf400c82d8641209d0a6e079927882cb4a046aa41178c7e242414d8909022e059431f92af0fae51a472c84ed0a7e541c201867f09fd248e1f795370b8524864238861031a113a484d24d0bd61aec201811691f303f42a193528e9f10445224117822e) (ReplayFast.packedGroup 6 0xb44151849706ca18ec8d98ca5003236c46d78a810c2e0edc436449799460b44540886d06be5aa48d98ca5092e00641db8dae892f187430b8bb088ff1bb43788d04876f1a4c2ca849f19210dce0be837286370d4418d43898d021b921b9c357068e0c9c33d919482330464184c35706110db61a7830982fa125a0fdd0571ef6128c82e4119935e04620b8c2951c3a16b433088a10cb9049e14a85d510a207c42c7827b23d5046609381711a0e33d44b28d05061233a495d851913564c5443390b322ae336c06983fb2d66564c22e93f50a3e19e4343867f09022634328838903f60462184c1711a0e33d435b8d0516f633a434b851913561be443390b306e657aa0b8cca702e232a2182c631052a51d20b8c30506b605c2182c127000605c4182893906124be449c4309852a18c418086e90b7e1704b2d81b3034e068c0384305860a0db4436961719050c16487812702e218c449c920b0d7a015c6488c831792585c23a886d0ed60a8464f417196d60cec2f0887529fd049e6548127069e0c146808cf51a0a186435b914710f21ca40b8866f0d2e33a2182cca70676049c1ad8304824f049c49c41718a3233a2093cca9194e0edc180833102e20c1409383091945049e1838379024d0c261688308876f26ac6538ca91946167c2c78305076e11fa2cfc00327860edc9fa8308876f1a5c641436d99222f24650962119050c2630c85fd121e27dca0d4305860a328a168c69705a105c636b83b71946329c6548301008e186448785fd06020cc418383090d7a1ad400187d708fe506c2cf858f13ee4a744d48171216a0d3457687e3124a327c1b6876e8b3f4a9c23f43b79356328c36b8ca700061a8c2cf83b71951167e34b86951b590ede30c890f0bfa1af435a8a8108fe506c437858f13ee20b494e93c32b760edc4b690c888ff186448785fd1502506c4fb886f105a11fc3218285088a167a3ebc6990d2a307a36bc9ab1946329c182c373060a1b5a351c6bd0d464f8239ac3571ac9105e1a8841710911b7634093b6863f22cc862831e8c471a0c33e8622863757ac862831a8daf548443390b31952243c8a446d584820ab40e84003800613b2311c6850e6a2e2a001c003036a0de436a85b51282188a36ac169036a000c183899906020de4002836f06ea1b7436f86d70ad2058c1f5917512ba0cc465187d7106221544d993b7112e129c826400380060dc427686d50b6a15a236ac9e7000a15a41f789f48007279c00146059d7a402c0738820819344bc06440038006204c001860502fa05a4a1389a5123e1b524d2c1690cba247432f8377093227e419346058c0a13b248ec5e70bda1952302c003036a18140d1918d123a250448f491d800a19743308377135648ac1b9903f2076407481e8f731e023a9c1ec821b029e03942128281093518160018005036a05a4a1389a513e1125ea138992800724744f284ed000627ac24b81b52192068c1d089728653068c4b9400393e605f427680050d9227cc8c689e102d24e1400185270662416c80f8f7906523cfa293c13d05ce0b1e34086e2800715a41f08005296218144f98169270a45d40b689e11b0a05dc0bd89ab13d60b1c01a881715da000c92d88710eca06644d9812317f2149c61349f98d0e47fa4d9c9b31b4127de6398527192127864f0837713eb52c4651851f108d27ce4f084ed13e327ac4f6c51f09fd27ae33c867f0dc520868058f811e1240ac4108ff093d305748c349e787d615a244ac895201527961f78568931321544c4886093c73e2481a90170cd63eaa4f0c00509d927762f385ed2ab1276e6b584cf1af52766070948e93af083410b8fe493ab0f8ca23819c93a327442678de693a336a46e749cf9ae2132c6b549c58d0a4e0417549bb937627124e6c08b010611ba4e4ccef0996339a4e2cd2b099e34fa4e1c9c3099e131c60c49c39806132c60646738b7216dc04746518dfa16b41c4464d87ca553a21ac4350ca21934135404b809a012c770465381ce038c73b40ff81fe194c33949bb8996131c69a49b9981e131c60d49b78c5e0a5414c9279287d26d64ab82e6860b37f428c830519d126ce0918c129363040c73149af800a24e24d5c9ab06860cec58049ab967a0cdc68249a98b661af41d8929c867f52cc6a685171b690cc64d48331067e47724d4cc2517ba0ce456c4331967a0cc4682400399d22c9411a94ff19d236d460280030d320cd614f841a800736d467483351809000614080010e4e1d0c001936a9347428c7c484a5212505c6a2b81712a050c7e1a8831e91132b6c4448b0293430fec233499f8f2e2efa15dc5130a1a2e8a04bc2bb0e21025604b80951065205630b88149323374c2638dea931f263c26784c71755263e5d084cb1731261611e8355298125fe979868121a509f60fd827c92a30d0c567485790ae298a4a3c5e904f9248e8bf8b80921f1adc648476b8de21daa482c509099e230a2bdc57b0a650e3e1c78dab0f87132c2638dd0860b53fc3e141f9860a07e247bc219231d23a65b78267179d078617e81e091a3179c2f6865a8be72c6c3cd8cd6887f17cc34289ab22b102869a080bb01f2028421f41e185520782440cfad1daa06147b048419e923e740c28eb8904f358c2238d9884c3098412f82631ce509861308e76833f2e3c0cf8cd68f8717845cd47a78c62))) (q (q (ReplayFast.packedGroup 6 0x357220dd6ad10f61fb438d8d72877748ec8778b46870b21bc3e990ee863359cc6a1430f8a5a37f46e9899105e715ec38d426790da1fb438d8d74835b1c6c3fb90fa814342dc050411989964692050c26708fe04640d682f3061e2b5c29680a109da270cb3f8be8861f0bcc23f852d014213b4575830f06223b4405a8c5e8623133c640430f9a7e369c05a81231e163a22179cbc7061e11fc575833d061214b43478aeb06321abc29684ed0ad60bcc5c2898f06210bce4e982f319950c6665d8da719f634fc300869f02460a7c11a80b5089a23d488789df175637640e996b30c261a9ca438570861f2ce423f852d09da0e3c1888d4285271abc346830e835b099c08c847f035a2f1c5758309069a0c7c296960302da32643498293016a35043cd8cca8527028475841ad84ce06b423f852d06120e3c149411984ce11fc18c8118866b184426593010ece163c22286cf14590c6629684ed0a460c644e190a6863314b427685230632143428892351a690c6629684ed0a4648d429684ed0612148c18c80a11daa429c26395268633148c65d855d2d5a564c43f84450e5a14e208cc26702310a4e29684ed10620d3482b411988fe14b408c84ed0f860a4c5708bf5062302d418c429387761f0c1848311052602847348e651da20e1405a8334870b2cbc1688b08866b0ee466b429386220eec3e183190526335c73283b8852702d41494319a69a3b42149c3bb0a5a2d2c597887316121c6c92186f105a21fbc57785dd0bae0a4a188d3671ace345c6e88b4f265a02d4b468235053e1c6c887860d13be1fa470481d321e2184c35391450ae20c741c2957882330c2423f852d1062580c0b6811917ca310c6208ae1046a182c34683110835046623f883106120d3408c852d2c0652f40b683350d263ac418c85f31ad10c6605a862f06120fec0148b511612182414f841b063208c411b834f0bee2b2c14a8460866b345c5a7823506690466184847f0a5a1a3c08c43359ace38643b78d170c120cd22b5ccf913a62ea22aec6b719765ab443d87ed0e3633bc4e98ba0877714342888d3687731bc46b382d11a6d0aee73282d0823311fc296960302da236c6628bd50a264b8c43390f118b20a7cb0e8b7480bf046402f892306820cec5aa405f85761adc02f83b916be2e8c091869f0ad5017e2af8b5d00be2e7a1d8d2950e35046629186b70c4e1c4443c887f0e521cb42d983b107764b6c2ae96c5023116ce2868513181e274c67843bb8d6e148c313871110fe1cb41d883bb0abb26e429b43bb8d6e148c313871110f21ca42af85c11bd10ec635b85230c4e1c4443c872910f61fb44e9871b25c633c2133c47f0776099a18fc84910410c6e3cb85b317c5099e1d88005035b11fc296960302da05f4a5e868f035a0c6c30c879d04ce2b5c60d8bdb0aba092218dcb331752378c0ee8cf884cf1e741338b37104235041798bac84cf144c1a08699106e21bc3c28267053e178420d82351581099e57f8ccb23322de20d6c1ad04ce4b6c61d85130635099e3ce96ad10fa1e141338adf17e62d7c5f183372331099eb5688790e52144c2af93c712a106b629186b7035a0c7cb5695f504cd1a3e34796b284cf0d344c685b304ce3abc56480b51719263666a8b07238e2e0218dc6b70abe2f8418d8b5c863f344c5dd829f063d06b629186b70a260d0434c92e3035a219c85990f10e22176c31392cb16fd20c6418834306822b823b5cf0b11f50ec623f83bb076232721ddc0050a5a580c1dd845d034624a21ddc52d07f61dac1dd46fb92220dea1ddc00507751a3e260959287630c2400283b112b211fc296960311b61bec9fa868f010e02342dd86790cfe068c4b986e08763001431a83b10d7a569c37d49658942129c7bb4941933a40023b5c05300b21bf237dc47f0a5a0eee9fa8679036a15a41dd43f79ba6385423a86b907ed1a3e2968dfd0d1e11d4647468f8d1e0c444a0876b07ee21b44f786fa87ef34646218dd30de20a7c1fb476b8ed6310c60895bf186d1dae3f6871b19e637046e386b90ed50fde34f83f68d6b1ad43884405880a30724aecb33016a34f2050c62f0141250635c8cb88d6b1adc35a490f8c361654ad548518d1a19ba424c34106862b5a41bc59d25da2c3a2e8c8710d324a1c2e88836813f1a7c19e809e9063310c19e8b509043306c19e8b368faf18dc13f476f98821a6470c42558c020a1c11982548df35a2463c45fb8b3217ea04fc54703b2027a36bc44905251ad63578c9884fb10ec1f1891c847708ec13e46a39da641640c88f5e8d2b3af483981931e9916ce199833715bd0ec631a83b10b6656ba328cd11249252422bcc35116dd15de35886170b2a15e42bb81f10746535a31dc86721e258722e0c87513a6302a2dfd13f26690b4614f82d08b63023c48885b08b3f594459c449fa09641242518f7484df0a7c13744978a32454459c447f836e000a20bc33b0bfa45242f088790e524f321dbd151169d0d9634b962286630ccc20b42d1824658d2151c4750ed5046619d8bd880330cec4cf40039272001408c968902320afc08c8003194a00646748db11b4236d419d868d150221bc414882d194a1acc00c94ff1b6258e46d786170b2a525c2bb86431ada0e8c22283fb2d69000e151811900064bd2151c119066211fc65382a3180a0064b548ca48547) (ReplayFast.packedGroup 6 0x1a9c40483e521b1048634986b3066a04820b8c5110a1a317202fc03f000a11fc021805f02e21c6c3f787d3035a356c8778b42835b1c6c3f490b30fde1f7c3e9954b0776357a0b8cdc31b8e34c426581f080bf00fc308800508fe010c29086b9074a06b402f81710f8627244dd83310fba16844c741718d7214841d281ad000a05c46778cf303e233220b8c6b90a420e940d68611000a05c46e88d3506621f742d08ba082e31ae429083a5035a152434981710a420cd20b8c12111862cbc5d2860d02e1048669b83311705017e2838511250626ec69a88e31a5d012e290844b2a8501162258420808700fc021800508fe14b405084ed00be2f0c002918b2c7201141af96890e3a1c7c0e1867f0bda1be4000c52d0a0a119c72d94bd06ea0ddc0d181a100963d6c84d90331e223e1c09088d908a20bc400040459ae233846c786f1053e15ea021c04301422f0c050847f007e001402f852d09da01146948d251a36331c377850d05750116050803f08fe001402f852d09da144402282670d3e1c6c3f487f321661e8415086b305da1bbc29183351cca1c441688b3a85db1acc23a8ce50de20a7c19982d10f1a1e442a48d8d03a625c46c942a18246367467086ef0d6e0a7c2ec8f0b1c55099e0028d7519b235c435b852306621a4c19a8b9080bf131c4e740458a2214b42768467008a36646e48cbb1ade337c37782ba808b14b4276844d008a10844e7909a808b1f0c84d404386ae00fc1a38d0921d6454a01fc47f007e010c0228c1b0a26017a08cc5950cde45344bc405fac7230541af852d2d124bf460b8c190f6a300a022c043007e028423f80452c72300461a83a50a420d7cb4492fd187630fc08b84cb0b2a423c9cf90a4808b010c01f847f008a58e4b54805f0a42144c15f968925b632ec61893350d66132c1d2886d0ff244dc605405f8a42144c55a832d18190116050847f0a26010c01f963917f60d7cb4492fd17fa04645ff40438086326c01f80a10086011423f805f06be099cb448c9684cf0d0430d844b0f1246cc64a85951931017eb54803e808b11fc6be85132d5235ec1af9689236635e46bb89db2349010e01f8043008a5aa4b1c805f08fe1484b448e0d0d720e940d68dca80bf11fc290844b00be031628684c705e5017e23f8dcf0d26132c93f8dc4808b11fc01f8043060621c439683410a260d7c290968925fa011402f8cba808b144c2908044808700fc050804308fe0d7c15f91b325fa338c6c88d9b0de20a7c2a486b10189010e01f80a10df211fc1af92fd23660c0c43687ed0e36144c6b884cb234a31da01fc03f178e00fc5e980a1007e11fc5e1804322ae21fc3968bc10a26438a021cbf5178611fc2898ae110620e149ae403f8086326c050803f00860a8423f830310ce42cc638852504cd00e60ec8038854311fc1818d7f10de1f4c18c42678c4a1ad2093c34d06f5010e050847f024e010c63e915710f61fb438d8c8c83e314444614171888e1bc411b8629101a14d2093c0431989025e223919f21dd010e01f80a108fe144c34c80430d6e148c954830310ce42cc8ab8c7b00bf132c29b404388fe0c0c43687ed0e36323a01fc043007e326a023c3510a76582201fc043007e0c24050847f06820c0c43390b318e2149431287110d5a011c04b920b0b5a3874315805725220a841a69457208e3f0c82f85571925011e050847f007e010c6388c970a4a0d0428980458bfa112c4344043814211fc184803f0086148c35b812704ce0cc4023805f08fe148c35b833106660a7c02181711aba2e34022835b052a18c44129475069a2c643cc8d57113e0dea0b8c62507e605c414a863128ea15ac2ae8b4514ee37fa0b8c523176e48ec3ef887d239a207202fc47f0a5a38741d181ad17460d6c0b84047997a11fcb56887b0fda1c6c02396ad10fa20b441487df089618942918dc500be0e949ef85d506b610c42e981f1017e31a4323404788fe011c133428dad5a21fc396887d105a1f7c3e986250a4614443fd93d70f6e0d8c217917b217a43bc1ea80510432038c2668886808f5ab443d87ed0e361b2402f89bf13822cb40238a231b7d099e23f85230d6e099c68982ed18a20e9414642ed9c3a0e8c146c1ad19e1099e23f96ad10f61fb438d8cf0824f028423f8309007e010c29186b70dde338c14f8331172a106c6cb82950c6251d46c58547018b17646b94043860621b43f6871b10ce42cc8ab8c6e807f028423f803f1bd635fc1848cfd11b6010c6ef85490c42350c2ce859f10dd010e28989cb0d7a010c6f2862b0542376c0628b38808702846bf804310de1f4c6d584971a8501161ad8126807f0c2446d847f007e01141338e150a920fda133ca010d7a18ac90582a105da382c1a6920916a10116050803f1b3e11fc70b844b0a420c3a01fc30911b611fc1338585051a323c14f86990a261bb426384750e3600fc3f687f103a621b42e8804511e21ae4700428d8d7a18acad382a1191e0ec414645858a2633cc38d87ed10da4bb4584457b8a921ae42ec426784ce11fc64786990a262ad438d8b4b0fda21b497d426786120284672829f0dda236c23f82671b3215ec6c985490d7217646ba457b9336144c35e862b0542363459080c5818a23c2133c3090142339423f8267296d15c614385848ad748ec3ed87cf21de2bd22aecb4521de)) (q (ReplayFast.packedGroup 6 0x521c362878308b2170c1028211028e032e44b8855019621840a687570e7a463a0a3c147197d047e20d9154812f119c000849d1ec2406481b88811daa429c84f803d042e06840d1873d07ae025c7c5811f0575106e29894c48737049c0d981b7000206940d4836b076e0cb424983e107350ede4cb8704824f0edc0be841b024d114629884478c8242a2218d4b10761106e0d283b7836e598c00043b19ebe3eac0c390588577053cabe419f8842404a065c8551086225a059c0b3034200041d880cb052e0a640d98377232a0cb44cc849281970ec40028611000206dc0d9841b0e06032c2da9492819702cc065837b0762184400081b70366106c3818005068e06d4915847b2c4a068c72d84bb097a521c340867d0d8a1e9c1fb808d040e50c40cf86112cfa0aec1db419f8c221e9c1d18939001a181419587b3086211a431786570b1e410c4548b6d088e067c2818c8e888f1c3c5b384cf0a0613545c444318cba224482185311fae0ee41258ed087ef01640da81b30f1e095c1ef865c87630ec4218805907c20fdc14b8918886306dc05981a307620fdc1bb80b329d250b40d9800108f60c2426180190d7e41747828f7b1e823ac482684f701c20f1c22b43f7819600041bd83f7076206dc0d985b509ed10be489900b1fca099477c43b18166396c0db94b1297a147c1d883770d450ec600092130166396c25d81b7036a068ca43851f297a52c4196849d085e26141d893892a7612d432e83df12b611a21d8c0b3034606dc28f94b1076110be06581268577184437f84fb054a17dc101862f011a097e042846882df1a9415d40cb834a02ce2178299052a00040d98431085e0dc40db837705320a5400080b3221a4654917867b0196097c85c83ff027e17d4200816e816710bc07b800106e20ddc14c829501660004223910704bd111e00c8044886344546fa8746885f00040db81b5077510868088ef9201e166c7c9441b865a16d41cd44058bd247ea1fbc1b70d7e0414a6984bf0dd2016448f43bf9d6e40241258fca877742e485d88d12cb24a4a1dcc79f12823cca1dbc65b0cba18aca0343b19f123fd481a901711163c4a1d2c8af030e062c743438f8b0251e21c2c75500f90d8610b836085af1b2c16b413b8d7e04ea1b9c6cb28fd091612296a512f50d8e23d84bb097a1b144274335a20e4d6c09692710975097e85d90b9132a06c212ec25f04b90cce85c824513b90cc625d84bd0d8a0efa196c6750cf212f2168c42526d906b607981ac840b0814168909907aa41e2176c9d50b021252102c3d705d903661028203005a021406c431b98a615e465f401980320c6a18cc3eb29250c3e0f8809685e70bcc19541ad886e06b2179c337067a2efa176c3d107b24202168c3d307b641f215dc4e709ca023a150cbcf0f5e2f42032cc3d1976302c032942a83bf077c578428d86660cf4571426780ee01d418541f186660cf40f8425d84c63bb20f8cb011112112c57d413b825e04b49ad813a812f025cb0241ad87be11ba090d2dd133103165c18b9f08922e42050d053094a3de204fcfe11de5025e296877f260d011e79b8f97030a3a92022c03f1f35010e0ad93b6807f22fc7a0400188fe0004b448045007e00041b98043014231c4021803f013e00140238c1d1386230c5f44047807e02840218001008e14946d58cfd16721bc46a183f30a5a101430690ef046a06b43e6958b1bbd011e021803f00020014308809f012e552c43e887f0fa61cb402384450a6626ec8778b22808f1d9c0628047088e0ccc6654097813e14b46a1838f012e2ce2023c625018a111c6658b85053e011a062d54b10fa189429684ed2136397c4dd84cf164659444e4400188fe0004022c043007e001464c400180862f1c364852d09da010c01f80a102420d7cb4596130e3e19fc2f685051cb652f418880c5008a00046bc40c58a5a119c36484ed1eae03140918d6a818b03144ae8ec882431b2429684ed008602840908d7913b607c484d844d1a3907c629684668243010c0228043007e0284364852d09da119c04f909b099e0e3c6d289bb0c4a552c1f9887d105a1b5cabf8da2813f14442868d2a80bf011468e844d1af101162259338808700fc022809f00be001423f804301423034002852d17e24a3c61681ad1866171456e4045808611fc04f803f000a32ec225805f0a4214b405084ed181a048428680451881017e01f847f0086028402f809f2d1200142908cbb0896045c090c35f000a14b4b09871f0cfe17b42338505212e52f426395271d99027e01f847f013e010a062c44b022e426a04fc4cb000a148429696b080bf00fc002847f00be010c04f8cbb018a3744286871b0fde1f4c0028cbb076e359a062c44b000a14840f880c51a69027e01f800508fe14b4276805f0086028404f84cb0a5a119c090909a83e3148435b918910fe1cb443e882d0fbe1bbc225861b0a5a14441f9828d217a1b5c12e8b691be104862258826813f11fc021954b10f61fb438d84cb03e2317202fc03f06e600fc002847f008614b4050805f02e206b4090871b08ea1fbc3f487d321660a8413386ef0d6e552c6aa8b1719a60a7c04f42a1a51e43bc57742679ab2335c2a383b88243001464786ef0c4a04846778d35165636f411a90ef0faa1cda090c521099607c40908cc8835b18ac30885a927e6) (q (ReplayFast.packedGroup 6 0x10d60148434899b00a4b5240a580520292053c029014d01ee014807a897f00a448044b58052230224cc0292591125e014896a892b00a433244038052100a135c02904d5124e01493bc88ef00a48e14277805209da237c029115511660149498887f00a49dc4433805217da20dc0290d1109a6358890e83ef07dc13443ff8c321a82179c33b06862c12141c28305e62862141c001050504b6017803507fe240a045c12d025e00cc04543b787f65612045c08b07310ebe1a288b087570d0c1d54179a86605e21d5c33b14110e2668a833716990e1e358831f8c2e593a06ac0a301a909be2a4859504dd032605e80f7010a0322156c089270903269a080bb017a09e401680c880ff0fec87482ad00fd0b4e33d83888597148c91a42c5899e2352161c47b058509260458248809f053c027423b8c6e08ea058c25901610b0e1c3893c849302342b24227879a0eaa107c50f0595046e3058248809f083417b40298be21a0c27e831f0cfa1a0c0148079009e14fc756939a809f00a4709831f076e016402b80550a9e1b6c4e34029805205842498029809e179433b870506ee00a2027c2d30a3d00a601482c50052013c21985eb0bca195c161404f80521794027854d063e153c2e182d30bd6196c1d7933125aa046c1bd404f805203e402785e50bd6196418f854d0a9e396465d8e711ca6380c059c33b1bf5013e07c846e80530b4c18f85eb0a9a17942a98029009e083c32b8227261a02ca107c2d3063e19dc23793310c464b52027c31f0bca0dd407a80f908b24444986820e80530b4c24a841b063e38c4020867d0bd61a0c34285e50cee1c6432b8227005239bc39c8e2f1ce2387c72583d51c7629ec073818502a614942918e39135a390c0278733231e1d0c3ab94771086388423b8e3688370b4c18f854d0a9e170c23783af266208a496a843f08351256169867706ea03d407c84590c464442161ce71063e38c41c686850a9a153ca5682eb058638fa219c6850a9a154c21981ec88371a1420d42d38a820b4a249c5f10d064e1428242d38a7e0b4a237c31f0bd615342f2854f0cb6170a219c43305cd111e0d392f085a70b4ca838e3285a7111c23782d3138a4e041bc891b1c462f12169c5eb063e15342f2854f0cb611642e182d288df0dd41bb8459863e17ac2a685e50a9e196c2e189bc8587394c71782c31c810b4e21982d288370ba41a6410589c20412113c22705a738c41c6854d0835089e33e86830a9a19dc11382d30ed910ce718838d0bca154c11392fe863f17c434184fd063e20ba092c48f02490c7e2f8868309fa14fc00285f10a8219dc33e86e50dc21a0c282831f1c2610cc3df89a6863f38c41c684470cee19f437286e10a5a153c2a8918d291611fc36d92f306ea0c7c70d8a42888f52f4719443180f201cc23843b1804a0ec2213ca07066e0d0c531441ba95a4fec57743af8bd617941d78656876f01e403b8aa6876301d409443afa93a196a1cdd389100607f21a9c57d0b850cd61e1873086673ea47c390330cd64052194d34712ed04663468118863304f436e4299853217bc2f489110ce619541f2962885130a2488f430f93ae1622179c33d14790aee7458f67030a3c62150ca530d5e295a141c3410686281213dc3df1109099e017956e8157192c32780aa84bb022c046830a83e352f408f4195805a079a0b1c62b0b9104ee0af8116816707b4059406581ea0b3a022c367143d00060008045027601941ba8005036e147c0f8811e808b0114184800100ca0dd41b7837902ce0c2c0468221032a058c113820f2c4a0e2c195955a832b09ec13c81a703290116184804482f312640bc8036813f097404f404580ca059c1858227044208bc107808d06f20dbc1ba80012c4a00641c59041065657b48ae8279066a068c0224211933212f2107c06501ea0004133922b0665082e35793ed0da107c6b35800083df111c84d4197841e1a720cac7090e0a524c19641478a6240c2093c03d00823d52090ce5b023f1a8c08f8197032a3a22065c0cb0762063c0ca8f1e823f3ac40c98f4081973e6c7a0818920b101960db80648167591c9f78c3880cb0c24785806506ee0dc40da81b301660004b12849d023e06840d18127000a0484382870729d2556c06582f304b20a44141825703de12ec8f68319028d07be000849d09820ebc0a3c30f084d049e08f81a303423c2c032837706e2049caad8001093a0064065412780ca53a408fc001036606d403283771e16047c00283b70242069c33c8675221a0dc4a1380b3024e01141a9814725ba13dc1f58973061e45520a3c0012c4a12e41798291124a1e3c1d983af07be0e948aa81f10541049e000806506ee3c2c08f93bb1315048619681210925047e28f8430819740847828f7b1d623d04070809110861d643ab87a90e8a1344a2c8fc328ae3faa04bd07520e214c48364065824e0e6c1bd80051e1606d40d981b701660004b128939012e057c96e84f729fa01e41f3925703de59ac0328329217501960a388f3126a019204bc1b700025894093800507360dec1978f0b0166127423d966b012e42ec86682470342068c37f8701097612f40038059075e521c26086ad048a1dcc3c1820b040a032c65f88e91bf5025e00081272cd611ec0db9625000a24e478580b3093a119c04b811f0342068c25d84bd000e) (ReplayFast.packedGroup 6 0x440108f9300e2404c035836f03620dd4802818b248a3a82035d001002205cc7b780211f2601c4809806b200a03e40c58ea080e3128c298814a80d705cc7b784a3004206cc7c9810700fa1d6c4008151002600440da836b010201c4298837320260fb480d402182e63dbc0d18ef900d601a4036802102c2059c7999001061e115c10d83c32022406c0e3948c80d705cc7b784a300d640040b38021aa0e0082040c4c500062ef42bc83c7011d00860d2900b03463be40b98f6f0946131400980111e66040c010901301fa049404787230af23f9413c826511cd01ae0b98f6f02a2020409b4013840e04cc177806b202a055c00981731ede406425183b905ae089a009c013055a3e4a035c0131f26022403593851e6501ae044801102e63dbc0998207011a040c8968f6f029e51f2009c1eb1df2001c0b68013269a3a82009c13302e63dbc0a78085002201ac103808d00760384140901308d21074a439477201e1d0c00983d50e650a0607080af007604cc0b98f6f029e01ac10382810e4e1cfc295874085030f441c941eb80d604cc103808900224d044508ea1202600ec48a81731ede01340a7810711de1d643ab87a9293e463c17c900f07ae1b24af1901480d7021403580bd1d4101ae0f58f93007604cc80881731ede041c10487570f8e053c042808d00220a04035891508d2107480c84a7074e11f41be8399201d0a060288207010a0234008869d231e406c1e683c90796405480790132bb216e4238420982e63dbc0a78135094e40620f5d01101120214008922b1d4207ac1e683c9079e4054807901b2bc616f4aec41eb826605cc7b7814f040e068c77c901901c2126c21482808267400417e800081031d643d482d105e9004e04480112466022404680fd033a3f940b98f6f0102041c0818f931e66068c0d28e5b1df2402c1598012810305cc7b78089011a03f40ce8fe504523eec0e0803b029e081c02681330eb21d4c3bd87a90412134417a82591e660acc15e8e5b025640147c9802b06d6024c805872504ca0dfc77c8081202105ce0ac8173202603f400888d301f207aa092cf33078e0fac1f283df202a403c808815506fe10a425083a70f8a1d2c09282d185660002113c229203505ce0ac8f3302e60dd4800815301363e4c01e815b00aa004411381bd034e40640038ef90fce10949b687430f4a160c80d82d1045213447dd42d1811e46443c783ef084240442509014844f056404d80f503d506560c38f9282e70564799809b1f26061c802413187da0672033c21b0d3900469a680111ede019c0f5809b822206849664067802214a200ac47f2ae21544a3940118a5a005480980111f26041c033853f2032405425183d71cc601f43ab874502623cccb2581851d4202ec04d94870e1504c6033853f202a406425180111f26041c03e87570e8a14b400a901302c20ec40308ea1122a04c407782d11df104c61eb8151009a128c03e87512752081c3ab87c909ba04c4205900f07ba4644808901b083e165c1134131840e518c22d90110b461e3c80d4067876e3ccc0b0901700223e4c00a90130a5a40640c68ea101ea0654033849d268204c423f8172832b404c212819480cf041c2978805100e1d543a2813500ce4db40ca43b780223e4c0c490168727521c807401180220e16a838f3280231234a838f330022403c00a90130a7e406480a83d7070a3be43f38457290e40421c2c89b05ba521c1db42db870a1f92008c38d2a0e0044b25853f10890046a838f33029a005480982db0a5a16b400893411d4224540c990170a7e40642d490148023005480985ad05b60f442968ef90fce11543f287e10f7a1cfc1c98011018516b620e82dd1df214ae2129018891b14ac80b42db881616b200ac52d0a86150480c9015202e0544251848d201e122c1e986a91f26398c00a82db081e16b6a5e8ea08a5752f40c98ea0891b537c80c8543202a150480b852d20220f342468f332a0e15043268500891b128c24689b087ab0f5480d452982b23dba0cad3411df1063e4bb82b3032a02e20b9d0171df206f47c9818f200a0dd41b58f6f20163e4c083900111de1d6c3dc87570e8a1d4c3af87590f52026480b852d203205cc29590130a86405425194f30a52406c20e842907da1624808452b8a560d4406345a9894647122d0c22f0f1d09f622e827c839b18d48b4843322ca07322cfc1bb0372023a2cec4e10af2242a2c4d1b909fd161688c81c7225e56ba0d7c1af28b116061f79683011d0ff631c83fd219515f631696792329154e10f85528af70d7c44943298652210a2bcc055243515c61a396308adb045c97a456b827a12fa2b2c6bf092515768868aee8aaf11ec47e90b889cf4d848ec446588ca244432d426f8d6209ba1c4c4e5020a139c37d4013829e511413287a30ea21dd400988ee85e70bcc1c44553a71223220ecc1d90bf5108e07284230ad9138e26f84e312211546a1f843b0c6a487a2a7c1231461153608e83ae85932dd41648a64842b08547e145478c1e19cc32a453b921a2d2401b45358c1e47dc2d492070b6e2522299d43b05cd143e2c78a7d26e20fd2286c61d0ae1127eb4a80008143127c4b280a0825b55c409645038222479493991b089ab1afc09e86e5059a124a267c4a3149102ae0799250805300a4055431980520c62021c0290085))))) (q (q (q (ReplayFast.packedGroup 6 0xea625283a8886314fc888421f843e04ca009c42900250e2635f813d06020e24372442b8d7e186c3ef842b0746502a210c54108cd0db61b6914682f3041c303417582ea05e220ac2ef0a99064682e8f61030e06447d694bd1da9014e2cc805327ad10368548f8d094642ba1eec5930b2a342a1eac511236a24e21e8c68d0996148491843238d920b2e27682ca85f3144c95b419f8302067a052c0f30149006e00d862b05f20214191401b8c56118c00d43c9854e124a1e1c6bd0dc50ee646884fc820316643ae400980120402044c00901110ede0048580876300242cf40c1801203021cac0090aad0e2600483888727002429d438f8012151a1c2c0090a690cd600484e2825b00240964323801211920bcc00902f10c7e00489b48533002414c424d80120932122c0090489095e004825685f300242d842df801219ca0fcc00903f10b5e0048816857b002446e42b58012242a156c009123d0a06004932a84e7002433340d180120342137c0090f5509ae00488fc84cb00244c94239801208e212dc00912f5093e004865e848300244b9422780120ad2104c00912dd07ce004896c83d700244b041e78012255a0e3c00906450716004894c833f00244a5418f801224fa0b9c0092321055e0048932829300244954137801213aa099c0091231023e004883880f3002448840758012241a039c009120500de004803680e30024047405980aa29540028a4700aa295491b8a49022e462c5208a5308ea1324b3d8a53149e1654378863f04de42a451896570b85015e34685fd0dea21b440d886f105a20a42a486170b2a23148d286b12ac6567402b80710c86055c1f894f710661dd412d81c503e5015e30b8595063e504432140558bfa48dc43b8a9f07fa4abc524814914a6141c527868d234a1bd46ca886f10520e1a029c55b107d0026004805300b210ec208892e80475034a274009801210c4296800900e601e4449847f0af211ec29e90cb08d5002600481c7031d002600480230a5a167423f80550a86150409b889c80ab002402c8053241a10440db88988047008c0cf805500b20024029920d072a227444c81732a22104202ac009004601640298055097648342a184111131008e0db800980e601d40de802306d604cc1bb805700a6002448988e08047063c03a8073037a015c029805503ce0d3c1b8835700460024493833b26923dec4458fea83cf063c03a8073037a509c09981e706760d0c0be88ba83cf015c02988e1004641041328fea838f146c28c897c835f18bc1fd8442833f25642bd8812832b000c525418f92aa5a54000889282e7016402a814ba14e365484a413988da1c4209bc05900aa268a010cff9029e0082099c05700a658aa095d64d0d5e139a092c61b2b95040685d818102fe0fec317860f086612643338241076a14ec14d86fc817f1abca008562811304f44a6841a81070d0c2864081800228ea03bc3fb155618bc135920680e3085c10d864480d70a742b24065820a135202ec345054e220a013c58f098a1b9a012c2ab05cd008e0118e79004e3bfc02b802500ba3b7493282d905aa3bac782824f06f20dbc0088279122622b202ec0271dfe0dd40c88f04804f009c1d88edd00aa3b8c03280571086053c778820d0a95009e0138077056601ac159805c80d7079c775406580aa3b8c02c8f0d094e3c5202ec075004a0172010c20d2af900460b98f6f004240540a8804d001200440328f3302c225d49c392331d42037c077901300763be41eb806b200a0dd480080711cb604ac7c98033020227644778373083a10543ab901b29de0c3c71a407185660b7c19a406b802200240328f33270e25d4750818b2a2a3e4a032c065200a01ac0c88ea080d7019480280f524560652032c1731ede040c08e803d0012004496a8021202a0dd4800837311de224c80d87590ea61d5c3d4874b09a23eec032808300d6063c05c964b005e4e32035c37506d605cc7b78103200223bc3ac87a909a23eec750806b202602040388ef8810305cc7b781032002402c47787570e8a024407081af116a3f9412c938880e30024008817322e6008480a8f6f29ba10dc80c84bb099d01ae1ba817320023dbc08188ef0eb21ea42688fbb0eae1d14010901506e6406c01e8151009a0f5c074918f061e071c0358ef9030a3e4c16e889b04e611dc2b0912280d70244a2a88b5202209641c740658e8a0024008917325aa05cc7b78021202a05440269233037a1f8c80980df01de3a841eb8ef9231e0244a2a88b5061e404412c81c7071d00860b98f6f001200440b48021200248cc0de9173202603bc07a8ef91d421254799810311de1d5c3a2852b28ed0086008800900423ccc03283751d4206448024021a756116449b4013a7664db2004d01902e63dbc0098021202a05a40358f93020e01c477c805301de00244cc808f202640441f384a7201e52a43e5875b027101c6010901502e63dbc0088071093a129c80883e10ad101c605f806b0042405403883eb07ce0f840cf40718026095c0358173017e06c47b78f93020e0164808842900e21d5c104836f200101c63a2947729363a8407c901280d70e140d18ef900d6404c3f38021202a05cc7b78013081a404402c83e104ad01ae0d2900b03463be4010901502d2004c07e83eb0e46023c7f2827904ca2382010c1731ede) (ReplayFast.packedGroup 6 0x3dec0198f41020605340b4856909ee127436481350eb21d5c3d4805b204201440278feb043e004410b82fa80b7003c7bd80331e82053401e804d011e1b7c008905f01d60f6447b40518566003c7bd80331e82053401e804d2042483c099801101d6085c8c7949f07b2411c086905e808301047cd803300a101061f5803302d203f403881bd034a000438b82fd06f500ce0718013801e3dec083803320a2004c0208441001e3dec04590568083010482b803320a2004c22040418eae1f1c3ac87a9001e3dec083803320a203f4009816102a20104782805b00ce41642a0809300060004159809900e2081c17e82f52041026609e84c5001e07ec82e9047006641440098f7b07da0f7c82f904d06e60ea404c847d204215cc7f5841d0a4a0b6406c8fc30ade2cd42e3406780823c140c693411d61016e9a08eb100b600cc82883e501fa003c7bd854100ce11a2020c04101bf03849a68eb0813315d41d440418132003c7bd81510eae1d143a981070066414407e8161009a38f412c80df200a063c82f93371f86089403883e507be411c826804106fe0ea40cb87250ae63fac0df81fe81bf003c7bd81510e8a00cc82880fd02c2514c7f5813120be0f6c10c8e3500d303e4758403380d2541c7cd80df01de3c140199057001e3dec083905d03f61094a36807c806701a407a8eb1010e541c7cd818d00664162034c01300d204fc29f882f09d904fea838069016f125c27f4069a0ae0f5c0078f7b009a01a40a880611d624ea43a895071f36041c045c1fb00f901a603480611d6101a6103816100d2102c823808b01e205cc16c821520bd01a6034905707ae003c7bd95071f36041c05b813f08b607ec16d413f81ca415a05bd057016e0396298905c816f01a482b83d7001e3deca838f9b020e058482e81fb02f201f42d187572756417c3e4820d0b42518c8264013aa0e004a049c5412465004e03080e520ae12740078f7b1f36041c82e807d0eb620040a88013208e0f4c09f8bbd0d52122c82c854120a23c2c9d587530e761d440268eb10126102c9d480e9041a02dc16c8379071504fe24e80e520ae003c7bd8f9b020e417403e87570976004c82383d302a20584026852d0a62414491983df04ae03e41038eb1118e38d48028f0500f206b2072c013208e12740078f7b2a0e03941f083eb09be4134828905d2952107c3dd88050a5e41649ad81118a3e265c98640e5880600cc82c8013208e12740b0800f1ef612bc22a905d209a150c1bf90510392107c3dd88050a5d004e24e80e507ce00cc82c81110a86414482e813f095e413420f852f100a1eec00994a2827f100c072411181ca0f9c24a403382c214fc01941099c921512072c00f290e12ea071d5071f35031e393875100f9016e0c69058806711542014017a90e4132009c37d2a1d003e0ac80171e82003c0d08f9b2cd622fa007c03320a2417400990570a62292c02d81bb001d016e7a0934100b501be45f8f9a801f004c019905120ba005c24e815b000e3c14072806f1d62038c07b904120ae3d040aa803d07ae14c4008837b04c6031c007874320be1ff414095e709b1038e00990571e82055401e803320a20f5c82e8531002e12741b783712042004410b8397294e579cb068267017501be7a08185051d016e45f828e8067005c0378f9b006604fc9d5805180a23d02019c05b0065027e21b904c80df016c07e88d280b70a3c2a09661002f005c9a5403382b648ca00bd18d1f36004c82b905d28763d0400b803320a2014607c88be807f579c32683e505c211a4a4386fc806714c400140178a5a11fa009c013036e4bc496680130a7e0444065401382b604240198013027e48ca009c03307d6254c04d8f9b021212cc258849d02b641740a081a703523c14820805b00264eac7a040139e0a03f41f5904d023a005c00880e300260f3c82f83b70001005e826822b04de1c5c3a381330b16417c7f5920f0e99004e01e8f050132081c02880c300261d0c00b873302a64084117822b0442417c04f81f51fd500ce04d8f9b021212c4826849d20ba41441e5841f0066069c09f8f050846201c29790592756116401f4033a0ba0424258904d20a2107c1e58051095a12cc24e815b23ae4bc401981131e8200f40fc8371002203ac109904708fa1f2c1b79021041a054c037421387ce0e7445b84f683f34174a0a8a4b130207e421d410982b604240a241f981de4442084d18d1f3607e4084803e80b7417420e842900b641320fcc11512be03d4084811300020b9c0fc84b50b0d0836810820d042e086c10980f11fd6401482f8fc304da411a147c09b1f3503c6810821301e23f0a07fc541023d019e07e847126823ac421b904d20ba129c0268107026a1d5c2369021083a10dc826905d094e041c09a87570f8e11f482387590f2a18fc9a0806701fe417c1e783a706fa3922033ceb10076004407382170cd6019c14782b320be04341c5446d849a023c82f801104321642078d021041a086c7f580f120bd119615582e485af0f341e9904d0702411a136c26d05ae0de4810426d84de415c07d822502c204240859043031e3dec7cd9413209a414413684a50b363c1216bc2ef005600cc16b945683f305ac0fc84f482670894099444187d6150c2b443a9a89611041d4445981ea14fc28f8005130613b222ad17909dd)) (q (ReplayFast.packedGroup 6 0x52f47d440e388123172070c36f224d037ea878108817b146c28c8c5c815f03ac0738ece81531afc0bb92f3125a50e4272968304ad006e9ec801b068e557ca5e8120803702bc00293d900020f5400d85172506323c05484c50156283c357800115122a340ec8a368157000454740a9a5064f6400080af297e0e7c78580a9081e064c7aa40a9815e145c2888c83037206ec9ec8f0b004a4d34000800507aa006c92791810a8a0dac05583fb219638a424185e3030602a4022869481574f64000846b07be479425d86f300022a1200dd3d9015e58c42b89283000a184405e95fb0cf200041ea85170a22320c03b94bf01be00941b581b900360384a68924f09fa253c055801f0bea46ec0228ae9016a0efc75a8e771e2e3aea070c611015e145c28895fb19064f6433c800100ee151406fc02528be0ee2057c86b01be02bc9ec876a81bf21ac05a93d90002396c50795e9140902f607c80f7017a580432e8087010a058a02dc34d00b5036652a8a43148e524452640cb8cf60b1a02ad0b700a9031e01283f681430004141407580ea067a02cd0b700b1022eacc8588811308742c2407d810e0922036c02506f501a631f881480cf0cec2898c51188e0464629402586e200941bb91a1002e070c04f402586ee005c034809f06f2019c07d8025270e0ddc458807d00d3019c07d8025270e44440508377002e0de4002808b00d2090c49c806d232a0644518832d0a460cf4575406d80d20014012837906ee019c07d9387011608241b890df09f224e4886943303da090c8889173037a0284243808924c601b43408523097a2922034c37906ee019c07d8025270e022c00b828d23f22b32033c1b30002032c1bb8379018e4434034829100cd01a600081b30196031c07b837906ee022cb4a8005027a005c0128069056208b471380d915c6315462280b50b5d036606c833715ca2bb4195855d15e6446c57840d998b20cdc57b40cb827a0ddc1bc837128664b9495a82a70c060b9418b82992a19031e1bb80ad813e005a045c7170115028607d802502b606f400088d306ee0de40ac831e813f027c19d8a7e813f2b8c1a18c5681332d8419d8b72811f208c891408ba21a2062044c377221a0014a7c4025811200941bb918100b502260db8377004a40b403ec283002d01e634384f9064d01a61bb9195062d016e00c801680533e7c0c38f4c804b01a40dc81b706ee03ec1bc83710aa6009403c938500b60b9c17188b10e2e1a0434382ab03960264ab880892cee07ac2a0853f00fa26dc01491ef078a295452483ab014101f645882e70d021c740474079827a01a41bb837100f25a5418b87170c061a0421f4079827a06e40db837701f60de403e82b500f20a5c231806705be0e3c1c28299294a24749a68271015a078c039407d81160dc46b2837906ee06dc0128069037214b407d8285011e1b2402d812908ca08941d88137078e1ba42c7818f0a8a141c04f82c900fa29441ff8856813f3e047cf907502f241c204cc6870d020844475408f808a295c52a82a114a2105c520408b86e21c7438f867f2a9100969788025259901f616483ab10ad01be274808a80d301bc1bb807d06e254a40db842700d1022e2dd86e880fb01bc14881b906ee0de4886806680df01bc28e81b906ee04bc027406f836e0a0c034406da06e218c49d808080d30ddc00b4067903204a4018950d08c9016e4bf85272d0604da019c6af06a216fcaf54013a6823eac47d8ed30316004c01982b305aa111c1bb89e28067000401940518d7e0414372404189fe19fc21f403f87de0672019c0ef2b324884087401f92c607b4941834c802f005c00f80df1e09007e9a080331e82007c0d1806e803f005c75880e7200a03a4828803301fe45cc21a94e2802f010482b8017003e0394828401f803e3c1400b852d0082415c0078f7b00663d04081814d00a2019c82681fb00fa1d5c3ad80fd007e09ec40083291d62016c26d82b31c6a0bc400082cf2041019e00f8f050082415c0078f7b00663d041e6845720b9014620e801f1e0a010482b800f1ef600cc7a0810303f601f43ab874528ee01a200fc0170a5a010482b905d0a62414400f83c7079a027ca6e401f8082415c00b905d0a62414402880f3001e07ec7bd80331e82040c0a6803d009a019c20e8437209a01b423e9047003e031a036c041001e07ec82b8f7b00663d0408187cb0eb601f2033c0331e820b74076806e80a3010482b801720ba14c482880f3001e07ec7bd80331e82040c0a6803d009a01f43a987570e96016c8c7801f208e0b449d8401f87ca081c078816700e1005e0078017008207ea00bc04120ae003c7bd80331e82040c02d8e6300ce007c02d80410066579c82e801700a23c1200bc0331e82003c7bd8457002d01469d3805080cf016c0209057001e3dec0198f410206053401e804d018d007e02d804120ae003c7bd80331e82040c0a6803d009a031c0209057001e3dec0198f41029a03c4af3801f09b1016e0209057001e3dec0198f410206053403683d707a60f6c16b9051208e417c1269021026a1d643a987a90e964e34907897709a60bda028d05f04320de48024041808214fc019804f83e2032a020c041001e3dec0198f41009e0f9c1f0904d00a2210c253905c80a3411c828800f1ef61d5c3e394a920b9013e0209051001e) (ReplayFast.packedGroup 6 0xee159800114e100d61a58016805333bc2848cd2800f001c00781b7004a06d400b802900da06940d58357006a11ec1dd90b92192268444885ab066e077a01ac007005201b41ad81a5271200049e88394805300d41b782ef0052001c00b8025036606d400082fd021a019401d815d0266027a01dc001002e00ec21781fd271200c40e7812880cb001c00780c102ea449c33f83ad0bea47fc25d403b8002589404c8b61221a5a5419b8b6d158a2b1c565832b109900d60db81a3006a04440004035834644a2014c005036e00a40d296628053001c03683010001001e000834b00e652bc014807303460dac00081b5001e06dc032898705660dd424e802503660044003807d04b209e401a8091015a3a2c7718f710076039c1b088b502be1d0c25d8f8729d60bb47c640ad8566029c77f8ea5116a1d0c3aa88432a0e3cda053c14f051102460038f0920563af47c08653012222d410b803b029e1d0ca8587a50e66057c17d84d720e101f601481a3004a00440b6836b0002003c0db806506960d141ba9415065e01f4053876927120474174839b0d021a1cb0f40a7a7120acc3d991d506564cd443887650332066c08e824b07363f047b582070ab101f62178b7116e62ae499a88710eca066c05a8b62806b09e401a866080e706dc0008065127100a60db80010696598a007c1b7004a06d40d081a7035200a413c800f000210bc1dd90bb072a44a42108b65096e1042021c5230a4a2e4a007c001034206cc0a28113005600c40d4800f027e180c39a80730bce04cc056400f83421cd40d98145005650ec0db81a703520094014800f036a02e41a5811f000609e48ea85130a3e23ea014c1a9034e068401281b300520dd400080432876051418c803100560ba49c4911900fa1f5a021c0a70352069c012821d2712010c88c40a782b200a400081a106ea079c17440438086095a03ec5f500e500d609889e8805300a40d081b7036600d40029663028a04544f64035a71201f4110877d03fa00d40168159057901f69c4815905c60002014c1a9036606d401488ff00d900a60d4802900d9010e0ae863704761b141d980a700fa052425c4029834e06a4012808d02ba06840d981332ac202b2007c1a1008606a40ac8029001d04fe18c8532825304a41754133800a4c3418540438002010c0da9449036e06840d4834b0a3e0564a6788408087068409e8505217219fc021411f8a3e468a058ca4d023e32c4058849f1959047e52680b1195a047cb448cb2823f293408f81b7193d047e526811f0612313a08fcaef149a0004289811f192602c465681dd26be2db443390b3052a0d6c1c48caf2a9631d4090c25b08c2133208fc1211962047c0978cb30a461adc0998caf0d1a132c17c4133824232c408f812f1966144c29186b7016232b40998c4f06762934000813d06022bbc278861f055a0f0c6554133824232c4099834315dd04ce00b8345029904be0588cad2d122932090c005149a048465980b12d1232b2090ccaf023e14b424e8322823f293424e847e81635b1c64f80b119662934b128c9300b231d4290811706be4bf485384cb195d02c60a680b11499034619b80168163034464f80b110ce04fc97b8caf023e32c43468146823f0344b3b8c9e81a302c4433813302420502058c13f027a42cc3fa90f1025e0d3c0588c9f0242034465780050d7e32c4ab680c1189e4f1c19d835110de21c45b68565072a1cb414e82a902da0c7412d85df18ea149422593cf098a10aa068c12f069e1864357954b18ea0db40688c4f06a22db2058d0b3025e0d3c3ec87f5027e4bdc657964d02660c24658956d189e318c346811f06a2285c5b6886f01a21f4c4168c7504d202c465540d181a215dc65541558a3a006a0a6c0011499051e50b8c62827f324c09f8caf08fe5ab40908879000a1ca40a0ccb126be2bba09fcc9308fe04fc6314133800a32bc0998c93000259dc6318c9f027f048409ac52309965aea099c13310fa20b40028caf18c600042ff9677193e11349eb8c85111a163c4828cab263a31d2099c005195e1abc30c836d189e318c00096770696327c577844d016a0cdc476412f8c32158c38a916b228e32bc65586b71926091c63a8525193e1384113800082431444631411f8a323212087c33d2645043617f82fd00e10426a8e83bc8033059c00c41038c7e273207fc025002103ee1688328814f08fc053827704fd03e60c681891d1103de2f1894680330dd400c80050125006618580f701f24d3400c40f786ea005c72d800125aa0dd4a5e80f7205a028207cc3750127028400b401986ea0004012800504ba0c2c82a8221045e04bc00b80f900322624104888880334434000809308d611e438380190cea517207cd6310126093a00cc0190002009444485c313120e94049801b02c903de00c851d023d028e16e80a32bbe432a079c1fd225e229a010c40d1f1a008481c40f190c624c465d40dda066051c81b40378146037414d80f1006e5a6c21c40f18146037414d8b49006d03b6260844308cd021e93c80dd0536021c3bb40eb81fa4702054c6bf072a019405440e980e20bf41d7401fa69a006c012801127b23c2c62e811f01d20d1caf4811f003631749ec80eb09223a240c68f1f003e3ca41258a0a81d73d540c98ec481d3006c5e040e5a1463d6c0c981891da2))) (q (q (ReplayFast.packedGroup 6 0x71c1fe889b0a824a2a010c02108f6001c032804d013601f425d812d003a00c401281bb03720dac2a08a510cba0f8c0ce8331080a551444d892880fb019404d8021097601f4003801d00da00c401281bb037216842a0865d14a101f68c0804d00ca008404d950706de4d8c173805a80cb007423d91290a0a15042f685e7004a196c0038a50809b0134132836b04110136003804d02fe00849668030809b05fc01093ab013606ec0dc84bb009a0ebc0748345075a09cc070404da05a024c04d8021037212ec00e830d0a82009403281bb009a0cb4a4390432a76163c197902d000e0362032c65d1bf50136003801d14a10086003801d14a20cd42a1853f11a244d200ec0650bce007429f9134803b01942f391350a821474010807d2b7a11ec296849d062a12ec9b19487297a541c00e8025112e013410287830022235c42a8897015e07bc0a8848f18ba0e5c10c9130803b541ca5e94870bc617a431f83e30b960bb486088cd045200440e8805b02fa05fc0c0839305ba03dc00e8a0f050e0314950401da512021c2a78e891e523cac00e8edc80cb008403e95bd0c7e11eca5e8065062a0cb425e84bb00621504a8394872a7e0d4c040950722623b94043864101fd021e7ac907f091e426a040cc5d02ca42a47b1848f211101960328021297a01f424e853f28ce150c86682dd213a3c4c85584250e55019601094bd00fa18fc28390cd2a3a037c01888f901c601f428390cd006202f431f88f900420b7489a851700ca433416193d90822349a018d51d219a11ec18a84bb29a21512010c47b0a0a10042f3863f2252432403e95bd0a7e0c5419684bb06c644aca9f8325011a0f1c00380bb0a7e150406b80251312225c3b8844f10c23c2c9d5818b020e1c8401883f5002e080416a802080fb0204003807d08f6026c86485050802150497880bb22aa11245224081800e290a03ec09b225101e61f680fd00e101a609e9594804717f4011405382160ba201bc49713d900d609e82cd0835001601b80011486291c014803511be24142d38053006e00145288a31148a184431783fb0866281cb008123004a4b4c20280b507da3b447138e8880a700a401a88df148e241452285ff089a22342888135007729241238a4e806f00ec1a4969514a200ec1a48a43007600141a48939027a0d2c97282a7006a1c340148511089a17fc09a8069041212140bf81d32712014c41e883b0f9e1e048598563069e449ca1990d7013a01e489c82310bea09cc503846f016a00dc209825304c20e3451783f9144d014e1a58029006a04f4153834900d208242928511026a17fc35780530c324b9400293d72b92163c2ca850f155e159c309828709f6283450881cd142901a628881350d5e0b148c4887d105a4f5c2ca8a8b054a2a1201dc029006a001449c9695027a1abc01d88bd0b4e01a403e809101020b14095964d0b9e165443d8ccf18a2184cb368247010d020601a80292d2a001449c803b00d201f404082cb19f1020601a80290d5e5a5400288bd0b4e02441238081196902462d581390c32189466f4087806a00a462f82c519f1020601480352d2a0d2c357919b10f6206c8ec910d07b901f60348029000a00d4b4a803b127237ec2918525188e311462585ff089a091c03e40698052001401a96950076169c45e8691127201a429185250102021c5218c5f18b6091c6328595297202fc42f834f06a220a42bb8b62810f00a41a59243221a02c2040c029006a1abc3868c6714a2325c63c8247217632d40b6861f1d8202c4309824506362dbc8a3887b10f258dc3d68a5e80d300a401a80052d2a00ec45e89390d5e01a46338a51120a31e41fd808111661c445b786152b26034c07640818b4e1baa034c029006a1864a15403b9272322462e8511189200ecb2696bb10fa1314265882d19024f5c2ca8a47044e321a01dc6af0a4614945238c8118de091c643859527ae20fc41d913d21660e1c8a483a32d66033a01ac035003614744d780692d2a000401d8a5680fb22346284069807601a45a58069007601f40008a1a80fb00ec01a8029069615749218b2e80d301a401a80290076090c03e834b0002295a03ed10d002e0cdc687924319e501a665f803b807646d4034800106965a2a034c035000a24e42aa8243005204b40348a512486291a034c61100d101ce1ae90b7246e18e41fd8a9f025a021ca1f8c6b198101a695780050c5a4fc4012881311961d84a4583ed014a17240d7825e807700ecb2b812e807746d40588001000a090c09692af0c261a9c886836b22e6204ca9c4035848600d401d80658002290a01dc34b2cae15740688cce806b090c01a8cd700760d2cb458a588077000452c403598da00d401d834b01a22b9201dc00100520d7401d8001146900ee5728a5102022d8a01ac611004a18b432b858f2d2a15f462e832f178225a45724029805240b40148035000a05546694029807600a40028a5280530014652803500020d241a596952cae4c346778cd300525a2c65d8d0d0bf202d468b844d06d21a6c1c8806919f63144b35824708ce3b3a01ac0350077001457940358076183400280b5006a595c0008a8f01020a7c0008337046a0c34091869f13be074c8a295d307d204b41cc40358076001401a8081000202ac8878aa4806b0cdc01a403b800a0cdc01d80350101) (ReplayFast.packedGroup 6 0x5a40d192fd04f20e842208999001a010e217804308222e5a01ec015036a002c01e803f802a002c00080c10ad219fc1f7892c807b068c1d08240805f06941b5831e805700640b4836b076e149a00dc01902d200fc00d8089043a266200dc0cb05d100569ac800b8376002c09b82070d92005429f81b7003600840028543004a00640b48011206a3d7c0a9802b108e015c36986d904523fd403d8fd903823e240688779050e076a015c0190a7e40d40028f5f02a600f42a1909d215613a4296885321260424a5f808b01461542005c021000a005429f85430a5a009400c816909e6002c1f783e7108e0044855909d206a3d7c8498127042e00aa00ac01b036e06ec29f85430a5a008400294bf01a6028c2a880152456037c05e8409082201f200dc021003500ae0a98852803714fc0128543000a006c022951d061a00bc0158074805f197448b8dfa805706ec0b483ef033a0ec411486d48037006c1b581b70376150c91580bb26824afc509802f0056035ca39874e803714fc0274019803614fc0dd83750032043426f804f800a013a00dc169010a03f41f58071060e02141f5939b01fa05a400d8070810b044404281010b99021600c8301010a0dd40b48111261e041c1b782ef143e035404891b3246e4b5c06d842e81230d9c04840d584724bac96b80d4812305a4987865d098a225465d8ab30122189c346820a810b044c1ba816902224c3c1b78115010a03bc13c805b286603ca08ac11302d20454046830709ed04560b787d0822705a408881bd06025182088c007020213b2083c3ef02d21b7c27b40bf817e24e2080c3010031036619c879280ef008402a8a4314a601dc5228101150a041c06c8a92820f1a3403996648203040403b8a450042290c02a8a53020e2922085c26502da048c1a08198820f5844436881b0fda1454307868d0dda1acc26484752cca49ec33a813d020e0adc8c28a3e820f39ac29f8e648203040403b8a450042294c02a868d14862a5c54485152cca03645544101948601dc52283f3004201543048a5302021454b088d4b072221bc3e98419016a2842080c077148a0084521805514a62a143468073142e59944378a9310524abc5128a4e80ef008452980550d1a290c22f8aab00ee1cbc03993410c1e521c50b840910da21c429f881b0eca04040838a85141e02d41a18ed51d8a3b440cd84a302da233c86481150285041e6a583911bee2842080ca9715de2a2442d954d016a163207cd0fd255e140a067c52d019d03de296802108fd03ae33192e081d304646284027a79e009cb2f40e7906a1e1caa640e5803e03fc1438b7081c708dc1a886270e2503863248a51149e292452280551016294a018c1b7004a4bf401840b7816e06dc05b86bb01b3009401840b78d7624e41ac80b70d821aec15f8a5300aa293c28991a51026294205bc0b70d76132c2638c8a81ab226c21740b7816e1b0c0ca86c3036e292205bc01f016e509436086c30a264d7c1a1886f0f0a03546ee835d174e466462f40d581aa02dc289935f10de20b429686c306ba03642ca87b500c62e6206cd4250d86325a06ac6bb0d86326205bc6c3013900de0129474800b00140dd90fe800b00940308037016e11fc0d2852d000900de06a816101b203ac218806d00320bf408680370b6a4e144908a5081b311fc296849702c24e1406040d788764a2c0ab921e81ab02dc0db80812a0e52d405b800f0002009415989e3013e02dea838431016d034e9a6804481a30acc16080192069011602288fa806f0fbc0b58070800b001401b40cf800a533202dc00500b5028600280a0819b001421340c5800a0bca060c00513d902fe00289d0815b001419f40ab800a1ec2052c0052cc5027e00294b0813b001464d4099800a2dca049c00518f902460028ab0810f001465e4081800a147a03ec0051a4d01ce002890880cb1174a8d405782d200fa018ca53148e00c40108a488063015c957835d14a2293ca5d80311489015e0028a55148e294c31693f11492290c3e08d4b0b1e195c307812e80ab001452a404581f23c7c0c98e90803f007c57681b7140d007e026801f0d8601148c28af0808b013400f9237008901360268aeb000e281a026c49d0099007e002801f15e22bd402a8044803f007c0028aeb15ea2b941e88ae7216e281a026c00515ee2bd457587eb15d101165738a0715d20014000813d15ea14b42fe8365156a219caed8aeb21e2598c15f84bf02da2b8c04f829d2c39006e00392d4800b006c0024033898e55ca014c10d00d9007ea808af2803706dc92a851d27b200a400d843d1cb6317401995d9003d00ce07284c90042317a00eca5711ca0074529868d0bfa1bd443390b32c9a00cc022804d1302292a022c68d0bfa1bd443390b3085a5932019ca530d1a17f437a886d10361fb40198a49148e22e441a954d082a28c2019ca530d1a17f437a886721665934437882d009a091c5258a4f0b2a469429895b2803b294c34685fd0dea219c859964d0ac621b440d87f90fda21bc41486ed003a291402282471146223c5208a4f067600cc02b863d143d01161fd82a114a629242918195148e011445c883510b6132423a954d0c7a28c408e85a30ab212ac1d190f908724d04066854111f6532406a401dac9a455c2928a49003a292a018c07310ba19fca3586392192)) (q (ReplayFast.packedGroup 6 0x1541668014808710ec638400d80420024000830100aa4bf401295070152005400182e9001606840da81b30346023c374904304f2003446680790876010a024c50700be012437b405580420404036405183d216ec12b404b80a20044060889703de128c05340498abe02aa022c451126100fe06294c509960c4200cc00b003100f61848008803b00740a58f830946424201dc0f70011006600c806c807301f40044037810200240d88031813e004a015c0010011008e30b85950045009e19883bc803f0264143801e804300241ab835b004a006c1a780110042186400f828716c2046c04c4021803e0a1c5ba401b86be002602a801b001200c4026836b0756005a00ec3a31b2a4e740a5401b80aa002400d801d00ed006e52b80090056006c01b8301114a09d4037802100e6291c004802b25ee04b41e08a4100aa17f41b28867216621bc0048875004e293c00f8a1f14920d3c2a4959122ae0fc4522863d1486032421c80b50a823b4a01bc05b0043295c004801b0072034c01d832f004200f45238055001200ac54088710eca146401b8a48807b002400d8039146100ee050801680730c0402e806f03ca0ec2010c0090706006e004802114ae006c523800900aa00ac01e80d30bfa0d9428c88710eca28c45248341006f1adc94f834f0215006e00480550056033401b80d3148e2a04518886d148202c400d8a48806f033402a8301148e02c452486511485009e02a811b140d00260048027009a016a004c00914ad009e0048a57255e009c03880bd004a292c02a8a4f14a61a3401b8039149228b442c87292482290a01cc02700e245f201bc58f0b26015c03380b0804f009c01b803900760164065403b8072009c5298a4b00aa00ec522851310a221c4396804b149100eeb3d8036807300dc0138a4b0c66294c02c8a45009a015452780690a0e046201bc055003a009e00480270ada295a013c03f004e1afc09e800907922992013c009007e2a4c09e8565053a1afc23d826b007e01540048697217205b406c8a1a8013292c02a870d001204f401c80370bfa291c34b850b2d8a1a2c4378871105a1cb400e803b14920c0414e8027148a42ec0b680d9003d00de01c8009149600dc02a8045148d00de09e8a47009202c400f8063006e2912031c0550d2e091c85d8a4f02da1aac06c806b14a5012602a8a470a161a5c186813d0e1a019c066801f26ee182c0ee823510da219c50f87ed103643c405d82a114a6551c0248a450ce2562485d40399482002409e8a4b00aa1c3415380cf148e1a5c03182a50072293c4c0919b10f21ca4068406380aa01163f58a4880771c3402a801d0d16159452440398102433201bc055003e083c521400980b601545188a4b060621c43b28867216621bc8f380cf0e1a00dc2918525148a018c041803b22d60d3c132816d0012284462f80b5021e2a12004c0450012287c00f82330071011623d826500aa007403a86bf008a22da041c247149101d600f8a4f0d9a02c2031ca4b14620d54132816d019e007c5218055060621c43b283412ca500de02a8a3114960c0c438872d10ce42cc43787d30682466c01b823d00c601d4522847700ce020c2ed803980aa007c52180390161020e8cd84070075018e06780550abe29245278247148a112c29c403780aa28c4525830310ce42cc8cd886f105a1e2c3c28341019e1a6437680370bfa18642af8d03052619a406b8a4501aa036c041825504a20a1c03193c10466114c04a81d703aa1694415873f0eea030c0fb40db942a091c50840d780aa17f4181886f105a207c092403780aa28c4525830310de1f4c01b8a4500eb007c8778a42806f035c02a8a3114960c0c43390b3233601d406a86270e221abc529803708e5035e02a8a3114960c0c43390b3080e189c50f40d59456091c51340d380aa1a6434b8a3681a34bec00f403f8c7e00fa015c2b5005501de03b802a819718fc07040c78c7e03b2060c63f01e102f6a80802a8013002401540bb860a00aa019c033005502de202802a8167031c01540ad8c7e1302052c63f1285017e31f805e806f00dc01540a385be00aa048c63f1341022e31f94e2811318fc1924087855a00aa042d2d3005501fea52802a80fb5a24015407b8c7e54da03ac62f005501c6316802a80cf183c01540658c7e170a02bc6570055014632e802a808b0c84022404f82e202b2026c0b722e100ce13e8064805732240198c9714a201341af84a902da57548d982bf25fa32ec043802b216e0004033856b18a62dbc9bb829d0c7500ce028804f00650146528804d216e00ac2908c78809f2944026835f0d661222019c02b098e11d4043850b0d2e00cc027880f0a6d013e376872901d6212a019c29d14a2021c015850b0d2e00040278313023a00cc9618811065e206c07390d31975013e528804d010e1fb44369617057e314a026c087005632fc3f5804d0166021a026cc97005614b452880a502da0c2465f808726ee219c34b8c5301c62dbc1ad80250242013463c860b0f2619b4aa34045855e1afc23d88eb21d2251403f403fa5fa0d6443b86bb01f211ec9ba92af098604b43b1403da9960d14a8382088057294407b8ca280371adc15140158cf60b4c028800480170014003800b020a24da002c00b09da00fc01e8005002a00040da800f0056006c0058003004a) (q (ReplayFast.packedGroup 5 0x6dc000400386020052000c00d0072000c00380050002069402d8029011a005a001c0030002003401c8375001600440098017001e016c00081f32a0e078200bc0010346001c04d893902e2003412b80b30066007464c8c5f18e20ae464e401380b600044b1957125aa060c0e281e900a500460bd8008800700ec001800f81025472001c05b027a0004006800903e606d40d981e3014601fa000c00900060004006837500160052001c00100220dd4005802b0566006401d8939001203fc02394c5001e004c26580a70575000601d8009000200ac9778011000e0014001801912fe00fc00b4019801200ac008800f036a261c1b7802e8003002400081b3001a009400880b7010a01e40f388cc802300ec0084013801e004c1b580368027003400a80010e6a031400b40118102018400480070022004ca1d81b106d6219200ac0870dd1004e00980118076013a006c03b001a004400a832f02760dac1ae92af28d65054072801b088a040c05283df2466003c00e801880370024006801506ea004409d804d127203741b5871f0bc60d74072941528d64abc012805b027a0acc007804b0112007404e8c71192a144c08c4015802a006c00840158022003400a924701c9005600a8016803302740118c94802b004400c800d002224e400a80930012007c29096250139007e00680110012589408b80bf214d0056008804d0676311c00891b30029006685b8008802b0034008804d1272144c19d80e880230054010809100120064001800d2a22068c0d281a1088a0094008808b292a02b4063808d2cd2007431a801f01ca317c101851312ce10bc5d34021800e002200cc0150122006200ac009002a003c01081b1010200c200cc0810a01005600481a3034a068400082b3001a24e400c8027004a001c0088097005a3e14787909f213600542518f59006a029ca5a80dc806b0acc00b806d05160b647ea402d8022112c01a83e30089006600481a50031009e00481a3034200b40138411097600d600e8042805b00240d28001005306d40144027801a24e400481a303420004159832f06ea037401691b9004e5474012800704ae012c1118049112100b600689390012068c94581a1000204f4159800d287e009431a802d09020ed41c086c700f600d4032804b01b900b60048007078100562518c990b4e03ea006c01501020024000813d001a010200ac05500160404004802d004a06d4004801500021ba44668257078e06cc03c800f05d204f4372857f0566003482181730e921e0c07f8333061e011c05787fe805b0054004800100aa002c07a837505d202e401686e9119a014200ac0090002) (ReplayFast.packedGroup 0 0x1e8009001a016c00380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31773 : (runProg 6 (evenMask 217) (s31773,get4 s31773 0) p31773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h64 h78 h80 h86 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s31773 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R (R Z7642 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z967 u91 91),Z4732,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5371,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2757 53),Z5856,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z167 68),Z3886,Z7810,(R u68 Z167 68)⟩,⟨Z1180,(R Z5010 u15 15),Z1180,Z1180⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R (R Z5464 u27 27) u91 91) u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2938 121),Z6739,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z387,(R Z4273 u106 106),Z387,Z387⟩,⟨(R u96 Z1433 96),(R Z5108 u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z5568,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3204,Z6992,Z3204,Z3204⟩⟩,⟨⟨(R u109 Z645 109),(R Z4489 u102 102),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u65 Z1689 65),Z5233,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z5732,Z2649,Z2649⟩,⟨Z3528,(R (R Z7264 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3783,(R (R Z7696 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R (R Z4925 u15 15) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1983,Z5398,Z1983,Z1983⟩,⟨(R u53 Z2818 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4101 u15 15),(R (R Z7842 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u57 Z1244 57),(R Z5041 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,(R (R Z5489 u27 27) u91 91),Z2194,Z2194⟩,⟨(R u121 Z2973 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z452 14),Z4310,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1479,(R Z5147 u86 86),Z1479,Z1479⟩,⟨Z2406,(R Z5658 u102 102),Z2406,Z2406⟩,⟨(R (R Z3263 u111 111) u125 125),Z7085,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u80 Z732 80),(R Z4555 u106 106),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5274 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2683,(R Z5754 u106 106),Z2683,Z2683⟩,⟨Z3570,Z7373,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,(R (R Z7740 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4952 u15 15) u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2028 u111 111),Z5416,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2878,(R (R Z6398 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z302 u15 15),(R Z4145 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1302,(R Z5064 u86 86),Z1302,Z1302⟩,⟨(R Z2240 u111 111),(R (R Z5506 u27 27) u91 91),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3036 121),Z6859,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4344 u27 27) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u14 Z1519 14),(R Z5182 u86 86),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u80 Z2495 80),(R Z5678 u102 102),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3384,(R (R Z7136 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z814 1),(R Z4583 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,(R (R (R Z5315 u27 27) u91 91) u102 102),Z1815,Z1815⟩,⟨Z2710,(R Z5778 u106 106),Z2710,Z2710⟩,⟨Z3641,(R (R Z7521 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3863,Z7769,(R u4 Z149 4)⟩,⟨Z1135,(R Z4973 u15 15),Z1135,Z1135⟩,⟨Z2066,(R (R (R Z5447 u27 27) u91 91) u102 102),Z2066,Z2066⟩,⟨(R u57 Z2914 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4196 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1334,(R Z5087 u86 86),Z1334,Z1334⟩,⟨Z2274,Z5539,Z2274,Z2274⟩,⟨(R Z3099 u128 128),Z6912,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z4382 u106 106),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1593,(R (R Z5208 u27 27) u91 91),Z1593,Z1593⟩,⟨Z2599,(R Z5702 u102 102),Z2599,Z2599⟩,⟨Z3454,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z892,Z4692,Z892,Z892⟩,⟨(R u68 Z1853 68),Z5336,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),Z5811,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3689,Z7568,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3756,Z7655,(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R (R Z4907 u15 15) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,(R Z5377 u106 106),Z1935,Z1935⟩,⟨(R u53 Z2761 53),Z5861,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4050 u15 15) u86 86),(R (R Z7817 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1198,(R (R Z5015 u15 15) u106 106),Z1198,Z1198⟩,⟨Z2145,(R (R (R Z5469 u27 27) u91 91) u106 106),Z2145,Z2145⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z6747 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4288,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1439 96),(R Z5114 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2359,Z5572,Z2359,Z2359⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7008 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4502 u102 102),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u65 Z1700 65),(R Z5253 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z5738,Z2661,Z2661⟩,⟨Z3534,(R (R Z7289 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R Z7702 u111 111),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R Z4930 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1995,Z5403,Z1995,Z1995⟩,⟨(R u53 Z2822 53),Z6145,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4119 u15 15),(R (R Z7848 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R Z5046 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,(R (R Z5493 u27 27) u91 91),Z2210,Z2210⟩,⟨(R u121 Z2979 121),Z6842,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4321 u27 27) u91 91) u102 102),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1497 u125 125),(R (R Z5153 u86 86) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2423 u15 15) u45 45),(R Z5662 u102 102),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3331,(R (R Z7094 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z737 80),(R Z4565 u106 106),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1789,Z5281,Z1789,Z1789⟩,⟨Z2693,(R Z5759 u106 106),Z2693,Z2693⟩,⟨Z3586,(R (R Z7391 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,Z7749,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R (R (R Z4957 u15 15) u27 27) u91 91),Z1087,Z1087⟩,⟨Z2033,(R (R (R Z5421 u27 27) u91 91) u106 106),Z2033,Z2033⟩,⟨(R Z2885 u64 64),Z6494,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z310,(R Z4165 u86 86),Z310,Z310⟩,⟨Z1313,(R Z5071 u86 86),Z1313,Z1313⟩,⟨Z2245,(R (R Z5522 u102 102) u106 106),Z2245,Z2245⟩,⟨Z3052,Z6869,Z3052,Z3052⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4350 u27 27) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1533,(R Z5187 u86 86),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5689 u102 102),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3390,Z7141,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),Z4609,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R (R Z5320 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,(R Z5783 u106 106),Z2716,Z2716⟩,⟨Z3647,Z7533,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,Z7776,(R u4 Z153 4)⟩,⟨Z1152,(R (R (R Z4992 u15 15) u102 102) u106 106),Z1152,Z1152⟩,⟨(R Z2078 u102 102),(R (R (R Z5451 u27 27) u91 91) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2920 57),(R (R Z6687 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4230,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,(R (R (R (R Z5092 u27 27) u86 86) u91 91) u106 106),Z1338,Z1338⟩,⟨Z2285,(R Z5544 u106 106),Z2285,Z2285⟩,⟨(R Z3103 u128 128),Z6957,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),Z4398,(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R u96 Z1634 96),(R (R Z5213 u27 27) u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2607,(R Z5707 u102 102),Z2607,Z2607⟩,⟨Z3488,Z7206,Z3488,Z3488⟩⟩,⟨⟨(R Z913 u86 86),Z4698,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1860 68),(R Z5354 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),Z5815,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3707,(R (R Z7587 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R (R Z7672 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z4912 u15 15) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1945,(R Z5381 u106 106),Z1945,Z1945⟩,⟨(R u117 Z2781 117),Z5866,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4062 u15 15) u27 27) u91 91),(R (R Z7826 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u96 Z1213 96),(R (R Z5019 u15 15) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2154,(R (R Z5474 u27 27) u91 91),Z2154,Z2154⟩,⟨(R u57 Z2949 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4294,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1450,(R (R Z5131 u86 86) u102 102),Z1450,Z1450⟩,⟨(R u14 Z2363 14),Z5581,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3232 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4513 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1729,(R Z5258 u106 106),Z1729,Z1729⟩,⟨Z2667,Z5745,Z2667,Z2667⟩,⟨Z3547,(R (R Z7319 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R (R Z7722 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1023,(R (R (R Z4937 u15 15) u27 27) u91 91),Z1023,Z1023⟩,⟨Z2002,Z5408,Z2002,Z2002⟩,⟨(R u117 Z2836 117),Z6206,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z237 14),(R Z4126 u86 86),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R Z1282 u91 91),(R Z5052 u15 15),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,(R (R Z5497 u27 27) u91 91),Z2224,Z2224⟩,⟨(R u57 Z3001 57),(R (R Z6847 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z493,(R (R (R Z4329 u27 27) u91 91) u106 106),Z493,Z493⟩,⟨Z1505,(R Z5160 u86 86),Z1505,Z1505⟩,⟨Z2459,(R (R Z5667 u102 102) u106 106),Z2459,Z2459⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩,⟨⟨(R Z757 u111 111),(R Z4570 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1797,Z5293,Z1797,Z1797⟩,⟨Z2699,(R Z5770 u106 106),Z2699,Z2699⟩,⟨Z3594,Z7492,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3840,(R (R Z7758 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,(R (R (R Z4962 u15 15) u27 27) u91 91),Z1098,Z1098⟩,⟨Z2047,(R (R Z5426 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2901,(R (R Z6565 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z322,(R Z4177 u86 86),Z322,Z322⟩,⟨Z1319,(R (R Z5076 u86 86) u102 102),Z1319,Z1319⟩,⟨Z2255,(R Z5528 u102 102),Z2255,Z2255⟩,⟨(R Z3075 u64 64),(R (R Z6877 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4361 u27 27) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,(R Z5192 u86 86),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5693 u102 102),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,Z7148,Z3422,Z3422⟩⟩,⟨⟨Z859,Z4673,Z859,Z859⟩,⟨(R u4 Z1831 4),(R (R Z5324 u27 27) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),(R Z5787 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3674,(R (R Z7545 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3878,(R (R Z7790 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1165,(R (R Z4999 u15 15) u102 102),Z1165,Z1165⟩,⟨(R Z2082 u102 102),(R (R Z5455 u27 27) u91 91),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2928 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4246,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1409,(R (R (R Z5098 u27 27) u86 86) u91 91),Z1409,Z1409⟩,⟨(R Z2291 u106 106),(R Z5549 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6970 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z607 14),Z4413,(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5219 u27 27) u91 91),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2611,(R Z5714 u106 106),Z2611,Z2611⟩,⟨Z3495,(R (R Z7247 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z917,Z4713,Z917,Z917⟩,⟨Z1871,(R Z5360 u102 102),Z1871,Z1871⟩,⟨(R u117 Z2747 117),Z5840,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3713,(R (R Z7604 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R Z4919 u15 15) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1949,Z5387,Z1949,Z1949⟩,⟨(R u53 Z2808 53),Z5872,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4080 u15 15),Z7835,(R u1 Z186 1)⟩,⟨(R u96 Z1228 96),(R Z5026 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2161,(R (R Z5478 u27 27) u91 91),Z2161,Z2161⟩,⟨(R u57 Z2953 57),(R (R Z6805 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4302,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,(R (R Z5136 u86 86) u102 102),Z1470,Z1470⟩,⟨(R u14 Z2367 14),Z5586,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7052 u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R u14 Z675 14) u16 16),Z4550,(R (R u14 Z675 14) u16 16),(R (R u14 Z675 14) u16 16)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5268 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2677,Z5749,Z2677,Z2677⟩,⟨Z3564,Z7356,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R (R Z7732 u64 64) u128 128),Z35⟩,⟨(R u53 Z1041 53),(R Z4945 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2024 u111 111),Z5412,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2846 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4134 u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1293,(R (R (R Z5058 u27 27) u86 86) u91 91),Z1293,Z1293⟩,⟨(R Z2236 u111 111),(R (R Z5502 u27 27) u91 91),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3013 57),Z6852,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4334 u27 27) u91 91),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1509,(R Z5164 u86 86),Z1509,Z1509⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5673 u102 102),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3359,Z7129,Z3359,Z3359⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z4577 u106 106),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1805,Z5306,Z1805,Z1805⟩,⟨Z2705,(R Z5774 u106 106),Z2705,Z2705⟩,⟨Z3613,Z7510,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3859,(R (R Z7765 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R (R Z4967 u15 15) u102 102),Z1129,Z1129⟩,⟨Z2055,(R (R Z5430 u27 27) u91 91),Z2055,Z2055⟩,⟨Z2908,Z6634,Z2908,Z2908⟩⟩,⟨⟨Z330,(R Z4186 u86 86),Z330,Z330⟩,⟨Z1328,(R Z5081 u86 86),Z1328,Z1328⟩,⟨Z2264,(R Z5532 u106 106),Z2264,Z2264⟩,⟨Z3092,Z6892,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4368 u27 27) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1583 96),Z5199,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2581,(R Z5697 u102 102),Z2581,Z2581⟩,⟨Z3428,(R (R Z7162 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z882,Z4682,Z882,Z882⟩,⟨(R u4 Z1837 4),(R Z5330 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z5804,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3680,(R (R Z7563 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,Z7803,(R u68 Z163 68)⟩,⟨Z1176,(R Z5003 u15 15),Z1176,Z1176⟩,⟨(R u57 Z2093 57),(R (R Z5460 u27 27) u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2933 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4257,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5103 u86 86) u102 102),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u109 Z2328 109),Z5555,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),(R (R Z6981 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z639,(R (R Z4473 u102 102) u106 106),Z639,Z639⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5226,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2635,Z5721,Z2635,Z2635⟩,⟨Z3503,(R Z7254 u111 111),Z3503,Z3503⟩⟩,⟨⟨(R Z942 u27 27),Z4725,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1909 117),Z5366,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,Z5846,Z2753,Z2753⟩,⟨Z3719,(R (R Z7632 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R Z7649 u111 111),(R u1 Z5 1)⟩,⟨(R Z968 u91 91),(R (R Z4904 u15 15) u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1929,(R Z5373 u106 106),Z1929,Z1929⟩,⟨(R u53 Z2758 53),Z5858,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z168 68),(R (R Z3915 u27 27) u91 91),(R (R Z7811 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1181,(R Z5011 u15 15),Z1181,Z1181⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2942 121),Z6740,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4274 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1435,(R Z5111 u86 86),Z1435,Z1435⟩,⟨(R (R u109 Z2346 109) u125 125),Z5569,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6999,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4493 u102 102),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z5248 u102 102) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z5735,Z2658,Z2658⟩,⟨Z3530,(R (R Z7277 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3784,Z7697,(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R Z4926 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,Z5399,Z1984,Z1984⟩,⟨(R u53 Z2819 53),Z6114,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4103 u15 15),(R (R Z7845 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u57 Z1253 57),(R Z5042 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2196,(R (R Z5490 u27 27) u91 91),Z2196,Z2196⟩,⟨(R u121 Z2974 121),Z6830,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z459 14),Z4312,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1487,(R (R Z5148 u86 86) u106 106),Z1487,Z1487⟩,⟨Z2407,(R Z5659 u102 102),Z2407,Z2407⟩,⟨Z3317,Z7086,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z733 80),(R Z4561 u106 106),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1765,(R Z5275 u106 106),Z1765,Z1765⟩,⟨Z2684,(R Z5755 u106 106),Z2684,Z2684⟩,⟨Z3581,(R (R Z7376 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,Z7744,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z4954 u15 15) u27 27) u91 91) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2029 u111 111),Z5417,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2880 u64 64),(R (R Z6446 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4149 u86 86) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1305,(R Z5066 u86 86),Z1305,Z1305⟩,⟨(R Z2241 u111 111),(R (R Z5507 u27 27) u91 91),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3037 121),Z6861,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z541,(R (R Z4345 u27 27) u91 91),Z541,Z541⟩,⟨(R u14 Z1520 14),(R Z5184 u86 86),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u80 Z2498 80),(R Z5679 u102 102),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3385,Z7137,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z819 1),(R Z4586 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1816,(R (R Z5316 u27 27) u91 91),Z1816,Z1816⟩,⟨Z2713,(R Z5780 u106 106),Z2713,Z2713⟩,⟨Z3642,(R (R Z7530 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3866,Z7770,(R u4 Z150 4)⟩,⟨Z1137,(R Z4977 u15 15),Z1137,Z1137⟩,⟨Z2073,(R (R (R Z5448 u27 27) u91 91) u102 102),Z2073,Z2073⟩,⟨(R u57 Z2916 57),(R Z6678 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4198,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1335,(R (R (R Z5088 u27 27) u86 86) u91 91),Z1335,Z1335⟩,⟨Z2275,Z5540,Z2275,Z2275⟩,⟨(R Z3100 u128 128),(R (R Z6916 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4393,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1595,(R (R (R Z5210 u27 27) u91 91) u102 102),Z1595,Z1595⟩,⟨Z2600,(R Z5704 u102 102),Z2600,Z2600⟩,⟨Z3455,(R (R Z7172 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z899,Z4693,Z899,Z899⟩,⟨(R u68 Z1854 68),Z5338,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z5812,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3690,Z7576,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R (R Z7659 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4909 u15 15) u86 86) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R Z5378 u106 106),Z1937,Z1937⟩,⟨(R u53 Z2762 53),Z5862,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4054 u15 15),Z7821,(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R (R Z5016 u15 15) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2147,(R (R (R Z5470 u27 27) u91 91) u106 106),Z2147,Z2147⟩,⟨Z2946,(R (R Z6763 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z418 65),Z4289,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1444 u91 91),(R (R Z5127 u86 86) u102 102),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2360,Z5573,Z2360,Z2360⟩,⟨(R Z3209 u125 125),(R (R Z7015 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4505 u102 102),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1706,(R Z5254 u102 102),Z1706,Z1706⟩,⟨Z2663,Z5741,Z2663,Z2663⟩,⟨Z3540,(R (R (R Z7291 u64 64) u111 111) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R (R Z7704 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z4932 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1998,Z5404,Z1998,Z1998⟩,⟨(R u117 Z2833 117),Z6149,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4122 u86 86),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R Z5048 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,(R (R Z5494 u27 27) u91 91),Z2213,Z2213⟩,⟨(R u121 Z2981 121),Z6843,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4322 u27 27) u91 91) u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1498 u125 125),(R (R Z5154 u86 86) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2425 u15 15) u45 45),(R (R Z5663 u102 102) u106 106),(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨Z3333,(R (R Z7106 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z739 80),(R Z4566 u106 106),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1790,Z5282,Z1790,Z1790⟩,⟨Z2694,(R Z5760 u106 106),Z2694,Z2694⟩,⟨Z3589,(R (R Z7394 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R Z7751 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R (R (R Z4959 u15 15) u27 27) u91 91),Z1088,Z1088⟩,⟨Z2038,(R (R Z5422 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2892,(R (R Z6530 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z315,(R Z4166 u86 86),Z315,Z315⟩,⟨Z1314,(R Z5072 u86 86),Z1314,Z1314⟩,⟨Z2248,(R Z5523 u102 102),Z2248,Z2248⟩,⟨Z3072,Z6870,Z3072,Z3072⟩⟩,⟨⟨Z546,(R (R Z4354 u27 27) u91 91),Z546,Z546⟩,⟨(R u96 Z1539 96),(R Z5189 u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5690 u102 102),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3413,(R Z7142 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z845 65),Z4620,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),(R (R Z5321 u27 27) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2717,(R Z5784 u106 106),Z2717,Z2717⟩,⟨Z3651,Z7534,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R Z7784 u111 111),(R u4 Z154 4)⟩,⟨Z1158,(R (R Z4995 u15 15) u102 102),Z1158,Z1158⟩,⟨(R Z2079 u102 102),(R (R (R Z5452 u27 27) u91 91) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2921 57),(R (R Z6697 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4234,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1339,(R (R (R Z5093 u27 27) u86 86) u91 91),Z1339,Z1339⟩,⟨Z2287,(R Z5545 u106 106),Z2287,Z2287⟩,⟨(R Z3104 u128 128),(R (R Z6958 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4405,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R Z5215 u27 27) u91 91),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2608,(R Z5708 u106 106),Z2608,Z2608⟩,⟨Z3489,(R (R Z7214 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z914,Z4701,Z914,Z914⟩,⟨(R u68 Z1862 68),(R Z5356 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),Z5816,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3708,(R (R Z7596 u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R (R Z7677 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z4915 u15 15) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1946,Z5383,Z1946,Z1946⟩,⟨(R u117 Z2784 117),Z5867,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4064 u15 15) u27 27) u91 91),(R (R Z7829 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u96 Z1216 96),(R (R Z5020 u15 15) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2157,(R (R Z5475 u27 27) u91 91),Z2157,Z2157⟩,⟨(R u57 Z2950 57),Z6796,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4297,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1458,(R (R Z5133 u86 86) u102 102),Z1458,Z1458⟩,⟨(R u14 Z2364 14),Z5582,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3233 u64 64),(R (R Z7033 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4514 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1734,Z5259,Z1734,Z1734⟩,⟨Z2668,Z5746,Z2668,Z2668⟩,⟨Z3548,(R (R Z7342 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,(R (R Z7726 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R Z4938 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2004,Z5409,Z2004,Z2004⟩,⟨(R u117 Z2843 117),Z6214,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z243 14),(R (R (R Z4129 u27 27) u86 86) u91 91),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1288,(R Z5053 u15 15),Z1288,Z1288⟩,⟨Z2225,(R (R Z5498 u27 27) u91 91),Z2225,Z2225⟩,⟨(R u57 Z3002 57),Z6848,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R (R Z4330 u27 27) u91 91) u106 106),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u14 Z1506 14),(R Z5161 u86 86),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2475 u64 64),(R (R Z5668 u102 102) u106 106),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3353,(R (R Z7117 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4573 u106 106),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1799,Z5302,Z1799,Z1799⟩,⟨Z2700,(R Z5771 u106 106),Z2700,Z2700⟩,⟨Z3595,(R (R Z7500 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3841,(R Z7760 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,(R (R (R Z4963 u15 15) u27 27) u91 91),Z1099,Z1099⟩,⟨Z2050,(R (R Z5427 u27 27) u91 91),Z2050,Z2050⟩,⟨Z2904,(R (R Z6566 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z327,(R Z4178 u86 86),Z327,Z327⟩,⟨Z1325,(R Z5077 u86 86),Z1325,Z1325⟩,⟨Z2256,(R Z5529 u102 102),Z2256,Z2256⟩,⟨Z3086,(R (R Z6880 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4362 u27 27) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z5193 u27 27) u91 91),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5694 u102 102),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,Z7150,Z3424,Z3424⟩⟩,⟨⟨Z864,Z4674,Z864,Z864⟩,⟨(R u4 Z1833 4),(R (R Z5325 u27 27) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),(R Z5788 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,Z7553,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,(R (R Z7793 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1167,(R (R Z5000 u15 15) u102 102),Z1167,Z1167⟩,⟨Z2083,(R (R Z5457 u27 27) u91 91),Z2083,Z2083⟩,⟨(R u57 Z2929 57),Z6718,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4250,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1410,(R (R (R Z5099 u27 27) u86 86) u91 91),Z1410,Z1410⟩,⟨(R Z2292 u106 106),(R Z5550 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3158,Z6972,Z3158,Z3158⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z4414,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u96 Z1643 96),(R (R Z5220 u27 27) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2613,(R Z5715 u106 106),Z2613,Z2613⟩,⟨Z3496,Z7248,Z3496,Z3496⟩⟩,⟨⟨(R Z938 u27 27),Z4717,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1874 53),(R Z5361 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),Z5842,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3715,(R (R Z7622 u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R (R Z7687 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R Z4920 u15 15) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1950,Z5388,Z1950,Z1950⟩,⟨(R u53 Z2809 53),Z5990,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4082 u15 15) u106 106),(R (R Z7836 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R Z1231 u86 86),(R Z5027 u15 15),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2162,(R (R Z5479 u27 27) u91 91),Z2162,Z2162⟩,⟨(R u57 Z2954 57),Z6809,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z436,Z4303,Z436,Z436⟩,⟨Z1471,(R (R Z5137 u86 86) u102 102),Z1471,Z1471⟩,⟨(R u14 Z2368 14),(R (R Z5653 u102 102) u106 106),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7060,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R u14 Z676 14) u16 16),Z4552,(R (R u14 Z676 14) u16 16),(R (R u14 Z676 14) u16 16)⟩,⟨(R Z1761 u102 102),(R Z5270 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2679,Z5750,Z2679,Z2679⟩,⟨Z3566,(R (R Z7361 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,Z7735,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4949 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2025 u111 111),Z5413,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2847 117),Z6354,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R Z4136 u86 86),(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨Z1296,(R (R Z5061 u86 86) u102 102),Z1296,Z1296⟩,⟨(R Z2237 u111 111),(R (R Z5503 u27 27) u91 91),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3026 121),(R Z6853 u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z523,(R (R Z4341 u27 27) u91 91),Z523,Z523⟩,⟨(R u14 Z1510 14),(R Z5175 u86 86),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5674 u102 102),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3373,Z7131,Z3373,Z3373⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4578 u106 106),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1808,Z5308,Z1808,Z1808⟩,⟨Z2706,(R Z5775 u106 106),Z2706,Z2706⟩,⟨Z3620,(R (R Z7511 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3860,(R Z7766 u111 111),(R u4 Z145 4)⟩,⟨Z1130,(R Z4968 u15 15),Z1130,Z1130⟩,⟨Z2056,(R (R (R Z5443 u27 27) u91 91) u102 102),Z2056,Z2056⟩,⟨(R Z2909 u128 128),(R Z6642 u111 111),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z332,(R Z4188 u86 86),Z332,Z332⟩,⟨Z1329,(R Z5084 u86 86),Z1329,Z1329⟩,⟨Z2266,Z5535,Z2266,Z2266⟩,⟨Z3093,Z6899,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R Z4373 u102 102),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨(R u96 Z1587 96),Z5201,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2582,(R Z5699 u102 102),Z2582,Z2582⟩,⟨Z3430,(R (R Z7166 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z885,Z4683,Z885,Z885⟩,⟨(R u4 Z1838 4),Z5331,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z5806,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3682,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,Z7804,(R u68 Z164 68)⟩,⟨Z1177,(R Z5005 u15 15),Z1177,Z1177⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5461 u27 27) u91 91),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2934 121),Z6735,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),Z4258,(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨(R Z1420 u32 32),(R Z5104 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u109 Z2330 109),Z5556,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3182 u64 64),Z6983,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4474 u102 102) u106 106),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5228,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2639,Z5722,Z2639,Z2639⟩,⟨Z3505,(R (R Z7256 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨Z956,Z4726,Z956,Z956⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5368,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2754 53),Z5851,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3725,Z7634,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R (R Z7651 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z969 u91 91),(R (R Z4905 u15 15) u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,(R Z5375 u106 106),Z1931,Z1931⟩,⟨(R u53 Z2759 53),Z5859,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z3935 u106 106),(R (R Z7814 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1182,(R (R Z5012 u15 15) u106 106),Z1182,Z1182⟩,⟨Z2138,(R (R (R Z5467 u27 27) u91 91) u106 106),Z2138,Z2138⟩,⟨(R u121 Z2943 121),Z6744,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4275 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1436,(R Z5112 u86 86),Z1436,Z1436⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z5570,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7000 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4497 u102 102),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1694 65),(R Z5249 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z5736,Z2659,Z2659⟩,⟨Z3531,(R (R Z7282 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,Z7698,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z4927 u15 15) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1986,Z5401,Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z6126,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4106 u15 15),(R Z7846 u111 111),(R u65 Z213 65)⟩,⟨(R u57 Z1254 57),(R Z5044 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,(R (R Z5491 u27 27) u91 91),Z2198,Z2198⟩,⟨(R u121 Z2976 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z464,(R (R Z4314 u27 27) u91 91),Z464,Z464⟩,⟨(R Z1495 u125 125),(R (R Z5150 u86 86) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2409,(R Z5660 u102 102),Z2409,Z2409⟩,⟨Z3319,Z7087,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z734 80),(R Z4562 u106 106),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1782,(R Z5276 u106 106),Z1782,Z1782⟩,⟨Z2690,(R Z5757 u106 106),Z2690,Z2690⟩,⟨Z3583,(R (R Z7382 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3831,Z7746,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1081,(R (R (R Z4955 u15 15) u27 27) u91 91),Z1081,Z1081⟩,⟨Z2030,(R (R (R Z5419 u27 27) u91 91) u102 102),Z2030,Z2030⟩,⟨(R Z2881 u64 64),Z6454,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z304,(R (R Z4150 u86 86) u106 106),Z304,Z304⟩,⟨Z1310,(R Z5069 u86 86),Z1310,Z1310⟩,⟨Z2242,(R (R Z5508 u27 27) u91 91),Z2242,Z2242⟩,⟨(R u121 Z3039 121),(R (R Z6862 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4346 u27 27) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1527 96),(R Z5185 u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5687 u102 102),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3386,Z7138,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z823 1),Z4601,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1817,Z1817⟩,⟨Z2714,(R Z5781 u106 106),Z2714,Z2714⟩,⟨Z3644,Z7531,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3868,(R Z7773 u111 111),(R u4 Z151 4)⟩,⟨Z1146,(R Z4978 u15 15),Z1146,Z1146⟩,⟨Z2076,(R (R (R Z5449 u27 27) u91 91) u102 102),Z2076,Z2076⟩,⟨(R u57 Z2917 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4214 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1336,(R (R (R (R Z5090 u27 27) u86 86) u91 91) u102 102),Z1336,Z1336⟩,⟨Z2276,Z5541,Z2276,Z2276⟩,⟨(R Z3101 u128 128),(R (R Z6931 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4396,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1599,(R (R Z5211 u27 27) u91 91),Z1599,Z1599⟩,⟨Z2602,(R Z5705 u102 102),Z2602,Z2602⟩,⟨Z3456,Z7179,Z3456,Z3456⟩⟩,⟨⟨Z905,Z4694,Z905,Z905⟩,⟨(R u68 Z1857 68),Z5339,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),Z5813,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3691,(R (R Z7577 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,Z7661,(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R (R Z4910 u15 15) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,(R Z5379 u106 106),Z1939,Z1939⟩,⟨(R u53 Z2763 53),Z5864,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4058 u15 15),(R (R Z7822 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),(R (R Z5017 u15 15) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2149,(R (R (R Z5471 u27 27) u91 91) u106 106),Z2149,Z2149⟩,⟨(R u57 Z2947 57),Z6767,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4290,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R (R (R Z5128 u86 86) u102 102) u106 106),Z1447,Z1447⟩,⟨(R u14 Z2361 14),Z5574,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3211,(R (R Z7021 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z661 14),(R Z4510 u102 102),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1712,(R Z5256 u102 102),Z1712,Z1712⟩,⟨Z2665,Z5742,Z2665,Z2665⟩,⟨Z3545,(R (R Z7292 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,(R (R Z7711 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z4935 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2000,Z5405,Z2000,Z2000⟩,⟨(R u117 Z2834 117),(R (R Z6165 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z225,(R Z4124 u86 86),(R (R Z7851 u64 64) u128 128),Z225⟩,⟨(R u121 Z1279 121),(R Z5050 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R (R Z5495 u27 27) u91 91),Z2219,Z2219⟩,⟨Z2999,Z6844,Z2999,Z2999⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4326 u27 27) u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1499 u125 125),(R (R Z5155 u86 86) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,(R (R Z5665 u102 102) u106 106),Z2454,Z2454⟩,⟨Z3337,Z7108,Z3337,Z3337⟩⟩,⟨⟨Z742,(R Z4567 u106 106),Z742,Z742⟩,⟨Z1793,Z5283,Z1793,Z1793⟩,⟨Z2697,(R Z5768 u106 106),Z2697,Z2697⟩,⟨Z3591,(R (R (R Z7396 u64 64) u111 111) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R (R Z7753 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,(R (R (R Z4960 u15 15) u27 27) u91 91),Z1090,Z1090⟩,⟨Z2044,(R (R Z5424 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2895,Z6538,Z2895,Z2895⟩⟩,⟨⟨Z317,(R Z4169 u86 86),Z317,Z317⟩,⟨Z1315,(R (R (R Z5073 u27 27) u86 86) u91 91),Z1315,Z1315⟩,⟨Z2249,(R Z5525 u102 102),Z2249,Z2249⟩,⟨(R Z3073 u64 64),(R Z6871 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4358 u27 27) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5190 u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5691 u102 102),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,(R (R Z7144 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z849 65),Z4653,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),(R (R Z5322 u27 27) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2718,(R Z5785 u106 106),Z2718,Z2718⟩,⟨Z3671,(R Z7536 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R (R Z7786 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1161,(R (R Z4997 u15 15) u102 102),Z1161,Z1161⟩,⟨(R Z2080 u102 102),(R (R (R Z5453 u27 27) u91 91) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2922 57),(R (R Z6698 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4238,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1340,(R (R (R Z5095 u27 27) u86 86) u91 91),Z1340,Z1340⟩,⟨(R Z2289 u106 106),(R Z5547 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6961,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z599,Z4406,Z599,Z599⟩,⟨(R u96 Z1637 96),(R (R Z5216 u27 27) u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2609,(R Z5710 u106 106),Z2609,Z2609⟩,⟨Z3491,Z7220,Z3491,Z3491⟩⟩,⟨⟨(R Z915 u86 86),Z4705,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1863 68),(R Z5357 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),Z5838,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3710,Z7597,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R (R Z7681 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u4 Z986 4),(R (R Z4916 u15 15) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1947,Z5385,Z1947,Z1947⟩,⟨Z2806,Z5868,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z181 1),(R Z4066 u15 15),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u1 Z181 1)⟩,⟨(R u96 Z1217 96),(R Z5022 u15 15),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2158,(R (R Z5476 u27 27) u91 91),Z2158,Z2158⟩,⟨(R u57 Z2951 57),Z6797,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4298,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1459,(R (R Z5134 u86 86) u102 102),Z1459,Z1459⟩,⟨Z2365,Z5584,Z2365,Z2365⟩,⟨(R Z3235 u64 64),(R (R (R Z7035 u64 64) u111 111) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z671 14),Z4529,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1735,Z5266,Z1735,Z1735⟩,⟨Z2671,Z5747,Z2671,Z2671⟩,⟨Z3550,Z7344,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R (R Z7729 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R (R Z4940 u15 15) u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2007,Z5410,Z2007,Z2007⟩,⟨(R u117 Z2844 117),(R Z6222 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z248 14),(R (R (R Z4130 u27 27) u86 86) u91 91),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1290,(R Z5054 u15 15),Z1290,Z1290⟩,⟨Z2230,(R (R Z5499 u27 27) u91 91),Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z6849,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4332 u27 27) u91 91) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1507,(R Z5162 u86 86),Z1507,Z1507⟩,⟨(R Z2476 u16 16),(R (R Z5669 u102 102) u106 106),(R Z2476 u16 16),(R Z2476 u16 16)⟩,⟨Z3355,Z7120,Z3355,Z3355⟩⟩,⟨⟨(R u96 (R u80 Z792 80) 96),(R Z4574 u106 106),(R u96 (R u80 Z792 80) 96),(R u96 (R u80 Z792 80) 96)⟩,⟨Z1802,Z5303,Z1802,Z1802⟩,⟨Z2703,(R Z5772 u106 106),Z2703,Z2703⟩,⟨Z3596,Z7501,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,Z7761,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R (R (R Z4964 u15 15) u27 27) u91 91),Z1100,Z1100⟩,⟨Z2052,(R (R Z5428 u27 27) u91 91),Z2052,Z2052⟩,⟨(R Z2906 u128 128),(R (R Z6598 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z328,(R Z4181 u86 86),Z328,Z328⟩,⟨Z1326,(R (R Z5078 u86 86) u106 106),Z1326,Z1326⟩,⟨Z2258,(R Z5530 u102 102),Z2258,Z2258⟩,⟨Z3087,(R (R (R Z6882 u64 64) u111 111) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4364 u27 27) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1581 96),Z5194,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2560,(R Z5695 u102 102),Z2560,Z2560⟩,⟨Z3425,(R (R Z7151 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z869,Z4678,Z869,Z869⟩,⟨(R u4 Z1834 4),(R (R Z5326 u27 27) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z5800,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3677,(R (R Z7556 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u68 Z161 68)⟩,⟨Z1169,(R (R Z5001 u15 15) u102 102),Z1169,Z1169⟩,⟨(R u57 Z2086 57),(R (R Z5458 u27 27) u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),Z6719,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R (R Z4253 u27 27) u91 91),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5100 u27 27) u86 86) u91 91),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2293,Z5552,Z2293,Z2293⟩,⟨(R Z3179 u64 64),Z6976,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z637,Z4418,Z637,Z637⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5221 u27 27) u91 91),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2623,(R Z5716 u106 106),Z2623,Z2623⟩,⟨Z3498,Z7250,Z3498,Z3498⟩⟩,⟨⟨Z940,Z4718,Z940,Z940⟩,⟨(R u53 Z1877 53),(R Z5362 u102 102),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2751 117),Z5843,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3716,(R (R Z7629 u64 64) u128 128),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7688,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R Z4921 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1977,Z5389,Z1977,Z1977⟩,⟨(R u53 Z2810 53),(R (R Z6025 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4088 u15 15),(R (R Z7839 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1235,(R Z5028 u15 15),Z1235,Z1235⟩,⟨Z2189,(R (R Z5480 u27 27) u91 91),Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z6819,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,Z4306,Z440,Z440⟩,⟨Z1472,(R (R Z5138 u86 86) u106 106),Z1472,Z1472⟩,⟨(R u109 Z2377 109),(R Z5654 u102 102),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7066,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4553 u106 106),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R Z1762 u106 106),(R Z5271 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,Z5751,Z2680,Z2680⟩,⟨Z3568,Z7366,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,(R Z7738 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4950 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2026,Z5414,Z2026,Z2026⟩,⟨(R u117 Z2848 117),Z6358,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R (R Z4141 u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨Z1299,(R Z5062 u86 86),Z1299,Z1299⟩,⟨(R Z2238 u111 111),(R (R Z5504 u27 27) u91 91),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3027 121),(R (R Z6855 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z526,(R (R Z4342 u27 27) u91 91),Z526,Z526⟩,⟨(R u14 Z1517 14),(R Z5176 u86 86),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2491,(R Z5676 u102 102),Z2491,Z2491⟩,⟨Z3375,Z7132,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z4579 u106 106),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1813,Z5309,Z1813,Z1813⟩,⟨Z2707,(R Z5776 u106 106),Z2707,Z2707⟩,⟨Z3635,Z7513,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u4 Z147 4)⟩,⟨Z1132,(R (R Z4969 u15 15) u106 106),Z1132,Z1132⟩,⟨Z2062,(R (R (R (R Z5444 u27 27) u91 91) u102 102) u106 106),Z2062,Z2062⟩,⟨(R Z2910 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z333,Z4190,Z333,Z333⟩,⟨Z1330,(R Z5085 u86 86),Z1330,Z1330⟩,⟨Z2267,Z5536,Z2267,Z2267⟩,⟨Z3094,(R (R Z6900 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z580 68),(R Z4374 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1588 96),Z5204,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2583,(R Z5700 u102 102),Z2583,Z2583⟩,⟨Z3441,Z7168,Z3441,Z3441⟩⟩,⟨⟨Z887,Z4689,Z887,Z887⟩,⟨(R u68 Z1848 68),Z5333,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z5807,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3683,(R (R Z7566 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,Z7806,(R u68 Z165 68)⟩,⟨Z1178,(R Z5006 u15 15),Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R (R Z5462 u27 27) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z6736,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R Z4265 u102 102),(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨(R u96 Z1431 96),(R (R Z5105 u86 86) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5558,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3183,Z6990,Z3183,Z3183⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4476 u102 102) u106 106),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1659,Z5229,Z1659,Z1659⟩,⟨Z2647,Z5723,Z2647,Z2647⟩,⟨Z3506,Z7257,Z3506,Z3506⟩⟩,⟨⟨(R Z964 u91 91),Z4728,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1913 117),Z5369,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),Z5852,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3727,Z7637,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3754,Z7652,(R u1 Z9 1)⟩,⟨Z970,(R (R (R (R Z4906 u15 15) u27 27) u86 86) u91 91),Z970,Z970⟩,⟨Z1933,(R Z5376 u106 106),Z1933,Z1933⟩,⟨(R u53 Z2760 53),Z5860,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3963,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u68 Z170 68)⟩,⟨Z1186,(R (R Z5014 u15 15) u106 106),Z1186,Z1186⟩,⟨Z2140,(R (R (R Z5468 u27 27) u91 91) u106 106),Z2140,Z2140⟩,⟨(R u121 Z2944 121),Z6746,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4286,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1438 96),(R Z5113 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2348,Z5571,Z2348,Z2348⟩,⟨(R (R Z3207 u125 125) u128 128),Z7007,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4501 u102 102),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u65 Z1698 65),(R Z5252 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z5737,Z2660,Z2660⟩,⟨Z3533,(R (R Z7286 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,Z7699,(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R Z4928 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1988,Z5402,Z1988,Z1988⟩,⟨(R u53 Z2821 53),Z6130,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4109 u15 15),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R Z5045 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,(R (R Z5492 u27 27) u91 91),Z2207,Z2207⟩,⟨(R u121 Z2977 121),Z6839,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4316 u27 27) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1496 u125 125),(R (R Z5152 u86 86) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2418,(R Z5661 u102 102),Z2418,Z2418⟩,⟨Z3325,Z7091,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z736 80),(R Z4563 u106 106),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1787,Z5280,Z1787,Z1787⟩,⟨Z2691,(R Z5758 u106 106),Z2691,Z2691⟩,⟨Z3585,(R (R Z7387 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,(R (R Z7747 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,(R (R (R (R Z4956 u15 15) u27 27) u91 91) u106 106),Z1082,Z1082⟩,⟨Z2032,(R (R Z5420 u27 27) u91 91),Z2032,Z2032⟩,⟨(R Z2883 u64 64),(R (R Z6490 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4161 u86 86),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1311,(R Z5070 u86 86),Z1311,Z1311⟩,⟨Z2243,(R Z5521 u102 102),Z2243,Z2243⟩,⟨(R Z3050 u91 91),(R (R Z6868 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4348 u27 27) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1530 96),(R Z5186 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5688 u102 102),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3388,Z7139,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),Z4604,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R (R Z5318 u27 27) u91 91),Z1818,Z1818⟩,⟨Z2715,(R Z5782 u106 106),Z2715,Z2715⟩,⟨Z3645,Z7532,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R (R Z7775 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1151,(R (R Z4991 u15 15) u102 102),Z1151,Z1151⟩,⟨(R Z2077 u102 102),(R (R (R Z5450 u27 27) u91 91) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2918 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4220,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,(R (R (R Z5091 u27 27) u86 86) u91 91),Z1337,Z1337⟩,⟨Z2278,(R Z5542 u106 106),Z2278,Z2278⟩,⟨Z3102,Z6950,Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),Z4397,(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u96 Z1633 96),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2606,(R Z5706 u102 102),Z2606,Z2606⟩,⟨Z3458,(R (R Z7187 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R Z911 u86 86),Z4697,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1859 68),(R Z5352 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),Z5814,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3692,Z7586,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R (R Z7666 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4911 u15 15) u86 86) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,(R Z5380 u106 106),Z1942,Z1942⟩,⟨(R u117 Z2780 117),Z5865,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4061 u15 15) u27 27) u91 91),(R Z7824 u111 111),(R u68 Z174 68)⟩,⟨(R Z1208 u32 32),(R (R Z5018 u15 15) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2151,(R (R (R Z5472 u27 27) u91 91) u106 106),Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z6777,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4291,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1448,(R (R Z5129 u86 86) u102 102),Z1448,Z1448⟩,⟨Z2362,Z5576,Z2362,Z2362⟩,⟨Z3231,(R (R Z7026 u64 64) u128 128),Z3231,Z3231⟩⟩,⟨⟨(R u14 Z662 14),(R Z4512 u102 102),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1726,(R Z5257 u102 102),Z1726,Z1726⟩,⟨Z2666,Z5744,Z2666,Z2666⟩,⟨Z3546,Z7310,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,Z7719,(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z4936 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2001,Z5407,Z2001,Z2001⟩,⟨(R u117 Z2835 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z228,(R Z4125 u86 86),(R (R (R Z7852 u64 64) u111 111) u128 128),Z228⟩,⟨(R u121 Z1280 121),(R Z5051 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,(R (R Z5496 u27 27) u91 91),Z2223,Z2223⟩,⟨(R u57 Z3000 57),(R Z6845 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4328 u27 27) u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1500,(R (R Z5156 u86 86) u106 106),Z1500,Z1500⟩,⟨Z2456,(R (R Z5666 u102 102) u106 106),Z2456,Z2456⟩,⟨Z3341,Z7109,Z3341,Z3341⟩⟩,⟨⟨Z745,(R Z4569 u106 106),Z745,Z745⟩,⟨Z1796,Z5292,Z1796,Z1796⟩,⟨Z2698,(R Z5769 u106 106),Z2698,Z2698⟩,⟨Z3593,(R (R Z7397 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3839,(R Z7756 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,(R (R (R Z4961 u15 15) u27 27) u91 91),Z1093,Z1093⟩,⟨Z2046,(R (R Z5425 u27 27) u91 91),Z2046,Z2046⟩,⟨Z2898,Z6546,Z2898,Z2898⟩⟩,⟨⟨Z321,(R Z4173 u86 86),Z321,Z321⟩,⟨Z1317,(R Z5074 u86 86),Z1317,Z1317⟩,⟨Z2254,(R Z5526 u102 102),Z2254,Z2254⟩,⟨(R Z3074 u64 64),(R (R Z6873 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4359 u27 27) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1553,(R Z5191 u86 86),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5692 u102 102),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3420,Z7146,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z851 65),Z4665,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1828 4),(R (R Z5323 u27 27) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),(R Z5786 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3672,(R (R Z7538 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,Z7789,(R u4 Z158 4)⟩,⟨Z1163,(R (R Z4998 u15 15) u102 102),Z1163,Z1163⟩,⟨Z2081,(R (R (R Z5454 u27 27) u91 91) u106 106),Z2081,Z2081⟩,⟨(R u57 Z2927 57),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),Z4242,(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1394,(R (R (R Z5096 u27 27) u86 86) u91 91),Z1394,Z1394⟩,⟨(R Z2290 u106 106),(R Z5548 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6969,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z605 14),Z4410,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R Z5218 u27 27) u91 91),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2610,(R Z5713 u106 106),Z2610,Z2610⟩,⟨Z3493,(R (R Z7237 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R Z916 u86 86),Z4708,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1864 68),(R Z5359 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),Z5839,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3712,Z7599,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R (R Z7684 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R (R Z4918 u15 15) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1948,Z5386,Z1948,Z1948⟩,⟨(R u53 Z2807 53),Z5871,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4073 u15 15) u102 102),(R Z7834 u111 111),(R u1 Z182 1)⟩,⟨(R u96 Z1226 96),(R Z5023 u15 15),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2159,(R (R Z5477 u27 27) u91 91),Z2159,Z2159⟩,⟨(R u57 Z2952 57),Z6798,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4301,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,(R (R Z5135 u86 86) u102 102),Z1469,Z1469⟩,⟨(R u14 Z2366 14),Z5585,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3237,(R (R Z7036 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u14 Z672 14),Z4533,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1736,Z5267,Z1736,Z1736⟩,⟨Z2675,Z5748,Z2675,Z2675⟩,⟨Z3563,(R (R Z7352 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R (R Z4942 u15 15) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2010,Z5411,Z2010,Z2010⟩,⟨(R u117 Z2845 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z251,(R Z4133 u86 86),Z251,Z251⟩,⟨Z1291,(R Z5057 u86 86),Z1291,Z1291⟩,⟨Z2235,(R (R Z5500 u27 27) u91 91),Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z6851,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4333 u27 27) u91 91),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u14 Z1508 14),(R Z5163 u86 86),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5671 u102 102) u106 106),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3357,(R (R Z7127 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4576 u106 106),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1803,Z5305,Z1803,Z1803⟩,⟨Z2704,(R Z5773 u106 106),Z2704,Z2704⟩,⟨Z3611,Z7506,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3858,(R (R Z7762 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R (R (R Z4965 u15 15) u27 27) u91 91),Z1101,Z1101⟩,⟨Z2053,(R (R Z5429 u27 27) u91 91),Z2053,Z2053⟩,⟨(R Z2907 u128 128),(R (R Z6626 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z329,(R Z4182 u86 86),Z329,Z329⟩,⟨Z1327,(R Z5079 u86 86),Z1327,Z1327⟩,⟨Z2259,(R Z5531 u102 102),Z2259,Z2259⟩,⟨Z3088,(R (R Z6883 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4366 u27 27) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1582 96),(R Z5196 u102 102),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2576,(R Z5696 u102 102),Z2576,Z2576⟩,⟨Z3427,Z7158,Z3427,Z3427⟩⟩,⟨⟨Z875,Z4681,Z875,Z875⟩,⟨(R u4 Z1836 4),(R Z5328 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z5802,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3679,(R (R Z7560 u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,(R (R Z7796 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1174,(R (R Z5002 u15 15) u106 106),Z1174,Z1174⟩,⟨(R u57 Z2091 57),(R (R Z5459 u27 27) u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2932 121),Z6722,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4254 u27 27) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1418 u27 27),(R (R (R Z5101 u27 27) u86 86) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2294 u106 106),Z5553,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3180 u64 64),Z6980,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 Z638 109),Z4420,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5224,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2634,Z5720,Z2634,Z2634⟩,⟨Z3501,Z7252,Z3501,Z3501⟩⟩,⟨⟨(R Z941 u27 27),Z4721,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1881 53),(R Z5363 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R (R u117 Z2752 117) u125 125),Z5844,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3718,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R Z7694 u111 111),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4922 u15 15) u27 27) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1982,Z5397,Z1982,Z1982⟩,⟨(R u53 Z2817 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4098 u15 15),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R Z5040 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2191,(R (R Z5488 u27 27) u91 91),Z2191,Z2191⟩,⟨(R u57 Z2956 57),Z6821,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z446 14),Z4309,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1473,(R Z5141 u86 86),Z1473,Z1473⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R Z5656 u102 102),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7067 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R u14 Z678 14) u16 16),(R Z4554 u106 106),(R (R u14 Z678 14) u16 16),(R (R u14 Z678 14) u16 16)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5273 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2681,Z5752,Z2681,Z2681⟩,⟨Z3569,(R (R Z7369 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3828,Z7739,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4951 u15 15),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2027 u111 111),Z5415,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2859,Z6362,Z2859,Z2859⟩⟩,⟨⟨Z281,(R (R Z4144 u86 86) u102 102),Z281,Z281⟩,⟨Z1300,(R (R Z5063 u86 86) u106 106),Z1300,Z1300⟩,⟨Z2239,(R (R Z5505 u27 27) u91 91),Z2239,Z2239⟩,⟨(R u121 Z3028 121),Z6857,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z532,(R (R Z4343 u27 27) u91 91),Z532,Z532⟩,⟨Z1518,(R Z5177 u86 86),Z1518,Z1518⟩,⟨(R u80 Z2493 80),(R Z5677 u102 102),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3382,(R Z7134 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z811,(R Z4581 u106 106),Z811,Z811⟩,⟨Z1814,(R (R Z5313 u27 27) u91 91),Z1814,Z1814⟩,⟨Z2709,(R Z5777 u106 106),Z2709,Z2709⟩,⟨Z3637,Z7520,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3862,(R (R Z7768 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1134,(R Z4970 u15 15),Z1134,Z1134⟩,⟨Z2064,(R (R (R Z5445 u27 27) u91 91) u102 102),Z2064,Z2064⟩,⟨(R Z2911 u128 128),(R (R Z6669 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z334,(R (R Z4194 u27 27) u91 91),Z334,Z334⟩,⟨Z1331,(R Z5086 u86 86),Z1331,Z1331⟩,⟨Z2273,Z5538,Z2273,Z2273⟩,⟨Z3098,Z6910,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z581 68),(R Z4381 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1589 96),Z5206,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2585,(R Z5701 u102 102),Z2585,Z2585⟩,⟨Z3443,(R (R Z7169 u64 64) u128 128),Z3443,Z3443⟩⟩,⟨⟨Z888,Z4690,Z888,Z888⟩,⟨(R u68 Z1851 68),Z5334,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z5810,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3684,Z7567,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3885,(R (R Z7807 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1179,(R Z5009 u15 15),Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R (R Z5463 u27 27) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z6738,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4266 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1432 96),(R Z5106 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z5566,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3203,(R (R Z6991 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u109 Z644 109),(R Z4488 u102 102),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1663 1),Z5231,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,Z5724,Z2648,Z2648⟩,⟨Z3527,Z7259,Z3527,Z3527⟩⟩,⟨⟨Z966,Z4730,Z966,Z966⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5370,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2756 53),Z5855,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3729,Z7641,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31773 ok31773)
