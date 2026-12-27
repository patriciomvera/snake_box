import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s36420 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3227925) (lf 1044953867785797692) (lf 90119)) (node (lf 8412526037914533249156) (lf 9371783753541599313964) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 1022425977399590938) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076771388835266596) (lf 7969822183543728963604) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1384593) (lf 3293511) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 9150611980239078457396) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1022435875420307518) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 7231952421693516349462) (lf 909387) (lf 909387))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 123158993305676) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 7674638245168773726220) (lf 14698569923) (lf 14698569923)) (node (lf 16175177937) (lf 7010510433512864399392) (lf 16175177937) (lf 16175177937))) (node (node (lf 87971266199692) (lf 1026932874287022156) (lf 87971266199692) (lf 87971266199692)) (node (lf 94905178124558541550665770) (lf 1022408384273760268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245001371) (lf 7969732108252646506510) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130793) (lf 8191327236412815376420) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1335431) (lf 3309861) (lf 8560226107782356140102) (lf 1335431)) (node (lf 1035920284480454790) (lf 136350985551916) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 1022431475360464928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 8560262109091584475156) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3227993) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 1117004865827602486) (lf 34637904994319) (lf 34637904994319)) (node (lf 14966988943) (lf 1044959922079203408) (lf 14966988943) (lf 14966988943)) (node (lf 1859755) (lf 7969876227838769135638) (lf 1859755) (lf 1859755))) (node (node (lf 1237015) (lf 11543085063) (lf 1237015) (lf 1237015)) (node (lf 33538930286643) (lf 125358687682646) (lf 33538930286643) (lf 33538930286643)) (node (lf 52232775720983) (lf 8191237151226128269324) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 7969822190140798730272) (lf 2007267) (lf 2007267))) (node (node (lf 1812127759) (lf 1026943869403299936) (lf 1812127759) (lf 1812127759)) (node (lf 34638576148527) (lf 1022418280012775438) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087639) (lf 972855590743670798) (lf 6376087639) (lf 6376087639)) (node (lf 1040507) (lf 8560145025396877279270) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1613957) (lf 3244337) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 117659421818926) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 1022424878693253158) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 6789122477532624715798) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3154239499) (lf 3359079) (lf 3154239499) (lf 3154239499)) (node (lf 96218744414351) (lf 1144040757645852726) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192781) (lf 8191020978444014092300) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 7969714100451206758426) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 98965106638900) (lf 3825410069) (lf 3825410069)) (node (lf 1098979476296319140) (lf 136354072559706) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804653068487) (lf 6493929531958414721038) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131061) (lf 8191237162221244547104) (lf 8121131061) (lf 8121131061))) (node (node (lf 6509830161) (lf 15436128358) (lf 6509830161) (lf 6509830161)) (node (lf 12819308705) (lf 1022421578950361108) (lf 12819308705) (lf 12819308705)) (node (lf 53332690018385) (lf 7010438369321756573716) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114587327) (lf 7969849220534656024624) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 204817) (lf 3391803) (lf 204817) (lf 204817)) (node (lf 12550774955) (lf 1144013269854765108) (lf 12550774955) (lf 12550774955)) (node (lf 1663115) (lf 1022425979412856888) (lf 1663115) (lf 1663115)) (node (lf 136904835915977) (lf 747680005542428694) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219409) (lf 3359091) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126824) (lf 123157785346106) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16175079633) (lf 8191075021639542636556) (lf 16175079633) (lf 16175079633)) (node (lf 17114718383) (lf 7674701303260138422298) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269787) (lf 442373) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 136354743648356) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 7969687072256372719630) (lf 8120901657) (lf 8120901657)) (node (lf 7986798679) (lf 828752495416639524) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351717) (lf 95669054717996) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1022424877619511318) (lf 13624729795) (lf 13624729795)) (node (lf 15101206689) (lf 6493992585651732906004) (lf 15101206689) (lf 15101206689)) (node (lf 3178761) (lf 8560145035292481929272) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286731) (lf 3211543) (lf 7969885257028256448574) (lf 286731)) (node (lf 30239724216359) (lf 112161729380396) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027664485213765386246) (lf 1044959918455324698) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 134705812644005) (lf 882786895388966932) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1646761) (lf 3244369) (lf 1646761) (lf 1646761)) (node (lf 130304007577741) (lf 9150620987438333214772) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 1044959920871243838) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 614443) (lf 8560117995003019984918) (lf 614443) (lf 614443))) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 136353133035596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973368901) (lf 7010591487311040937996) (lf 5973368901) (lf 5973368901)) (node (lf 16175145137) (lf 6789194540624220913696) (lf 16175145137) (lf 16175145137))) (node (node (lf 10335977612) (lf 13691297868) (lf 10335977612) (lf 10335977612)) (node (lf 105015911276699) (lf 1022424876948422668) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126020317460381850) (lf 7305658328797149446158) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 136905775325369) (lf 7010555472807673069606) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1597579) (lf 3227943) (lf 8560262142076933308496) (lf 1597579)) (node (lf 2751782949) (lf 98967723868206) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 1044959918857977888) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 6493947550754970746902) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3440987) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 14362001462) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966939791) (lf 1044959923018727518) (lf 14966939791) (lf 14966939791)) (node (lf 9224444023323630321834) (lf 8191291199919214952470) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5838921751) (lf 1144008872412823596) (lf 5838921751) (lf 5838921751)) (node (lf 64325524332597) (lf 9150666042126304673878) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215151126) (lf 8191327223218675843084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 936836688792485920) (lf 2023635) (lf 2023635))) (node (node (lf 6375563279) (lf 15033171975) (lf 6375563279) (lf 6375563279)) (node (lf 69823216705583) (lf 1022431474152505358) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321435) (lf 7674701296663068655630) (lf 15101321435) (lf 15101321435)) (node (lf 2056411) (lf 8191327237512327004198) (lf 2056411) (lf 2056411)))) (node (node (node (lf 319495) (lf 3359031) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 9371954891426951331886) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 1044959919260631078) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 7305631311597431685142) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11745222795) (lf 3309929) (lf 11745222795) (lf 11745222795)) (node (lf 131404458745999) (lf 1144050653250650166) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716473473078755400) (lf 6789077436038792790028) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8523751535) (lf 6494001596149522546714) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 1035926877187244039) (lf 5973155865) (lf 5973155865)) (node (lf 1098979476296204436) (lf 8855464099248444571744) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8191327264458147414166) (lf 7231799294908138962958) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114405) (lf 8191291205416773091360) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319057) (lf 16107217008) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 1022435872601735188) (lf 1564833) (lf 1564833)) (node (lf 6510288929) (lf 8191029990041315360788) (lf 6510288929) (lf 6510288929)) (node (lf 2089185) (lf 7969885249331675054128) (lf 2089185) (lf 2089185)))) (node (node (node (lf 598041) (lf 3522875) (lf 598041) (lf 598041)) (node (lf 11745452171) (lf 8043699249423435006004) (lf 11745452171) (lf 11745452171)) (node (lf 5436448843) (lf 1022439173552586808) (lf 5436448843) (lf 5436448843)) (node (lf 136904835899593) (lf 8191102048734865047574) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940559) (lf 3506547) (lf 14026940559) (lf 14026940559)) (node (lf 97318524526761) (lf 126456320278586) (lf 97318524526761) (lf 97318524526761)) (node (lf 132505178579145) (lf 7010501415318493364236) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 8191246166121964421146) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6107389979) (lf 139646903238710) (lf 6107389979) (lf 6107389979)) (node (lf 94300641405253634983526424) (lf 9372063008604333998182) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043081) (lf 6493974567954688507918) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130791) (lf 8560118002699601379364) (lf 16712130791) (lf 16712130791))) (node (node (lf 88255274414891845003001860) (lf 7896017206044386557996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1022435872735952918) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 7231862348601457147924) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 8560262128882793775160) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548899) (lf 3490079) (lf 8560226103384309628990) (lf 548899)) (node (lf 88859811084653856798556166) (lf 8265123224305089069100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 1022413883174158368) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041039229124) (lf 1044916484390223892) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812045835) (lf 3490133) (lf 1812045835) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 131953475846196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027648652) (lf 1022439174357893188) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056429) (lf 972859988790181910) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 918828887084204039) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 119861129461846) (lf 3959873587) (lf 3959873587)) (node (lf 729157) (lf 972854491232043020) (lf 729157) (lf 729157)) (node (lf 958515) (lf 7305703374689027883040) (lf 958515) (lf 958515))) (node (node (lf 4228128795) (lf 1080981567373705302) (lf 4228128795) (lf 4228128795)) (node (lf 1126004372998078618) (lf 1044959917515800588) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 745549) (lf 7969786151448175050766) (lf 745549) (lf 745549)) (node (lf 136905641238745) (lf 828753594928267302) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1116988373153005614) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 1022424878559035428) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 7231817313704694988822) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887797121270329483268) (lf 3375457) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318524510351) (lf 15033172022) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978771065159878) (lf 6493893502061884063756) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584194605) (lf 8560289131788860375062) (lf 7584194605) (lf 7584194605))) (node (node (lf 117657945956486) (lf 1008901983103090734) (lf 117657945956486) (lf 117657945956486)) (node (lf 101716973740197) (lf 139652339056726) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 7010429358823966933006) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056371) (lf 7231979448788838760480) (lf 2056371) (lf 2056371))) (node (node (lf 6375858199) (lf 1035953267547095140) (lf 6375858199) (lf 6375858199)) (node (lf 8523341879) (lf 1022399588717477908) (lf 8523341879) (lf 8523341879)) (node (lf 140202699612375) (lf 7969876223440722624526) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902529086) (lf 8560118009296671146032) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3522871) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 126455514972206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107537483) (lf 1022431476434206768) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642313) (lf 8560009908611962896406) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731791) (lf 3457387) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 112162668904506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716473473078722576) (lf 7969669056758351577100) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523735087) (lf 8191147086930162090010) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877015) (lf 12080701492) (lf 14563877015) (lf 14563877015)) (node (lf 34638307581975) (lf 131956428636256) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 8191029986742780477454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 8560289137286418513952) (lf 2023543) (lf 2023543))) (node (node (lf 2617548835) (lf 16644087928) (lf 2617548835) (lf 2617548835)) (node (lf 1450145) (lf 1022401787874983958) (lf 1450145) (lf 1450145)) (node (lf 123710025179345) (lf 6789122476433113088020) (lf 123710025179345) (lf 123710025179345)) (node (lf 139654621692128) (lf 855785088431390776) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 1253511) (lf 3178821) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 8412679166894570913844) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 124807723647036) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 7231916392896497319958) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14027071633) (lf 3408249) (lf 14027071633) (lf 14027071633)) (node (lf 11879702697) (lf 9372062984415078187066) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609772716176) (lf 7969732107153134878732) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312604388730732592) (lf 6493992592248802672672) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14698111115) (lf 1080966174210916410) (lf 14698111115) (lf 14698111115)) (node (lf 12416622745) (lf 139654620758136) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454570648) (lf 7231844330904412749838) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16577781975) (lf 999889283538452516) (lf 16577781975) (lf 16577781975))) (node (node (lf 125905692565667) (lf 98967589650476) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778626117) (lf 1022405086678351898) (lf 6778626117) (lf 6778626117)) (node (lf 1892579) (lf 8191102047635353419796) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 1044939574134423612) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 8191291225207982391364) (lf 1335429)) (node (lf 127005338443943) (lf 125355869110316) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430036163) (lf 1022421579755667488) (lf 14430036163) (lf 14430036163)) (node (lf 9003074083391570215076) (lf 7305793440084505690132) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11476770955) (lf 3473751) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 963872580610506806) (lf 1433647) (lf 1433647)) (node (lf 14966988999) (lf 1130525565549002822) (lf 14966988999) (lf 14966988999)) (node (lf 2056431) (lf 7969849206241004863510) (lf 2056431) (lf 2056431))) (node (node (lf 10268876947) (lf 1080958476085460999) (lf 10268876947) (lf 10268876947)) (node (lf 12550824099) (lf 123159664394326) (lf 12550824099) (lf 12550824099)) (node (lf 565269) (lf 8191210129628363997196) (lf 565269) (lf 565269)) (node (lf 811059) (lf 8560081971703559094304) (lf 811059) (lf 811059))) (node (node (lf 6375612439) (lf 14630469637) (lf 6375612439) (lf 6375612439)) (node (lf 33539064504365) (lf 1022405085873045518) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 7674674275065304383502) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712016057) (lf 972868784883204134) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 565253) (lf 3440943) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 8855274920576303972398) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 1022413883576811558) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 8559982887014198624278) (lf 1908841) (lf 1908841))) (node (node (lf 13758505101) (lf 3391845) (lf 13758505101) (lf 13758505101)) (node (lf 105015240155279) (lf 15301640246) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065127054) (lf 8190993956846249820172) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175177933) (lf 720660606801412122) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214797335) (lf 1144009971790233646) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025317) (lf 8486529214475047567450) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 5682272792713718054926) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056518695862450) (lf 8191210140623480274976) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10551960982613844475918) (lf 15301910628) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 17114325167) (lf 1022408384810631188) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 8560289127390813863950) (lf 1843297) (lf 1843297)) (node (lf 17114783967) (lf 936845484885508144) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 204807) (lf 3277113) (lf 204807) (lf 204807)) (node (lf 3020251147) (lf 136351119769646) (lf 3020251147) (lf 3020251147)) (node (lf 14698520779) (lf 1044959919931719728) (lf 14698520779) (lf 14698520779)) (node (lf 108807751488355205487591464) (lf 7674584207470803320854) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288473613) (lf 3441009) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688749) (lf 117660227125306) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948557) (lf 7010483400919983849484) (lf 16174948557) (lf 16174948557)) (node (lf 17114718439) (lf 936833390257602586) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458905) (lf 1144013270459334708) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730988573316399126) (lf 139653010145376) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401625) (lf 6493947546356924235790) (lf 5973401625) (lf 5973401625)) (node (lf 8121147447) (lf 7010555471708161441828) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476983971) (lf 17046683653) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 1022413882503069718) (lf 5033746499) (lf 5033746499)) (node (lf 15101321377) (lf 7674566191972782178324) (lf 15101321377) (lf 15101321377)) (node (lf 3416479) (lf 1044936275599523896) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253509) (lf 3162439) (lf 1253509) (lf 1253509)) (node (lf 33538124849165) (lf 8412724202890844700724) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 127558583386172) (lf 114912724082885) (lf 114912724082885)) (node (lf 909421) (lf 8191147084731138834454) (lf 909421) (lf 909421))) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849681) (lf 8412697194487219961932) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107619411) (lf 7969741114352389636108) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 7674584212968361459744) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805797013) (lf 963882479503720524) (lf 10805797013) (lf 10805797013)) (node (lf 16711622809) (lf 1022399588180606988) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 8560009904213916385294) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164312) (lf 7969849213937586257956) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125906229469349) (lf 11543167020) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311491) (lf 1022418280818081818) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 8191147083631627206676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 999907975236206652) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 1044957166320730172) (lf 155655)) (node (lf 8412526040113556504708) (lf 7896125292435443646508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 1022431474957811738) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132933) (lf 8191183112428646236180) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1646737) (lf 3342663) (lf 1646737) (lf 1646737)) (node (lf 95119232770189) (lf 125356405981236) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 999903577525436478) (lf 130306155323533) (lf 130306155323533)) (node (lf 909355) (lf 7674674279463350894614) (lf 909355) (lf 909355))) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 125358016593996) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 7969786150348663422988) (lf 14698569875) (lf 14698569875)) (node (lf 16175177905) (lf 7674593220167616217120) (lf 16175177905) (lf 16175177905))) (node (node (lf 87971266199692) (lf 1035940073541779532) (lf 87971266199692) (lf 87971266199692)) (node (lf 94905178124558541550600218) (lf 1022413881831981068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868874) (lf 8191093037137563779086) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16712130777) (lf 8560289139485441769508) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1597575) (lf 3326245) (lf 8191327255104513048646) (lf 1597575)) (node (lf 1035923583082487942) (lf 139649520484396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1646665) (lf 1022435873407041568) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 8560289130689348747284) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3277145) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 13690830902) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040730767) (lf 1022439175700070488) (lf 16040730767) (lf 16040730767)) (node (lf 2056395) (lf 8191237156723686408214) (lf 2056395) (lf 2056395))) (node (node (lf 3691192343) (lf 11543830572) (lf 3691192343) (lf 3691192343)) (node (lf 33538661834773) (lf 8855473100950141190230) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106488855) (lf 8560172032700990390284) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 8191183119025716002848) (lf 2007251) (lf 2007251))) (node (node (lf 4228079639) (lf 1035951068658057312) (lf 4228079639) (lf 4228079639)) (node (lf 4228341815) (lf 124804099702798) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 999877188910546958) (lf 8523604059) (lf 8523604059)) (node (lf 1007707) (lf 8191246172719034187814) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1105927) (lf 3260721) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 8265123225404600696878) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 1022431475763118118) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 720658407778156566) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9961448974183116652550) (lf 3408231) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015105904783) (lf 16107044918) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843418129) (lf 5903633720499123699724) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994217999302828) (lf 8191075029336124031002) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5972893717) (lf 963869282075574277) (lf 5972893717) (lf 5972893717)) (node (lf 1098979476296319124) (lf 9372063002007264231514) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976533143) (lf 6789077437138304417806) (lf 122609976533143) (lf 122609976533143)) (node (lf 958565) (lf 8560172043696106668064) (lf 958565) (lf 958565))) (node (node (lf 1297089471455625232) (lf 15436144742) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564857) (lf 1022424877485293588) (lf 1564857) (lf 1564857)) (node (lf 53332690018337) (lf 7231799298206673846292) (lf 53332690018337) (lf 53332690018337)) (node (lf 9408965512754617893054) (lf 8191210149419573297200) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 335889) (lf 3440955) (lf 335889) (lf 335889)) (node (lf 11611234443) (lf 8855274923874838855732) (lf 11611234443) (lf 11611234443)) (node (lf 14698504387) (lf 1022431476971077688) (lf 14698504387) (lf 14698504387)) (node (lf 136904835915945) (lf 7010510428015306260502) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731956877) (lf 3391859) (lf 9731956877) (lf 9731956877)) (node (lf 91882494582086001678942224) (lf 9371954898024021098554) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101206673) (lf 8560009903114404757516) (lf 15101206673) (lf 15101206673)) (node (lf 1958063) (lf 7969849208440028119066) (lf 1958063) (lf 1958063))) (node (node (lf 3959644179) (lf 1089590) (lf 3959644179) (lf 3959644179)) (node (lf 66524279119913) (lf 139653278580836) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297584074776) (lf 8191048001141289992206) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798647) (lf 7010591500505180471332) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528894341157) (lf 9371729710346070769708) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1022425977131155478) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 6789140490831622602772) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211529) (lf 7969876246530466807864) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548875) (lf 3277079) (lf 8191246185913173721150) (lf 548875)) (node (lf 56628540137507) (lf 8265105209906579554348) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027736542807803314182) (lf 1022407286104293408) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474179749) (lf 936830091722719252) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379454317793767374980) (lf 3260753) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 126455917625396) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1022425980218163268) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133264657432618) (lf 855766396733718550) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 139651667968076) (lf 1466419) (lf 1466419)) (node (lf 5973368853) (lf 7231952416195958210572) (lf 5973368853) (lf 5973368853)) (node (lf 132506789224625) (lf 792721499374354464) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10738630796) (lf 13691314252) (lf 10738630796) (lf 10738630796)) (node (lf 105015911211163) (lf 1022425976460066828) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 792711603769704462) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712114409) (lf 7969786164642314584102) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1335443) (lf 3260711) (lf 8560289168072744091736) (lf 1335443)) (node (lf 3288670247) (lf 9371756733043346669614) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 1022408385884373028) (lf 7047028807) (lf 7047028807)) (node (lf 131407143297191) (lf 6789095455934860443670) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943849737030778894) (lf 1144031961552699446) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966907023) (lf 5534662810227242549260) (lf 14966907023) (lf 14966907023)) (node (lf 1941613) (lf 8560226081394077073430) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 95661135872007) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 131955757547606) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 5534689832924518449166) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 972865486348320800) (lf 2023603) (lf 2023603))) (node (node (lf 6375858203) (lf 15033491552) (lf 6375858203) (lf 6375858203)) (node (lf 8523341883) (lf 1022435872199081998) (lf 8523341883) (lf 8523341883)) (node (lf 15101321431) (lf 7969849201842958352398) (lf 15101321431) (lf 15101321431)) (node (lf 2056379) (lf 8560289140584953397286) (lf 2056379) (lf 2056379)))) (node (node (node (lf 581639) (lf 3408183) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 125356003328046) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 124806381404208) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 7674566193072293806102) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 783705509597364358) (lf 3342697) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 17046683702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396644407632368042000) (lf 7010438364923710062604) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584210991) (lf 7010510430214329516058) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268893333) (lf 1035926879402246196) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930791) (lf 125359358771296) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 7305586271203111387150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114357) (lf 8560226086891635212320) (lf 16712114357) (lf 16712114357))) (node (node (lf 15100813457) (lf 16107233392) (lf 15100813457) (lf 15100813457)) (node (lf 12416589985) (lf 1022439171136667668) (lf 12416589985) (lf 12416589985)) (node (lf 6510223393) (lf 8191048004439824875540) (lf 6510223393) (lf 6510223393)) (node (lf 2040049) (lf 7969930285327948841008) (lf 2040049) (lf 2040049)))) (node (node (node (lf 598057) (lf 3244349) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 8412634130898297126964) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 1130525564609478712) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899561) (lf 6789194535126662774806) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805715085) (lf 3539315) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 131953878499386) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353741) (lf 7231862344203410636812) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 8191291202118238208026) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550627475) (lf 139646432886791) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289750265880) (lf 139653412798566) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043033) (lf 6789122473134578204686) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130775) (lf 855774093315112996) (lf 16712130775) (lf 16712130775))) (node (node (lf 88255274414894044227608580) (lf 8043591158634331406380) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 55530236715075) (lf 1022439171270885398) (lf 55530236715075) (lf 55530236715075)) (node (lf 811075) (lf 7674584206371291693076) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 936853181466918972) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 8191327250706466537534) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 9150566939844758159404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512067) (lf 1022418281220735008) (lf 13490512067) (lf 13490512067)) (node (lf 9003074085041039229092) (lf 7231979442191768993812) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812062219) (lf 3359063) (lf 1812062219) (lf 1812062219)) (node (lf 1062946280693907596) (lf 136351522422836) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027415751) (lf 1044959921273897028) (lf 14027415751) (lf 14027415751)) (node (lf 1941707) (lf 999881586957058070) (lf 1941707) (lf 1941707))) (node (node (lf 7748434236364146507923) (lf 963864884028997637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 9371927891819419615318) (lf 12550840499) (lf 12550840499)) (node (lf 958553) (lf 999876089398919180) (lf 958553) (lf 958553)) (node (lf 974947) (lf 7674638256163890004000) (lf 974947) (lf 974947))) (node (node (lf 6375612443) (lf 14362386518) (lf 6375612443) (lf 6375612443)) (node (lf 1126004372998013082) (lf 1022398488803180558) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794701) (lf 8191147080333092323342) (lf 794701) (lf 794701)) (node (lf 136905641238713) (lf 7674674288259443916838) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 106501) (lf 3440941) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 11677384750) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 1022431475628900388) (lf 5973352521) (lf 5973352521)) (node (lf 8781695141208057757862) (lf 7674539171474529533974) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11610988683) (lf 3490145) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155303) (lf 1144037459110920246) (lf 105015240155303) (lf 105015240155303)) (node (lf 999913480043151502) (lf 639588116927201292) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315693645) (lf 6125039693076896153626) (lf 7315693645) (lf 7315693645))) (node (node (lf 117657878806662) (lf 11677319173) (lf 117657878806662) (lf 117657878806662)) (node (lf 101716973740181) (lf 8486511200076538052698) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881991) (lf 7231790287708884205582) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 7305766425083811184672) (lf 1859795) (lf 1859795))) (node (node (lf 6375858191) (lf 1035953267681312868) (lf 6375858191) (lf 6375858191)) (node (lf 8523341871) (lf 1022401787740766228) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 8191237152325639897102) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544902398014) (lf 855780690384879664) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1630343) (lf 3178809) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 9371981913024715604014) (lf 1400875) (lf 1400875)) (node (lf 12175256454401242972170) (lf 1022435874480783408) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 66528037642281) (lf 6789140491931134230550) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473615) (lf 3285391) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 8043744288718243676218) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461164236816) (lf 8191029985643268849676) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194343) (lf 7010591495007622332442) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780629) (lf 1144013269854748677) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855654) (lf 9372026976508780085344) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 8559964868217642598414) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 8560036937906308562980) (lf 8523817079) (lf 8523817079))) (node (node (lf 11208532131) (lf 16643981319) (lf 11208532131) (lf 11208532131)) (node (lf 104465954111648) (lf 1022405086409916438) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101321433) (lf 720657308266528788) (lf 15101321433) (lf 15101321433)) (node (lf 3162371) (lf 936849882932019256) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384583) (lf 3195205) (lf 1384583) (lf 1384583)) (node (lf 33538393350181) (lf 9150548929844295155764) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436448781) (lf 124807857881148) (lf 5436448781) (lf 5436448781)) (node (lf 9150634525732254580904) (lf 7305703369191469744150) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14027202705) (lf 3424633) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849705) (lf 139650460008506) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 8191093036038052151308) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 6789140497428692369440) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698373275) (lf 12483338298) (lf 14698373275) (lf 14698373275)) (node (lf 16711622837) (lf 124807724097604) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962432152) (lf 7674566188674247294990) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1144050661371723990) (lf 1044925280483246116) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 125906229436579) (lf 9371756731943835041836) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 1022407285701640218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 6789194534027151147028) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 972885277557686332) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 8191327254005001420868) (lf 1597573)) (node (lf 127005338427555) (lf 8855473077860397006892) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503777987) (lf 1130507970812559392) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 8560172037099036901396) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3490135) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 1008908577555300406) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040730823) (lf 1044959921408114758) (lf 16040730823) (lf 16040730823)) (node (lf 1958091) (lf 8191210135125922136086) (lf 1958091) (lf 1958091))) (node (node (lf 12147925139) (lf 1116987273641295879) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 9371954913417183887446) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063285182484) (lf 8560145011103226118156) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 111830139851395718072385586) (lf 828750296393383968) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228128783) (lf 14630821978) (lf 4228128783) (lf 4228128783)) (node (lf 1423171021246464044) (lf 1022407284896333838) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510338135) (lf 7969822180245194080270) (lf 6510338135) (lf 6510338135)) (node (lf 16711884985) (lf 7674701309857208188966) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1155205) (lf 3457327) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 102266258800686) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 1022418281623388198) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 6051252714582900473878) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13758734477) (lf 3424613) (lf 13758734477) (lf 13758734477)) (node (lf 131404458762415) (lf 1144039658134208566) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071978770662473870) (lf 6493920523659648335884) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175177901) (lf 7010483408616565243930) (lf 16175177901) (lf 16175177901))) (node (node (lf 3825410071) (lf 1144009971319816199) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025301) (lf 125358956118106) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 5903633721598635327502) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 8560145022098342395936) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613441822734) (lf 15301927012) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 140200551866543) (lf 1022418280415428628) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338137) (lf 5903633724897170210836) (lf 6510338137) (lf 6510338137)) (node (lf 17114783935) (lf 972874282441343024) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 335879) (lf 3309881) (lf 335879) (lf 335879)) (node (lf 3959808043) (lf 9372062977818008420398) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 124806918275128) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404901) (lf 7969732112650693017622) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957261) (lf 3457393) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672361) (lf 9371909862027747311674) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432081) (lf 7231844329804901122060) (lf 14027432081) (lf 14027432081)) (node (lf 1958119) (lf 972862187813437466) (lf 1958119) (lf 1958119))) (node (node (lf 14563942553) (lf 102258474139655) (lf 14563942553) (lf 14563942553)) (node (lf 1515577) (lf 9150621013826612281444) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 7010456380421731205134) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 7969786163542802956324) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013854883) (lf 17046741118) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 1022418280549646358) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 7969714097152671875092) (lf 15101272273) (lf 15101272273)) (node (lf 3514795) (lf 7674701319752812838968) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384581) (lf 3211591) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 123157382692916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 1022424880303865918) (lf 114912724082829) (lf 114912724082829)) (node (lf 893003) (lf 8560081966206000955414) (lf 893003) (lf 893003))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 11879686313) (lf 8486484170782192386124) (lf 11879686313) (lf 11879686313)) (node (lf 14698602707) (lf 792710504258076684) (lf 14698602707) (lf 14698602707)) (node (lf 16175177961) (lf 8191093047033168429088) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805797005) (lf 1008918475643289676) (lf 10805797005) (lf 10805797005)) (node (lf 1116994424494424216) (lf 1022401787203895308) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825607806998102042) (lf 6493992582353198022670) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466164280) (lf 8191210142822503530532) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125906229502117) (lf 1144008871808253996) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 124804905009178) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280644) (lf 7010591491709087449108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211535) (lf 972891874627551292) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286727) (lf 3293461) (lf 7969876249829001691198) (lf 286727)) (node (lf 8412526040113757855876) (lf 8265060173910305767468) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026932878649892996) (lf 1022435873004388378) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132901) (lf 8560117993903508357140) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1384601) (lf 3195211) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 9371972909123995729972) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1022439173955239998) (lf 130305886822541) (lf 130305886822541)) (node (lf 811083) (lf 7969822184643240591382) (lf 811083) (lf 811083))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 16174686377) (lf 126457528238156) (lf 16174686377) (lf 16174686377)) (node (lf 981902380672499858) (lf 8191147079233580695564) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507057660081) (lf 7969741125347505913888) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10738679956) (lf 1080976068271767559) (lf 10738679956) (lf 10738679956)) (node (lf 94905178115550791936065562) (lf 124803965485068) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126021967331868826) (lf 747675607495917582) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16712130745) (lf 6789194543922755797030) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1204363) (lf 3162407) (lf 8560262136579375169606) (lf 1204363)) (node (lf 1035923583015338118) (lf 810743594062610478) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528773) (lf 1022439171941974048) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288199) (lf 5903651740395191353366) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13624369291) (lf 3342681) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 981902372551442486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966939847) (lf 1130525566756962392) (lf 14966939847) (lf 14966939847)) (node (lf 2056363) (lf 7969885235038023893014) (lf 2056363) (lf 2056363))) (node (node (lf 5838675991) (lf 1144008872278605868) (lf 5838675991) (lf 5838675991)) (node (lf 33538930286629) (lf 9150621006130030886998) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641372183) (lf 7969930265536739541004) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 8560118000500578123808) (lf 2007219) (lf 2007219))) (node (node (lf 6375563287) (lf 15033171973) (lf 6375563287) (lf 6375563287)) (node (lf 69823216705591) (lf 1022424877082640398) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523604055) (lf 7231979438893234110478) (lf 8523604055) (lf 8523604055)) (node (lf 1007675) (lf 7969930279830390702118) (lf 1007675) (lf 1007675)))) (node (node (node (lf 122887) (lf 3309873) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 119858445107246) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1022435873809694758) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243881) (lf 7010483406417541988374) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 96216999387275) (lf 3424615) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105872015) (lf 1144046255204073526) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 6051207673089068548108) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 8560009910810986151962) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 1008905279020367879) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 139652607492186) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 675618013457858574) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 8191246169420499304480) (lf 7852564533) (lf 7852564533))) (node (node (lf 1319065) (lf 1144040758115811430) (lf 1319065) (lf 1319065)) (node (lf 12819243169) (lf 1022425976996937748) (lf 12819243169) (lf 12819243169)) (node (lf 53332689952801) (lf 7674521155976508391444) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089209) (lf 7969876242132420296752) (lf 2089209) (lf 2089209)))) (node (node (node (lf 598033) (lf 3473723) (lf 598033) (lf 598033)) (node (lf 11745452195) (lf 102266661453876) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 972878681226281016) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803301) (lf 7305658333195195957270) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805715087) (lf 3424627) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 125356808634426) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16174948497) (lf 6789140486433576091660) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 8191210137324945391642) (lf 1974385) (lf 1974385))) (node (node (lf 3959644171) (lf 442375) (lf 3959644171) (lf 3959644171)) (node (lf 66524279119897) (lf 131956831289446) (lf 66524279119897) (lf 66524279119897)) (node (lf 136904298930391) (lf 8559982882616152113166) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986667575) (lf 7674674287159932289060) (lf 7986667575) (lf 7986667575))) (node (node (lf 88253503491431971867082756) (lf 810742494550982700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 1022431474689376278) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 738671706776043540) (lf 1859683) (lf 1859683)) (node (lf 3227913) (lf 8191246182614638837816) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286739) (lf 3293463) (lf 7969930293024530235454) (lf 286739)) (node (lf 56628540203047) (lf 9150548925446248644652) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 1022408385615937568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497435301) (lf 972858889278554132) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1138699) (lf 3342673) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 9371981916323250487348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062963875027697804) (lf 1022431477776384068) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958125) (lf 891795194289553430) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 810742499852582956) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 8265123247394833252438) (lf 3691421747) (lf 3691421747)) (node (lf 680005) (lf 7969822179145682452492) (lf 680005) (lf 680005)) (node (lf 16174948529) (lf 7010555469509138186272) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214813719) (lf 1026938371845161046) (lf 2214813719) (lf 2214813719)) (node (lf 102816351084699) (lf 1022431474018287628) (lf 102816351084699) (lf 102816351084699)) (node (lf 794715) (lf 7010555459613533536270) (lf 794715) (lf 794715)) (node (lf 16712114393) (lf 8191147093527231856678) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 837765192095285294) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 1022418281489170468) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 693636810013884438) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797105876965343236) (lf 3539291) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 1008926169741606966) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040648847) (lf 5903597691702104670220) (lf 16040648847) (lf 16040648847)) (node (lf 7584194661) (lf 8191327228716233981974) (lf 7584194661) (lf 7584194661))) (node (node (lf 83573018345606) (lf 837765192095219719) (lf 83573018345606) (lf 83573018345606)) (node (lf 33538661720085) (lf 136353804124246) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110882003) (lf 5903624714399380570126) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 999887084515196960) (lf 2056419) (lf 2056419))) (node (node (lf 4228046863) (lf 1144037459580928096) (lf 4228046863) (lf 4228046863)) (node (lf 4228309039) (lf 1022439170734014478) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 8191210130727875624974) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 828759092486406192) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3424567) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 9371972905825460846638) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769540) (lf 138000520937520) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227497) (lf 7969714098252183502870) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187857) (lf 3359083) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 8043699252721969889338) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226405969936) (lf 7231799293808627335180) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523735143) (lf 792718200839471130) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780631) (lf 12080685108) (lf 10805780631) (lf 10805780631)) (node (lf 34638441930775) (lf 8855473106447699329120) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 7674521152677973508110) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 8191327234213792120864) (lf 16443547829) (lf 16443547829))) (node (node (lf 1843361) (lf 1144046255204073479) (lf 1843361) (lf 1843361)) (node (lf 1515697) (lf 1130525562193559572) (lf 1515697) (lf 1515697)) (node (lf 53332287299617) (lf 6051252713483388846100) (lf 53332287299617) (lf 53332287299617)) (node (lf 2040033) (lf 8191291214212866113584) (lf 2040033) (lf 2040033)))) (node (node (node (lf 79791760605869320014184452) (lf 3350935) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 8486421107193269551156) (lf 12550758539) (lf 12550758539)) (node (lf 5167996941) (lf 1044959920468590648) (lf 5167996941) (lf 5167996941)) (node (lf 9150666052579048063176) (lf 792716001816215574) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526737) (lf 9372026955618059157562) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085556881) (lf 7305649320498383061004) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510795824) (lf 8191327230915257237530) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698111123) (lf 139647037456438) (lf 14698111123) (lf 14698111123)) (node (lf 11511308765289616048152) (lf 136355548954736) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454570696) (lf 720654009731645454) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114783975) (lf 936838887815741476) (lf 17114783975) (lf 17114783975))) (node (node (lf 125905424130211) (lf 8412526040109193527340) (lf 125905424130211) (lf 125905424130211)) (node (lf 55530505183301) (lf 1130525562327777302) (lf 55530505183301) (lf 55530505183301)) (node (lf 811043) (lf 6789149498030877360148) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 972881979022753852) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 8560289153779092930622) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 119858310889516) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430052551) (lf 1130504672277626912) (lf 14430052551) (lf 14430052551)) (node (lf 8707908163813707907236) (lf 7969849205141493235732) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9597722763) (lf 3408215) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 139650057355316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989003) (lf 1022435875957178438) (lf 14966989003) (lf 14966989003)) (node (lf 1941675) (lf 7231979443291280621590) (lf 1941675) (lf 1941675))) (node (node (lf 1220629) (lf 1026915279751708679) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 8412724221582542372950) (lf 12148170915) (lf 12148170915)) (node (lf 729109) (lf 7674701295563557027852) (lf 729109) (lf 729109)) (node (lf 974931) (lf 7969786161343779700768) (lf 974931) (lf 974931))) (node (node (lf 2214780943) (lf 14362402902) (lf 2214780943) (lf 2214780943)) (node (lf 1126002723126591642) (lf 1022399588314824718) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 8560081961807954444302) (lf 1826911) (lf 1826911)) (node (lf 136905641107641) (lf 8560118003799113007142) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 172037) (lf 3457325) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 1144009971319881774) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 1022435873675477028) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 7969687076654419230742) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13758472331) (lf 3514795) (lf 13758472331) (lf 13758472331)) (node (lf 97318524477583) (lf 1035953265466703926) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074081079438) (lf 7010402336126691033100) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7315693613) (lf 6493974574551758274586) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 11678031918) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 123159932829786) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 7674512145478718750734) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 7674701306558673305632) (lf 1859763) (lf 1859763))) (node (node (lf 10551960982613844508694) (lf 1080989262411497479) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12819325103) (lf 1022405086275698708) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 8191291195521168441358) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544365527102) (lf 882802288551755824) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 57349) (lf 3211577) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 131953073193006) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 1022439173015715888) (lf 1679563) (lf 1679563)) (node (lf 108807456308923179341512744) (lf 738672806287671318) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957263) (lf 3375473) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 8412679170193105797178) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432137) (lf 6051252709085342334988) (lf 14027432137) (lf 14027432137)) (node (lf 1974511) (lf 8191183115727181119514) (lf 1974511) (lf 1974511))) (node (node (lf 12416393365) (lf 1144013270325116980) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855638) (lf 136354475212896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288983) (lf 5903651735997144842254) (lf 6510288983) (lf 6510288983)) (node (lf 8121147495) (lf 6789194542823244169252) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476967587) (lf 16644104312) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1022407285433204758) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 7010483405318030360596) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 972878680487854136) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646727) (lf 3227973) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167947789) (lf 124808529051708) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052579047833768) (lf 7674638250666331865110) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879702673) (lf 8486466156383682871372) (lf 11879702673) (lf 11879702673)) (node (lf 712787) (lf 8560027917512914272268) (lf 712787) (lf 712787)) (node (lf 16175194321) (lf 738678303845810208) (lf 16175194321) (lf 16175194321))) (node (node (lf 120409073868939) (lf 12483354682) (lf 120409073868939) (lf 120409073868939)) (node (lf 136901614280873) (lf 1022395190134030348) (lf 136901614280873) (lf 136901614280873)) (node (lf 9150593986187843141784) (lf 7969714093854136991758) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2039929) (lf 7231979450987862016036) (lf 2039929) (lf 2039929))) (node (node (lf 99517413531813) (lf 1008900880973873196) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342723) (lf 1022408385213284378) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859747) (lf 792714902304587796) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 999906875724562492) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 8560262135479863541828) (lf 1138823)) (node (lf 783718705347707014) (lf 126455380754476) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023044291) (lf 1022424878290599968) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 8191246162823429537812) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3539287) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 12482723894) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027382927) (lf 1022435876628267088) (lf 14027382927) (lf 14027382927)) (node (lf 1958059) (lf 8560145016600784257046) (lf 1958059) (lf 1958059))) (node (node (lf 12147957909) (lf 11543085061) (lf 12147957909) (lf 12147957909)) (node (lf 837768498751226002) (lf 8486529212276024311894) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1761367) (lf 7674728317161321299980) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 7010591498306157215776) (lf 2023669) (lf 2023669))) (node (node (lf 6375612431) (lf 14630469639) (lf 6375612431) (lf 6375612431)) (node (lf 173726931255340) (lf 1022408384407977998) (lf 173726931255340) (lf 173726931255340)) (node (lf 8523620447) (lf 8191183109130111352846) (lf 8523620447) (lf 8523620447)) (node (lf 136904835801273) (lf 7969849215037097885734) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1220741) (lf 3522863) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 9371783754641110941742) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 124805710315558) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 6125039690877872898070) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 3457381) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403519221903) (lf 1117019159478976566) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 6789068428839538032652) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 7231844337501482516506) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972893719) (lf 1144009971924451374) (lf 5972893719) (lf 5972893719)) (node (lf 134702322458773) (lf 126458467762266) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 6051207674188580175886) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131109) (lf 7674728328156437577760) (lf 8121131109) (lf 8121131109))) (node (node (lf 1318945) (lf 1080990363466727526) (lf 1318945) (lf 1318945)) (node (lf 139650796044462) (lf 124804502355988) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510338129) (lf 6124994653782087483412) (lf 6510338129) (lf 6510338129)) (node (lf 17114718431) (lf 999895880608219184) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 598023) (lf 3326265) (lf 598023) (lf 598023)) (node (lf 11745468587) (lf 139649654702126) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 1022421581366280248) (lf 1663171) (lf 1663171)) (node (lf 136904835916005) (lf 8191093041535610290198) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 8265123232001670463546) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206729) (lf 7674566187574735667212) (lf 15101206729) (lf 15101206729)) (node (lf 16040911023) (lf 999883785980313626) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139161) (lf 131948911968263) (lf 14564139161) (lf 14564139161)) (node (lf 31339772813353) (lf 126459138850916) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120967257) (lf 7231817309306648477710) (lf 8120967257) (lf 8120967257)) (node (lf 8523800663) (lf 8191147092427720228900) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013887651) (lf 17046683655) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 124804636573718) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 8191075026037589147668) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 7969849224932702535736) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3227975) (lf 1646725) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 8486529193584326639668) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713566560397) (lf 1022431477373730878) (lf 112713566560397) (lf 112713566560397)) (node (lf 892971) (lf 828744798835245078) (lf 892971) (lf 892971))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833321) (lf 9150566957436944203852) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 7010555458514021908492) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 6494001599448057430048) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403094669) (lf 1008918475777507404) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 1022405085738827788) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 738668408241160206) (lf 122610245066955) (lf 122610245066955)) (node (lf 13872496543863466033208) (lf 8560145024297365651492) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6641602578041397330052) (lf 8855274919476792344620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 918844288368394372) (lf 1022421579353014298) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 7231952420594004721684) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 999913472794427452) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155659) (lf 3162391) (lf 8191237178713918963774) (lf 155659)) (node (lf 1368103) (lf 9150503889449974857772) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1022439171539320858) (lf 1630279) (lf 1630279)) (node (lf 134705812644037) (lf 855765297222090772) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1646745) (lf 3211601) (lf 1646745) (lf 1646745)) (node (lf 130304007577765) (lf 8855473082258443518004) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697860) (lf 1130525565012131902) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811051) (lf 8191183113528157863958) (lf 811051) (lf 811051))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 131955086458956) (lf 16174686353) (lf 16174686353)) (node (lf 729171) (lf 828739301277106188) (lf 729171) (lf 729171)) (node (lf 16175145169) (lf 8191102054232423186464) (lf 16175145169) (lf 16175145169))) (node (node (lf 10738679948) (lf 1117004866834595916) (lf 10738679948) (lf 10738679948)) (node (lf 94905178124557991190806554) (lf 1022421578413490188) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126021967331803290) (lf 7010510423617259749390) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905775456473) (lf 792724797909237798) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1335435) (lf 3211559) (lf 8191327260602071187536) (lf 1335435)) (node (lf 1384489) (lf 6862999539014284247086) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1130525562998865952) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 6125012669280108625942) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 1035945568885194806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13624729743) (lf 1044959922616074328) (lf 13624729743) (lf 13624729743)) (node (lf 1663147) (lf 8191246163922941165590) (lf 1663147) (lf 1663147))) (node (node (lf 3691175955) (lf 1144008871808172039) (lf 3691175955) (lf 3691175955)) (node (lf 33538930286613) (lf 126458199326806) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151174) (lf 8191291194421656813580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 855771894291857440) (lf 2023651) (lf 2023651))) (node (node (lf 4228079631) (lf 15033475168) (lf 4228079631) (lf 4228079631)) (node (lf 4228341807) (lf 1022425976594284558) (lf 4228341807) (lf 4228341807)) (node (lf 123710025195735) (lf 7305766415188206534670) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089211) (lf 8560226090190170095654) (lf 2089211) (lf 2089211)))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 123156980039726) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 1130525563401519142) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755017) (lf 7231844335302459260950) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11745239183) (lf 3457383) (lf 11745239183) (lf 11745239183)) (node (lf 131403384938639) (lf 16643981366) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 6493929530858903093260) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 8191093043734633545754) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 1026919680147488820) (lf 5972959257) (lf 5972959257)) (node (lf 1098977826827436180) (lf 8486529217773582450784) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571270) (lf 7010438366023221690382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958517) (lf 7969930276531855818784) (lf 958517) (lf 958517))) (node (node (lf 15100813465) (lf 1144040758250029158) (lf 15100813465) (lf 15100813465)) (node (lf 1564849) (lf 1022431474555158548) (lf 1564849) (lf 1564849)) (node (lf 6510288977) (lf 7969669061156398088212) (lf 6510288977) (lf 6510288977)) (node (lf 2089201) (lf 7674737344151785357360) (lf 2089201) (lf 2089201)))) (node (node (node (lf 335897) (lf 3506491) (lf 335897) (lf 335897)) (node (lf 12550791339) (lf 9371783757939645825076) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 972878682836893752) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 7674593214670058078230) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456911) (lf 3473779) (lf 11879456911) (lf 11879456911)) (node (lf 11216124826914660876304) (lf 9371972912422530613306) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556937) (lf 738667308729532428) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 8560145018799807512602) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6107127819) (lf 1105974) (lf 6107127819) (lf 6107127819)) (node (lf 11511025036863824265240) (lf 136354877866086) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509721) (lf 6125039686479826386958) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114800375) (lf 7969822192339821985828) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274378863047984037892) (lf 7527082324569524437036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 972859989528608790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 7010501419716539875348) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 8191327247407931654200) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 8191291221909447508030) (lf 548883)) (node (lf 88858040197222780681601030) (lf 117659287601196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504451858438) (lf 792721501991600160) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 134705543946405) (lf 999880487445430292) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1006739467) (lf 3391829) (lf 1006739467) (lf 1006739467)) (node (lf 1062946280693907620) (lf 9150666023434607001652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062962225558880396) (lf 1022435875822960708) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941731) (lf 936831191234347030) (lf 1941731) (lf 1941731))) (node (node (lf 12013756563) (lf 810742499986800684) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 9150566962934502342742) (lf 3959857203) (lf 3959857203)) (node (lf 5570600981) (lf 855760899175579660) (lf 5570600981) (lf 5570600981)) (node (lf 8892402629997261095088) (lf 7231916398394055458848) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214813711) (lf 1035945570965700694) (lf 2214813711) (lf 2214813711)) (node (lf 1126004372998078634) (lf 1022439170599796748) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510305357) (lf 7674638246268285353998) (lf 6510305357) (lf 6510305357)) (node (lf 16712114361) (lf 8560081975002093977638) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1597603) (lf 3326247) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 1008901980485500974) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 124805576097828) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 7010456384819777716246) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155307) (lf 14630469686) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040845455) (lf 6051171644292049518604) (lf 16040845455) (lf 16040845455)) (node (lf 7584194637) (lf 8560262110191096102934) (lf 7584194637) (lf 7584194637))) (node (node (lf 963853893275631750) (lf 1008901982968873006) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593337364) (lf 9372062999808240975958) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 6051198666989325418510) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056403) (lf 1044923081459990560) (lf 2056403) (lf 2056403))) (node (node (lf 6375530511) (lf 1144037459715145824) (lf 6375530511) (lf 6375530511)) (node (lf 69823216672815) (lf 1044959917650018318) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967070935) (lf 8560145012202737745934) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544902529118) (lf 8191183127821809025072) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1237127) (lf 3473719) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 8855473078959908634670) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 1022424879364341808) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 8191075027137100775446) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140973581) (lf 3391851) (lf 1140973581) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 8265060181606887161914) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716473473078755344) (lf 7674521151578461880332) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7449927727) (lf 7010555466210603302938) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393367) (lf 12080021511) (lf 12416393367) (lf 12416393367)) (node (lf 31339772698647) (lf 126458870415456) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061472918) (lf 7969669057857863204878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136355885383860) (lf 8560262115688654241824) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 1335331) (lf 16643981317) (lf 1335331) (lf 1335331)) (node (lf 1515681) (lf 1044959918052671508) (lf 1515681) (lf 1515681)) (node (lf 12986944728738332016672) (lf 6493974571253223391252) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1974497) (lf 8191327243009885143088) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1187975) (lf 3547567) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 112162266251316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448837) (lf 124807320944700) (lf 5436448837) (lf 5436448837)) (node (lf 9150666052579048063144) (lf 7010555464011580047382) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14026940557) (lf 3375481) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 136351925076026) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579089) (lf 7674584201973245181964) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488242360368) (lf 8560289133987883630618) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627467) (lf 963872580610506757) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 139654083887216) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 7010483402019495477262) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783959) (lf 972867685371576356) (lf 17114783959) (lf 17114783959))) (node (node (lf 99517413499043) (lf 8486313016404165951532) (lf 99517413499043) (lf 99517413499043)) (node (lf 6778593349) (lf 1044959918186889238) (lf 6778593349) (lf 6778593349)) (node (lf 1876195) (lf 7010510426915794632724) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 999903577189630012) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 7674737355146901635140) (lf 1204357)) (node (lf 96218610196643) (lf 123156845821996) (lf 96218610196643) (lf 96218610196643)) (node (lf 15503794375) (lf 124805307662368) (lf 15503794375) (lf 15503794375)) (node (lf 9003056068993060733092) (lf 8191210134026410508308) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403029131) (lf 3424599) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693858444) (lf 918836583665713206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027415695) (lf 1022439174492110918) (lf 14027415695) (lf 14027415695)) (node (lf 1958115) (lf 7674701301061115166742) (lf 1958115) (lf 1958115))) (node (node (lf 10182836929063844724740) (lf 1035922479140667399) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 8855446079352376918102) (lf 12148170899) (lf 12148170899)) (node (lf 5973254165) (lf 7969849200743446724620) (lf 5973254165) (lf 5973254165)) (node (lf 974899) (lf 8191147090228696973344) (lf 974899) (lf 974899))) (node (node (lf 4228128791) (lf 1008926172224684122) (lf 4228128791) (lf 4228128791)) (node (lf 9224227823600260169882) (lf 1022401787338113038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338139) (lf 7010591488410552565774) (lf 6510338139) (lf 6510338139)) (node (lf 16712016089) (lf 855775192826740774) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 303109) (lf 3359023) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 8264979110216524578862) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 1044959919126413348) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 8191048005539336503318) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11611021453) (lf 3375461) (lf 11611021453) (lf 11611021453)) (node (lf 131403519221927) (lf 1117018059967332406) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159822) (lf 7969633027961332547596) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175177957) (lf 6789122479731647971354) (lf 16175177957) (lf 16175177957))) (node (node (lf 1677910037) (lf 11678048302) (lf 1677910037) (lf 1677910037)) (node (lf 101716973625493) (lf 9371954915616207143002) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 8191020979543525720078) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 7969849211738563002400) (lf 1728691) (lf 1728691))) (node (node (lf 10551960982613844508686) (lf 1080989263955099748) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 17114325179) (lf 1022407285298987028) (lf 17114325179) (lf 17114325179)) (node (lf 1144037465621479638) (lf 8191327224318187470862) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 115457101795695841518534718) (lf 891809487940714544) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 139271) (lf 3227961) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 9372026949020989390894) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 1130525564072607792) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 7010501420816051503126) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731789) (lf 3408241) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 8855401027962940342330) (lf 1450033) (lf 1450033)) (node (lf 15101206733) (lf 6493974566855176880140) (lf 15101206733) (lf 15101206733)) (node (lf 16175194287) (lf 855768595756974106) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563877013) (lf 1144013269854748679) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407757334) (lf 9372063005305799114848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 6125012664882062114830) (lf 8120901719) (lf 8120901719)) (node (lf 8121147479) (lf 792723698397610020) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013838499) (lf 1144050653720461432) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1022408384944848918) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 7231844334202947633172) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293443) (lf 999900278654730296) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1187973) (lf 3293509) (lf 1187973) (lf 1187973)) (node (lf 33538393350157) (lf 119858847760436) (lf 33538393350157) (lf 33538393350157)) (node (lf 7315496973) (lf 138003608223804) (lf 7315496973) (lf 7315496973)) (node (lf 9150666052578913616040) (lf 7969786155846221561878) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 117661435084876) (lf 16174686383) (lf 16174686383)) (node (lf 745555) (lf 7010510422517748121612) (lf 745555) (lf 745555)) (node (lf 16175194289) (lf 7010501426313609642016) (lf 16175194289) (lf 16175194289))) (node (node (lf 981886983751221386) (lf 1144016568389681159) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622825) (lf 1022398488668962828) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454455960) (lf 8191075022739054264334) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 66527500640313) (lf 7674701308757696561188) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125905692598437) (lf 1035922479140749356) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907571876035) (lf 1022413882771505178) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876069) (lf 7010555462912068419604) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 972886377069330492) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 7969930297422576746566) (lf 1204359)) (node (lf 8486285992611741450374) (lf 131952938975276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 1022425977802244128) (lf 15503909063) (lf 15503909063)) (node (lf 108203214782563847118798918) (lf 8191327227616722354196) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3178841) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 981896874993221686) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845521) (lf 1022439175163199568) (lf 16040845521) (lf 16040845521)) (node (lf 1859787) (lf 7674728322658879438870) (lf 1859787) (lf 1859787))) (node (node (lf 810731505810817156) (lf 11543814188) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 9150611998930776129622) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 7969876222341210996748) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056437) (lf 7674674284960909033504) (lf 2056437) (lf 2056437))) (node (node (lf 6375858209) (lf 14630838362) (lf 6375858209) (lf 6375858209)) (node (lf 1564735) (lf 1022413881966198798) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 855761998687207438) (lf 69825364451415) (lf 69825364451415)) (node (lf 9187586568371679461560) (lf 8191210143922015158310) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1351813) (lf 3211569) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 112161863598126) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 1022421580158320678) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 6493974572352735019030) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1171471) (lf 3506533) (lf 1171471) (lf 1171471)) (node (lf 105015105904807) (lf 15435874358) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843418185) (lf 666609714691473420) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676909) (lf 7674566195271317061658) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797333) (lf 98959670804487) (lf 2214797333) (lf 2214797333)) (node (lf 828761849185206420) (lf 131956025983066) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976631447) (lf 6124994650483552600078) (lf 122609976631447) (lf 122609976631447)) (node (lf 991349) (lf 7969876233336327274528) (lf 991349) (lf 991349))) (node (node (lf 6509830169) (lf 1117019160485757030) (lf 6509830169) (lf 6509830169)) (node (lf 12819308721) (lf 855765299705135124) (lf 12819308721) (lf 12819308721)) (node (lf 6510338081) (lf 6789077440436839301140) (lf 6510338081) (lf 6510338081)) (node (lf 17114718399) (lf 1044931877553012784) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 598021) (lf 3359035) (lf 598021) (lf 598021)) (node (lf 11611234467) (lf 12080037940) (lf 11611234467) (lf 11611234467)) (node (lf 1794251) (lf 1022424879901212728) (lf 1794251) (lf 1794251)) (node (lf 128108608659657) (lf 6494001593950499291158) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436088337) (lf 3539313) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 119859250413626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948553) (lf 7969714092754625363980) (lf 16174948553) (lf 16174948553)) (node (lf 2089199) (lf 7231979445490303877146) (lf 2089199) (lf 2089199))) (node (node (lf 7969822190145161576596) (lf 131950455947318) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136309) (lf 131956697071716) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901705) (lf 7674539167076483022862) (lf 8120901705) (lf 8120901705)) (node (lf 8523800631) (lf 8560081973902582349860) (lf 8523800631) (lf 8523800631))) (node (node (lf 8338730055520019054755) (lf 17046757502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 855766399216762902) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 8560009907512451268628) (lf 15101272225) (lf 15101272225)) (node (lf 3383707) (lf 8191210153817619808312) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253521) (lf 3260743) (lf 1253521) (lf 1253521)) (node (lf 97318390292645) (lf 8855464075059188760628) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 972881979761164350) (lf 130306155323589) (lf 130306155323589)) (node (lf 909411) (lf 7010591492808599076886) (lf 909411) (lf 909411))) (node (node (lf 5570207763) (lf 3359103) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 119860458373196) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 7231916387398939181068) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 6789149504627947126816) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805747853) (lf 1026932871938015239) (lf 10805747853) (lf 10805747853)) (node (lf 34638710399003) (lf 1022407284762116108) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066907) (lf 7010501416418004992014) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496542763149099064) (lf 8191246171619522560036) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8412490009117514285188) (lf 102266124582956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 1022424877887946778) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598382910851810972958756) (lf 7674674278363839266836) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195157) (lf 999917870841004092) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p36420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1842889c7a92225233602888cca063010481847d38fa6004a050c0cb013e028435451a180da045c3ff87e2a33f10842f983e30e714676350826d04d61ce48cdc4fd09fe00c28cccf871f5a0d3c73651978316061404b80bca32b1b343105193809a014416751918f461e9456f518f8d6a078c13d518d8b3a168c59a518b8f461e845a2518980a615228c3c6cf0eb61eda8c2c5f50d42080414851838bce17a45ae51818eb61d74593517f8da21b34528517d887a110c1f3517b8daa115425b51798ad615228bbcefb1bba0cac791402180e600841004ebd9ae2391c0d08ebca2eb23fc45b51738bd21b3c3b1820d0c4145c60a090b2906b237441a516f807a00fc5de8c2f0656316a820c25b208145b62cf87aea2d700f401d818aa2d314bc39c5167863a1ce28b2c7a504b60e841c0516386020a5a8afc03d007e457a8b0c03d007e415a8afc373067d457641d8864a0c3418438d515b845231228aad15500d9456603691550161199636986308c2317bc3a486650c2122f646e88bca2af1b3430f47e591da1f94036513789a241fe89b806c900f23e440348e391fa238c38d47ff91f61ffa3f7c7ef20fe0b9a8aad13f0fc5454e40a81c2a29b45348a8c58d229f1644580514d966a164c57f514b82a204b28a4c30f0622297a426c8f51099451e3a288e591ea239438d48a191da22823fcc8f90ff145163ad86cd096e12d42ca84070f6e435430f514387422b2a8a0c591161544fe47d87eea27b0d3c859513b809a014c25a513981e2022a89bc7e511da222289ac30301152076476881ca26703a4045513182ba022a897c307060a022a896c6d705a144ae11881e4a2531ea436f845f0f861ca42c15127a226162435485030a02098c892c25f0061448e18d831921b144863d283a51165443e3b2910e912f23d444b511f81e6022a434c86f10d1447617582cca237213c463c8dd118d42f63d283a5217944660b990fca22f05cc81c51158eb61b343d751138d3e1ccc2c4511188be1aa2887c12906b1443637186a8a217136425a510988aa121a883c445011540be3d5902d072a40bc18c831b21b51f9e3f3806ca05b1eac353826b04da40b2882c81510af23b442b485b915e216a881c4f90a51234636487ae8d17234434550eb8d76117c87551018dae0b3287fc515202541563d59054a1fb1eac13383b5072543ee13386a8a1f3135c2f150e9a1d2225a1c7c7ab04ce0eec370838f0e561f0a87ac6c121e943de13090f581760a4a3dac7a10f6905d63d5826d02ea0e52879c1291d3522ce3af87b28fb71f6c45950b180da42c41b650f1821204ca877c5550a5115c616b83d28adb15b40438570a1db1eac1db87c28a9f0b5c37645498a9e1ca42a447b18da21e843af83af0f6143ae36a86a8a1d323d448250e788c2117401850e5883e1dc431b84bb09620b1407480caa1c71e843ad86cd0f61188e2f48622a1c317c436d841f0ee218da86fc45521994376121823d0c2523362f885f5043d1f7e3ef88cd0d1522ae3ed88aa914f23f445350db88ca118c01850d988b6115c01847d98fb2229a1f2c0a507ca044401850d78c76188286ac8c51209434e2f985f50061434611d82351ec5433e47f88d4906f1ac486086eb106e240446a50cd8d824242865c6c921931e843d850c78d7a1aa2862c1db0449430e13382d0907b17bc35f90908fbb1f7441e48399072231647a88c4a183095416c82a4a17f02ec14a50bd86220e0285dc25b06220e1a85cc4f50a4d1ebe3d087ae9077237441d50b7843a1b7411050b58202047a859c36b00da42c642c87e791a61f9a857c041013611f405e4349807e08f40e98200867f0cfc3928348820b041c0828738a15b0c4c1c750ab8e561cdc2a350a98a5a14d439c50a7a14e3c2411d8f18a14f08dc11c8f24a14b00f40aa808aa14718a421f907aa143074c0ff81fd0e9a0d0a84fc1d303fd4276028825d04be087a84dcf3308563cea84cc6bd0d7219c215fc2bf0716425e0ec826ea12b1294849842109320f6c2435093887210ec24350918f560984354508f82ba112c843508d8db6422e22a86a8a11300ec1458483017941ee028907aa10f0144120808aa10b08dc1b350838b021aa2840c4590d5141fe47d883ea0fb020c040806f20f708840178420a0f3174c83bc70709e141d6029843f011541ce0bc8346a0e311243cc87070ce9206e47d881aa0db08f4836506f87820f2c7d9506d80a2074c110506b856641a200cc0510482088400c808aa0d3014411f822290f323e443c44e789ce022a833c37706f2022a832c7a10ebe0ec43db50638892022a830c8e511ea218a823c7a90b52411a82fc07f0add417627a85550a4d416e37184ba90bf240442f50598f420c443af838720861ec23ecc7d9120519be337858aa0731eac81c503f8bce1d1435a903ea0af0c4c1a3505588be161a829c5ef0c2141463d484590b11413e1b98342a09b05a41c348b191fe22c20dac1290369412e1fc8030a0931ea427d85af208f117c2c150458f5213ec2d7845f0b15410e481886191fa2182820c30f070140fe0f18600a07b1eac1c7503b888a19d281cc261072540de1af90358aba1df2819c45f09f6162a467c68b120623f4467503187b610e43a4840091ff240447f502f8b121cdc1ca502d8b1219be2808503006119b633680890cdd) (ReplayFast.packedGroup 6 0x1dc420f862ea50f112c33b528583c61d142fe5283876222ca940c30d11c949fe481886111e549f61d987b2a4f70ecc36887b4a4f31e2c3175277874e096c479527584ba0b42939c25d0d5149c606b80b0870b05a41c2526f8c7a17f2936c6e107761f0a300c3f10c0149ae189919d215949a6106910ea4cf439c35452659082215c1b651b58e9a46d2931c03f007a0cfa930d19d0729497e26b845523e71b6c8f9525d8d7a496e3a69052a3cb1d248f25259812a00c2905c6e12415495e2ad877ca4ab1da431b52538d9a48fc4829064949f1b445275251876a48da927c129249b155c2944a638622298a925c313072949260fd8612a48f40e41e390f6a48b43548b952438ec608348b9911ba2360d4a920c2ab03420d6291fc5e90ec6239291ec313072148ee1368392a47318e4318523784ce42b291ac1291d3148ce05d86c104ba0bac1495231831a064474c522f826643c40858390a45b0c44887522b811202142bb5229910a14a2913c11d011548960e4808aa44704a43b290ef89ea43ba531c30d14c5440e0949102899b10d4266504f8e96413a910c6a70525487e0948765220548760a88130a4370eb41d18a38a433090411152178dbe1f0a90ac07f09e1484e1898342a4233ab40ca8db6a41f17842ed8f4ca41b0534096520b87721f0a904c7ff0fc1481e0fd92058d7e1862901c3b723ed480622c91eca3ff05cc82851fd84ae0c3c1c251fb9192218a8fcc261207941fe1898738899b41fc26651f784c242b28fac4590b0547963b491e4a3e7107c25851f187be0ff28f7c3b5236547b636080bb091947ae1628636a1d343a429451e9880e149a8f3c639080e18ba8f2c65d23b5478e0b98394a3b718bc31a868d0dba43748ed821ca3c31b7431751df83ae07f28eec173205d476e0e98612a3b3081c2038636910b226c44251d78db21db431b862f048619da8eac2430439474e05084b4a3a3224c47751cf8d7a0fec82951cd8f420eac18787b711c6240a8e5c35b0681472604e80caa38f04248e2c14f0259470e39e863d0ef547061308394a37f093c33a51bd908a1f8a8ddc22f0fc946e63f1884505c946de31e91278d66449a8dac1fb068146ce133903ca363135c8d7c455096146b617a82f1011546ae1878386a353117c2c151a7846e42ca8d2c2450409468e1268670a32b0bfc17d808aa30f042409651858e7e458e2ae8778a2b31f8c42282e6a2af15242a384ff025945162d3912b89f6160a893c3f10bf543962ad8778a183096c1c350bf8bde414c30a871f0e9a0914354827f03f942ee1268674a143225c29344b38d3612ca84ac3db084141e62ab8778a0b31e848a2504d8db64392820c03322b124063d491268143013405048fd8bde461241bc2d9106d19be3d4866e91f700fc85048f9888e41e247ac053212923ce3d2904c91db0e9482c48eb8bd24652474c7a1230d239e3d2904091c317a48ab48dd8d76458a46dc0372255234e36590c091831b0485f48b9874242ea459c7a111650e0e3d283828bf7179c2fd4117806a045a30fc5e90c3d079e01b81e683d300dc0f441e5806e07921f9c03907e502be01980ae815700cc05540ad806602b2058c033016104ae023812a81870114061421180920842109c0490425083e024820e83d700dc0f5421580920852205c04b08151036025840c8813012c204441180961042207c04b081d1ece3d087b28c4317a4310488f91fa223a45ac8fd11711fa648087e891272404460488b9202224a424c901109120ae469882a903f234c40f47f391a61fca421c8d3108521fe469888a90fb234c43f487591da21d2414c8ed10512006476880090df23b443e485190de214244dc8b51135224645a8890902322d4408468b91ba1a2a465c8dd11b5232647a88f2908f23d442348bb91ea22ea436c86d1195229643688a4911b21b4446488390da220a457c8af119121164578844905b22bc4164821915e2082229c8fb08a51f5647d87d490e723ec43947d391f21f4a412c8f910491c6e475871a910b23a438d47eb91ce1c6a3f4c8e10e35114e442845280db1fac03647e38fd201b23f0c7e300d91f5e3f0806c80271f5c00947d58faa004a86bc6c70bd2435a1c0c7a507010e1e3d28386870b1e941c247b78f421eda2bdc7a30af517f62f385fc8bff179c2ff46018bce18028bec5f322f9452e027914a8ccb17c4332517b89b245ea87bc6c121ed44a62d99128a18b014486250b780a242da86ec5ef21b942d601e90b4a1e3013c87850338f5240ca856c7ab2159427e11e909e857f028c15f50a38486428a844c0ef211141c61279070843b014410e421f80a2087a110c0510441089602882248843014c21047c38f4e1f0a111c051044507fe01f81fe8b0f1ea42c345858f5216121cbc7ab072d162e3d4858a8b071ea42c145898f5216220efc5f503bd0f9e2f983e68c6f17c431b412f809e04ba099c04f026504c602781308197013406540bd807602f208fc03d023d04b6027812c8c2717bc30946178bde185a31ac5f10c6918ce2f886328c6317c4318462f8be218ba0fec03f03f9081601f8204840300fc1004203807e080a1ffc04107fd0ff602083fc88070104201440180821002202c04108090e463d5839087271eac1c943958f560e5230ac5ef0c2918662f78618804300fc01046118d6e)) (q (ReplayFast.packedGroup 6 0x104421183ed1e6210c4212842d1e763ccc79a824d0e1641d401d842f09361274249848f0d2a4264360862905aa0c22217c3ed1e6210c479d805f1e1a10b479a870b085e3cdc21185718bb613c21f6c05f1e1a104402083ed1e6a109c21a8f331e76093483a43ed8082017c786841108460fb4126808b084610bc79b802308220ff426b87fa87db010402f8f0d085e3cdc20884232136014c1ed808b048a4b7c23f83ed0801017e9668f33084e3cd402f8cd9084a3cc424080ef0ae210bc79b88f925b24b3479984271e6a017c66c84251e6212040778571085e3cdc208842325da013c88384050cd60faa976c423085e3cdc02f8cd90ae24b3479984251e62109c79a848125da10441f552ed8f0e47c42a852cd80be33642178f3725b214cc29d8f391c8a4bb407192cca5db104402f8cd90ae200ec16b9075049e0f4a96cc05f19b215c42178f370822108c3cb8572a5930c5c1bd52c7904a084295ec0e3257515c62118f3b213610d42188f351e62120496e405f885e3cdc208842300be3cec84d843508623cd479883db07fa15c496492d880bf017c77b803f085e3cdc208842304924bb479892bd25d6008c1ed92c701154bb602f8ef7049200fc2178f37082210942168f331e6a41d40748d6f0f2e1094799842f1e6e104421192c90ae54bae3058400a5d3043c39c52c9885e3cdc299853b25923ce2973c7390feb075c100433d849200ac082833d0c1208022b8c4d70add1326305867680bf132413a805f0fea3754973824f0ae14b9e01e8411084641d40458f3300a210947808f3103a24b9a3fac4c900be10443fa81d11e02014412191070a323cc23fac4c900be09d420887f506563c7412785191e624b9c88347f580d2019403581e5104220143fa8007822e001c05552e780ca01ac211804d004635bc200808f0bee4b9a971c53b025d4b6e96881e48993426c79d84311e620f6c21a8f3503c210bc79b8411084610041fe86bd07db184c3a483eb8bb615da02fc1e1085e3cdc208842300be3cec84d843508623cd479883db08020ff435e84ed0c261d242bb405f89923cc42168f3501d235bc047827500ca4b9404084c91e6210b479a80e91ade017c00684251e6609d4035842303ce17dc1f683eb0c3618a496d8f0087d70204272867080bf023c2128f3304ea019403580ab0fe21fd43f6881d108a1fe402f81e7039e07447808629043e0a64965405f884a3ccc032805f00ba01ac21185f707d61f4c0e781d11e0218a410f867105321b9417152e18a3a15ba264c27500ca01ac21184c90012023c6b780e91e6a109c79983db08020ff42fb846703ce20743f880b0899313242178f370822108c200840507b64b1e79984271e6a13b43fd44c9810209d42178f3700ca01ac21185f725c6119c05787f10fee207444681e703a23c0497085b909da3cd421384c91e661b9431492c6a5c7108c1fe83db1e664b8c2138d6f01d23cd2973c1e725cb20743f880aaa5c70b5c05480bf01ea138c970c42f1e6e104421187fb8f2e15da217c4291e66014c2178f3108663cd421b8f3b0822019424e8d6f25c2119c24084db19b2441c0478243049209347808ef71e1a0a7c13a92cb0ff602ba970c4291e6610bc79892df88464b761ed83fca5b70194035829f011e0844057913f104d10462088f3708663cd42148f330932127479c8d6f2592104479b814b0a2a375296cc49d1add4a560868132882301ac211815102ba055c7228f1d1baa104494a8f35084e10b421a8f331e623cec84a841b0c52186c780834f080217dc3058ef7065607440f492d784264b564128818a5a3208440252958bb60544722929508224b42969c34f03a2084a968c7970ad94b3e1ed90950cba100294ad09b09324b423fdd13f0ff541de94a80ac98370cac08b88030fe6207c056800903d1104603f856720ee15ac0a88e4502ae375407c815d1e3a02149678f3118363cd4208909b0a664b4624e8f39259b06bc6b7441189b21474034806b08464b3433a86771e66186c2fb860b1dee0cac08b87fd100621e440f8411002207a260dc455259e3cc42b581511c8a01c403c80850846306460d8427086a3ccc79d852f0a7214cc1ed841f1e72181c84c86750e721b548bd86a9013e0774018810f034a3aea967c56b010a108c2188425085a3cec7998f35259b107c26c8674a0ef108c96792cd20ee3cd2966c423084e10b49668f32a59f108c79d909b08624b3620c83fd1e614b2e04780c2a59306bc72252c78f2e19d2303c60708011c4e3898719258b43248218380a587091410052c1848e07fa95fc1d103d2084c2fb861b0ce5441e0209106801f1f9c036880b110604ac0078408a26f10cc2e680df226d4af63058404a577025405e52b988aa47b295bc4fb0a95223e44788f0a56b23243bd52b39ffe3fec2e28f2aa5631d643ab8aa8a55f1fa447752ad81a6034478952ab81be03546b452a9806a00e401b8de8899f08ac10a44c9899201942674c45992a311430e8ca6a54f466c2a548e18eb6438c86a88e0a54b1cac39b854aa547096c153509588724252950c8c912094a7e0e881e4a53b0a140ff529b829a04c294cc1a11add4a5e186923e8d6713d492746018d66180294ac7f310054a4e1f18504a5231d4c3d9519da33a40f2947c109025d4a361868354a51704a41aa52898db6) (q (ReplayFast.packedGroup 6 0xce600a801d01150cc619c83310e71510e21384ca800f44fc003544187ba0ffaa1fc76b0ed21082a1ec33104010cee12786728667047c199833b0e71026e36d86308133026404d86a8a877111c0a885370add4bae22292eaa74308f49d054398102022405e802907f950de1eb861d081502be0478471015d50d60a8928e81d700ec075808aa577120c95d5433892e128c3544571888e15c2a18c4b308aa12c497693ef8dc64fbaa17c5b524d950b61ef8402a85745045a25429894e12b4354542785620af4354542581de11ec04d80bca84703ec1958116a843021404386290ce94fe611693f88993111426446098c120d22a0fc7e310b60d9aa0ec049085618743f1941b905a084aa0cc401005a047aa0bc02f040114fe29f810d025d5056084914aa82708cc1a68366a0bf020c82f541188be1622a07c21f281b009c065540b845207440f4506381e6418aa04cbb90c3a2f12a03c52317dd501604e90d2a7ff1a849ff5403a7ce30b462d832d177550060688ba8a7ff0a545948292a7fb1b9c61053fb864e050408b53f986960d9a9fbc4470aed4f8e2f785f114fa2a043208a7ea7c3044c8694ca1a7c2324c2168ca0a2b74f8c8ad8c36a7eb0cb494f53f38e1219b29f8c0e327df025406553ed807e00ec14a53eb8fce1ddc42c836ca7d3035c96fc09101552ca62f785f525852c7e0ab8576951f17bc2f88b2925be2c7a544ca8f15114f9e9f38bbd064a2eda9f3c327065630ba9f2cc3d064e2ee29f1c235045e30aa9f0c435086232329efc0d701be2e32003c7ff000d4f7634b869f09614f4619b8b48908b1b9c42253bf887a4f42592c15d087a15da591c5ef0be22c74592864916452f065e0851718f52a3e31d8a8e969b29fc31e8a86969317bc2fa93be968f2d245a3864916992d2631e864116914f6e2fc8c1ca7b31c9c399854d0932152a9e5d3d72796308a9ebc5cb0b9232729eac5ef0bea092410053d38bde17cc20048fd80ee020407780f311f94f462f885f30a661082422c29f10894f3e22083fea79b0d3c5e953cb8b8e30829dec03d27794f262208400a78f1104077848109e14f1661685f918bd46f68de82dea7870d2416653c1a326434a9dfc2470401325e64b8ca30a462faa9dec103012e434a9ddc087010a19c29dcc17102da00c29dbc6c90ea64322924c74d24914ed6346869505a14ece1a493a10d7e414a971c15125c54ec60a8853b275f10f42b953ad87b610029d5c45f096d4ea63ff8116a74f4c5c09953a58bee10029d1c241044142d60a590b4a743074c0fe539f85463e1a9cec31904d640f28eac63723aa18ba9cdc6190492414a333c69d0d2a199c38753998d7a0fe430c53978d820a5299dc73d267549e63b492790e714e566898f7104ea3ef29c9c3d327231e143c78738a71f1c341e9538d81ca47229c5c7050df21aa29c4c4590b0d4e1e27c857aa70b1d7c864538388aa13648f9532fa65e23ba9c0c77124d54dfe0158200a6fb06b46b6537b861a1d943f45379883e4a249b785510c6e452c121802b04394dde2d887c2a6bb4d743745375829e04c29b9c07f02594dc627d8546a6df107c3b88546a2db1d748b651538fca454a9b6c6bf05254dae3248778a11b17c4846536987d217ea9b3c90511921de2819c869121643222d3c5a720654d8e11c80d905c702ac9b182e2a6cb036416f80ab26c744fc41f5361a6721de2423c77923a2187a285d0c90d060e02197c84711922394197850b0ef94d7e3bd935d919223629adc7710c5d4d6695090c8a6af47c41fe83db0a8d4d561248204a6a711142025351861a1fa29a7c65d0f3d4d3636486af09821ba29a5c25707014d2616b86eaa68f074c10e534589ae44220dac3b10369472e4838905117a23242fe877b03c2472a9a1c72b06814cce9998906a68307ec35f828ea67f22d446b52b5a56a241299ec6490bfa4ce43bd533b8c9217ea99cc8b511e14cde18b811b06854cd631d85faa667232c37553318e521e7a997c8ff0f5d4cb686787aea6570c2c994c161070d4c9e0b9932589f64142924c6bf249149ae3d5926aa647285c990c58d14294c7e085810d0f0f1e443c38738a63b0a8c107531b8656079298cd08d08414c5e086810b0e714c5622a86e324e54c4e132821b0dba0b32988c02b24194c3e97f87d6a61b19c492a8676892312443498488a6170c641358394a613045c1b3885b10094c1e30e8210a60b1afc309530386a2187410953018c3a08442078883105d422e20083fd0d7a422a97fc825041e0a6406552fd888a125c354860308fe0ffa312c6250a72108297dc6950d4e123297cc15901ca441a379c44909e21bf437986a8a5ef0cdc08f50998e9a1862407c43f0c52426484544b99106203a259c4b3097124ee02580471d4d24b636c87c2908b1f8c42282e2925724ec49683a512554b1e9638818a5eb02142ba52f381e613c2978c07f0ae94bbe79984f0a5db1a3434d848c941b15742aa8a0ca4e71b0493952df8c762c9296cc42b0fc94b3634986a7051d426e1b783d29e6711ec24186a891f3052c3fdc101025910461198037008e04ec3f343ed828603e4291812a80bf108c02f8f0d07da03cc79a8427085a3ccc79883db07fa108c02f8f0d07da03cc79a842d1e6210d479d84271e660f6c20880ed085f115424644118c0610021f6c05f1e1a) (ReplayFast.packedGroup 6 0x3c2c090800f0102009406580191f6e12ac7de81b11f660b14837919880330484207861b00323e1c8cc861d049e3efa00cc0850102022400c82c5289941de0238121001e020403380f7005a04e40c68ecd0222043c0818df5006a41dc7dc80df0c4a1f9c3eb880b10f204ac0cc819728d23ef47d98d8b23920b142558f8723323edc1279393081d504e0e8820ea72718747df52bf807210b43f3508f803e005c0ab844701151fb621e808a801f003c3f68f0b020239b4081947a8c4b108c21a84271f7e3edc6258c4d085a10cc7da86251f751fb600781530fda423ca2346258c0e189439c508f82063b340808e6d01ca51f23f6d08f1f72003c01584230fda3eec225843d08863efc7db8fb507ae046c0bf946119f61fc42398875257e0fca3c4c7890f2a04123f6c00f020239b40818ecd0fda3edc198c1a506611fb600781011cda108c8478fb90056148c9c98fb5088a3efc3f688792826103a9c9c1011cda148c21183d728f21fb63f69460a11f003c0a9908f27263eec2888fb4a8df1fdca36c88d09955156a2a8fb6801f003c97c8fbaa8d7220c036544d9f660d347d654138c361874a36531f88ce02b295fc5f70bf208047ab433d893212ac7dc80d51b15003e19e8f0b001e3edc21e931f1cda0544a2392bf28d54c7ea378fb6a57f038c78584ab1f7a066473681090301003e19e8f0b001e3ee422392bf1cda0544a2380e928d54afe19e8f0b001e3ee483bc19928d203aea268fbc801f41dc0758fbf1bea00d4033833d1e16037c96c88150856012c95f8e6d005606340cc81971d9a3ef47d9816d038616e43e085b707861474944800f0442466295fc33d1e16037c83b81c302a217147de8537026148963c68783262d0cf66fa801f002e056c19e9224a0ef37d409a8137028605047368fbb1f5a41dc313508f888e51fa3c9cc4b189a10f429d87f30f2615ca83bc02d1896313422187f3262e10043a6908e8fe71e24a42433d8886189a075cdf5003e1fcc19e813f02863c2c0758fba867b1fcc19e8f571bea007c00b907725f23eec22580eb1e164afc04580e328d54afe00f80eb1e16112c03380f7005605440ae8e6d1f5a0cac08b87fd10062014412881f10b6504c7d992bf043a0b14a3552bf9f0e466495f52f98a2a37d2964c4490d7e1bf433b5077867a3d5c6fa8c1b0eea019c07b94828fe733ec6fa87f3183714547dd47f3867a3d5c6fa806701ee00b46258c4d089614647da860708020ff42fb846718361dd498f879d1cda3eb409b832b022e200c40287f3103e216c0f4836900124be40564c1b88ce112c19e8f571bea019c07b8c4b189a5224736813720ee056c0ae8f0b1f5a035c60d50779bea3134625844b291239b409b8467067a3d5c012801f002e00aca2385730aee03348cd84ed1f7251d439c810f25923b347d6809120ee508aa3ac51d1bea39b409b8047067a00d4033802b0e5614e43b883471f6e0884a3a84272332003aa44c151290f4c5ca42c53d0ae5520e3ce8fad0656045ca40c805052f216c1b640eb889603aa146c28d0d2a0a5aa3fc15b01e2511aa3cc87908114be6090801f002e00ac066808b02ba056c7d691991e160d3410e80d125f10cf66fa833d0c4f14647da44b9825612e4206433d805a4baa033c0671f5a08ec7df82331eae08b47c382270056312c6269479067a189c110547d8342362aa3dc18d1d9903ae0ad80eaa8f300b40338fad04663d5c11d8fbf25d63ed428c8df480cf019c73683cf1e16065ca3bc3c31f6551d60ae879d06f551c6a388d8aa8e718a4110547183423b32a37d46f095651aaa37c1991f7951461eb8408a89f111420053a99bea040c0d18ecc8c1305743ce844b0ae50cc60d08fbd0956362a033c10b021a089c0338fad029e0cc41bd83cf0c114e4e00f8017088244e2304cc4b189a0f0c9c94067820237d4016823304763d5c7df92eb1f6a019c0a8947480cf08ec7df802d04663d5c9758fb5020237d4a3a802d04663d5c11d8fbf18963134113802b045a3e1c1108627262e18249758fb50e96112c0338572a11f0dec3c487938f2a4c5a033c2270056312c626851d00ce3eb4198837b0ed64c5c3c987491f7e080411a8f5680cf04046fa806b00ce089c07b802b18963134116823304763e1c7ab8fbf044218a4313861b1f6e4c5c1eb8609081a0c7c9d4887a8663053ca38810d189631348478f8704523d5c19887710261423e0848ecd044e00ac10e908f1e1651a40c892f9a8a2362a847c2270202513c7df8df5003e005c837947301ca4be4847946ea8eb145c7dd547382123b340d38d8aa89f0424766810d1896313411a823b1eae3eb4198944f079e3c2aa38c227005651c47df822f28d951c60808df5044e312c6269473262e1d343a594710ce551ce0808df502123b340858227003e005c38e8343029e51c4045944f03923c2aa27c14f0326513c2a28fbca8e3112c222946f9f76145c7da546d84423e1aa35cd8b28d306540c78e6d02123b32a33c3db08720ff2a32c4430add518e0bd8ecca8c305fc0bc8cfb1d9a036c23980910159517e3b785b5242d51762138408a8b7093c045545987923ecaa2bc17f19f5515624e8d8aa8a71a4c25d5451858a3ecaa27c18d026239b2a26c4a11b15512e080812ea893092483a52d980964b62a23c017003e022aa22c1d70639)))) (q (q (ReplayFast.packedGroup 6 0x4c763a48612a6071b8c25a53018c16080297ec23b02921f9297cc0e723914bc634e86a70975475e8eb866ca5d31a3434e828ea5b7210c40b519988fe180c20251398ed61542034c0ef00d1418e12690628147029405186a8a25b124c35450ff81e609343858308a12303c4278507f8e1642ea83bce93033a3512837c5df0aed40c618a80309f7f1b5422a86b90d513ede0a691389f6b1eac83f4f87a3824244766c16f02d6434a626c6b908aa45eca138c1b81ce0282538c24705190b4e04192f085970b4c34e82ca854f1b2c153489f92161ed2406c6e10772099c1e882d08fe70f2490b47d58626413a0dac5a5036914fe0a6853f025e140c2c1479583e2077a244c489091a1af49d647938d5a4cd23c4c8d11162173a29fc14d0a7e4a3c2c4478789f616c42c141b5a50606d432cc8111211189e17b912c8c0f43fc70b453784b623b2049c4b3212a519c22a86db096d019e1fe946707ba12c200cc3db2115004606f9152801f003c008851d003239b404281308023024c7df801100ce3eda049c0931f760064736810125f1024e31c80111f6e006473681011bea003c0428089005a312c62687930a763eb42b98421287e1b6c98b863120621d243a5823d1f6a3d5c2fc832b14e1019e00c8e6d020237d40338c1a80d3120405e4067803239b4085810d189631343c393b080230064736810b021a003c0428089005a312c6268011085210942158fbb1f6a3efc3c38607290d004600c8e6d020237d4034800f01263e1c11e8f5704823eb40848ecd2846006473681011bea019c0348803100a216c40f87fd10f2003c0498f8704823eb411e8f570656090c7df840f081200440f483318c7a0db2049c04b00d2006473681011bea00d400780850102019c07b80250126362c06582990f123eb431384a11f720cc47ab82491f7e1874207887b110221e43ff882d115e227c3eb8117042a0d7c32c8131098e14dc2b18fba8663024c6c5800f0c4e12847dc87891f5a01a400c8e6d020237d404480f7005a0cac08b87fd100621e440f833128164e947da46278f123eb403480191cda04046fa81091d9a003c31382491eae508c007862704923d5c0e880191cda04046fa87891f5a0cac0498d8b0102009406586e30532101c0448067005a312c62687fd100621e4412881f0812083ca0583d7069617dc7da8fb307fe0b0c22a92fd0961189e3c48fad0126362c0078081004a032c371829900ce3efc30e840f110220b410a834b1f660b0c00c8e6d020237d40078089005a312c626908b0c4d1e260498d8b004a003c04080cb0532019c123824f1eae3efc0e8930081d7064c7664093803239b40848ecd009601a40808df5006a019c0498011081221e43eb80d101aa3c2c7dc85151f761774a1d81a91f79024e0258069003239b40808df5006a0424766800f00ce024c20784090c3a0f5c7df8fb50492093c7ab8fad065603ac3f38803284503ae03480191cda04046fa800f0102019c07b802501aa033c7dc8cfb090202f408b827125b5024e00c8e6d02123b34049804b00d204046fa8035001e022403380f7005a21ec43c87d50fae0f5c06a80cf1f6a3ee467d848107f901a600c8e6d020237d40848ecd001e0214040808900ce00946258c4d00d2050c0a08fbb1f5a09043c987f3048e093c7c38fb7262e3d5c7df81d10f2a15cc28e85371f7a03ac0d48d8a81d7032c14c93008033003c04280891896313400c851d01d604dc09d813d1bea3eb47dd87890ae503ae00c800f0112147404280eb1f7615cc3c1880d1f7a006428e80eb1f7641bc0d28ecc901b006428e880d01d63eec255906f28e1203600c851d001e022404280eb1f763edc292880d1f7941be0078089010a15cc6258c4d0f1a0442406c5d30add0cf604d84208223044497440eb8032011c03385230a423edc7de833d095612646c58fb9086603ac76681031bea00d43f287f128d24e4c785480b811e4662075c0190a423ef42918fb7095651f200cc019101637d40818ecd03420694075480b983641dc785945920de3eb409d90771e1600642ee800f010a0224033834d1016203442d836b0eea15da8ccc0cf015941be83b8f0b20de003c1208f87048e3d5c0e8824f1f7e00640338351101620344169303263a5152405c0f7025604dc9d44019a0ee3c2c7dc8019026e04ec6fa8fad02063b340d1906e8c4b1af43094019803237d4312880b1f6921f614186a89017040c766800f01020224012802d189631340d081a50346362c7de8fb3019612bca2346258c4a00646fa81031d9a011c03380f700724afc40591990255189600c8df520ee3c2c06d945686630f5ca2e4019806a011c0078067005a189440f8019257e1f9c7da84351f7e090c124824f1f0e3d5c7d681d1065607a42fb944e803341dc78580db19f6518c312887d105603546c58065001e0204033802503460cc40658fb31f6e0a64162801928ba3e1c008820e8c4b41dc785800f01020224012802d18963134405862501b6035467d8d8b019605ec3718ecd0a32068c7da8fb3288f0b0c845462581ee04ac01a91991d9a04440878624a333011c007808100ce00940d083311b163edc065842728d60062312c0f70256045401a90771e16011c0908067005a044c31287e50fae1fc443c91991b164e4e0bd8cfb08e6023c0565199a0ee) (ReplayFast.packedGroup 6 0x9940ef55638d7e18522d3c1730b4d21d6444887507e5558632087550ef5557e35e8614aabb1d34930553f8bd254fa009c82d0025556e0b0955988be16a42c35167805a00bc8b3555784d20994018555588ca118c818803103de0d02913d227067d226e44d8866aaa71ad42fd555181764bec87a54c38bce530a47dc8fb067d553e27d8738aa9b00bc1fc94bca0f31cfc83c554b8dc6117c2d494b104ca528aa6cc73f29b154f639f953ca2231b8c888554987e24cea84cc4010921223e84c83e9111d551e37184b0911f1cfc30983450c72045444750798eae41e2aa2c087010a19da447c88f0a35550e324877911ee22f4465933b0de20fa425e8486a67f4cfc37455418d0a2392a9fc76111c920e615288390c4148e641d88cb054a1bac1039238a72f02ec7f19396aa7b17a43aa94bea94b0c54a52553b8db21db431855398206047a456c7a5115222b447288690d0e0e1a197c73f065d54de22183fcaa6b1afc0f8828e9fc7071c08e95049bfb3f8c6fe53978d821a74976939727da07d427355339ea235e40d78e50a94b097ca5242958d261a9c14a5531a5122ba2a97c2650436077aa96c49108721222a60d4c102ed54ae01f803b051954a60bb81030315549e05c80b50195549636c8630aa47081c318551ba132546c3095521833a3632a8fc3df2a3549363ab924ca9cb40c4a72551da40e4924a8dc44507f9546635786ad1605545e0168176aa2b0fc4a7650818d724202940c7592501544e3b88664aa2303b405e550f867e0d0c122874d03fd54362ab8b30aa173c5c75a81a51c7d54260f782949c8f05f419b828c9ae335c40d78e46aa0f39340d78d74a0ef14547a64d6d9ada390c0d78f2c9fc7145428c8fe29b4741dc0cc81951b453806a3e95069bfb37f42888e00aa0f3c8c72081af1ad551f6a3e8e87033a350aa82c0bb03153ade75b8f23034a3902a81cdbb1bba06bc696550199c232b40d78cc2a9ff06746a054fd841a531aa7dcfaf033239aaa7cc267072503ae0758fbca0971d3482554f796da53d65af863d16c953ce3248b66a9e3146470a447d88fa1214354533d8d5a4cf2a77c355109223baa76c6ad0c924cec99f86eaa9d74714096811d068553a6346869b090d539e36586eaa9cb07cc1a054e38cba53863b48630a9bf062c0769196a0971af4829904b0c2553760f9803087bb0f741fe546da8da01b2a6dc7490cba47947e0c6130c2e10e41ed86bd07f937de6fb85151f8153663ab85570ef9535e0ab811ea9ab014c20e8030a9a718ec5b5489391262352a68c6e30599474e34e86a10d4e474aa51d4a30b05533e36e821b03be4d54318488f911e1de2a66d0ab22961542a65c6750c254e6e9cd867520a55326a5e8089088a07f430954c78eaa1b1c320862123a21deaa62c491091a010486c54c3a97e23c2a60c0290a0952fe3d184f711c5412e0f9904aa97b18649cd81fca977096c18894b9841a213e1a982a51076213a9a1c71d268552de45e88cb0bfa09cc37554b58c721baaa59d3750262052c1a150db8e6e0c5c86d858aa96352bc9dc85850b0e140c2328030a95f14042318582a95b116405d94ab8d82123aa54c03100a651faa53c02f07c651faa52c1ef03bd528e39986a8a9430c4c8e044e789da139aa4fc11b03095276a4e87370b054b3619f92cd051a05f42c4549d8b0e160c3918501068207bc9dc549b90c20e1aa4cc261051d525e95a93b6a6671b2435693b70c924cca88dc20d2236525631e9172a927097435d86a8a6bf135c95c52c38d824e5c9618292a6734d7c37552858d6a1d14324948b26724a12a48c649291f0ebca4592a1276d523631d9172a6970c3c1cc934aa9170d7c3ac877aa5df03bc977480f8486203a930c7ab24c146763d5919ca0b317a482c504d8be24132467c7a1119d029635180a4803310e400c541d845e5072199c155066549e62f89278a61305049845137828e44da927c765249d494e3d09252a33f014c8cf50338ebe40ca9d8c14927614bf621b92fc8e2719fc38946b38eca1aca41bc6cb106d23ee11e88faa9070c44a41547f8db251fa9c2c6c927093ede0278fb694e3092c53854238282508aa1bc431286d02be06a80aea7eb08a49fa5307845e4c1a98dc23326354b3e22292cea41f175490751c38eaa470aa44c4430ae54c061249300a33311248cc507f889241fa95dc0e3257550f6123943ca90f052ca25543b8ba250ea264c249099151ce1219472a85f1dbca17529f84524a7a47ec68f11f94cee356933aa7ff1a3c9ff52f782aa4bda965c0cf25954a76122929ca55b035495652ab81c24aaa475c75b11d522e63d288b8a7df038c9f75347847a4d1a9d6c4392759521622193d2925b1db449652078e9a481a84fc03f213d40ce1d290332179520e12b83a5070151fe3b691d4919f17a446790e2814b04440528176a8fb06540cc8d9ca0630c5c818547ba1b2448c0b58394a24b02ec2f784591202123c354816d02e20fe489254798e9a07ec460939904c6097c018831702360d1aa3ac7d90f6d51c62258576a263092c898546b8dba18caa34c3ff005202f2a31c24503f95186224870b28b3093433b545791c6212c1a9545587fa18942005447888e15caa1fc6e323914ec63bb836aa7531dc431a53a5808e04f43f2525b83fa496c0ff5393845e17e499ac1d103cd)) (q (ReplayFast.packedGroup 6 0x15043ac873f0eea568c87e87250e560c6c0b795cd16a2285c5a58a7b06be078c99e5543ac4e15040b983910e5657a29c1d6272b8648f49c195432c4e0c4caf58541135653243b7926aaa87589c9288a46aa1f092c85254c9875a56da9d4c7c70a814e0eb1390ad24a215043ac874d0f8e291c8a68b5126461b2c35882d90d4e1a5439f8b4b29da1444aa1535780fe0c22641d51b2a9a320a8c9d4672c3e4d5a8a8c3cd2a1d446e18090f68af329ec186835f0da20ebc3d187590bce446cadf8b4f120a4e0c3db454196b259042bc914d0eea15043e84c83a32653222a0d64122a2590c3ac873f2b9e4544b21964109ee1e8c3ac873f14f6291c1af830d075e58fcae88905169e213446488e50da6196c9c1835329b2320c1038b190c6215049d455cf94f6291c5a5830d2c7e179cae755cda4661af4aa694c92a361b748c9d56d00614546b20877522a21f44b1391ef0e6a4e7413382f70dae464c13387ab0d72571ca3d95ccac875904b138313072242b413686a70d3a4e7492885790eb205ac1d889ab134e4634adb80310f6616448cd89071602231cb218b4b07f2591620c83e6ac87291ca4a8419169e1dc48ea54c98d7a546ca64954d00e600c2adbc7750ada43c4adb8b18ab232d3c1a986390ee25642b20cb352c4e05ccb17c3910e6e58bab1fc3af2bad58be0b995ef0725579e175962ea3b7414ca3391da8e27579c45c450b8ea61cfcb0e432f86be0e9418887530f4a142c389832e98ff31fc4315623874a0c442c185890b2a0584b1187b28a1314249db563d84ae40cab1dc257073240ca294c4f52c2e241444b88c90a5158e62d286b2ac4f2ac4b1383a315c114a63ac855729b20d34294559f8bd2567ab1bc3b11535567e320959ea8974a6c878944b0309589eb138ae0ac672ac4b199635ac622d3ab19c6cd2c65589eb13962d0f4a1dd4558875922522d648248b190ada31fc48285a5224158ce12b95e711d931fe39f8c7eac6313ec2d79621208958be12e9340ac5b0c4455856279562589cb14cb3515c21d6439f961d16b14e0e5ac85950b3e4e0c58c562795624644b138b3515c21f1cb1487590e7e2d4453d962d28af0d7c27b87590e7e52fca2b88f1040e522cab086392a762d3ab14c7590e7e45345a896292c5b17a45a7892d2c5716544565629934e26ac27b873f297e1fa447888b72c52285ca3c95d5169558a6472886326c3095c479450d8a1a4cee32493612675589e1888ae0ac4b0c6c1c84c7f89ea155c63f88e4a36f1cfc8db5623a0860e1ab10c771083e4dbcb0fd4150aa158762d188acac37090c1115619841a1882456c3a306221e9427b8169115a15ec344868520c223ca442c3110aae13d43ac873f0746493c63f8884915b0e8c18881691159585e3a988d08fb31f648b6559f8e7e13d4acf561587664322b09c3ab26954b161d486d104b64b12b08c2d90dd5281635886af1409142632485e70ea61e8439f8907120a22f4464850911c9550642f88b6a6ef05a43d29277115a218caa0857a8f0f4ddc34d8786ac1f1b5c3d486b92b7542868508904ac1b1a74149560b8d6e414ab04c3f907cd581e39f856106ca1df22c5c17108ca162ab02c6bb0525580e34e90f48c471b3431151e785d60f4a592c54b164a1542293c7570aae13d444b88c90a4e479c83c54cb830a062c04b8176a99307f4a6494caac0308fc18455ff8e4217bc84f8340abfb05cc8e055fb90c62324a6c8b18abf30d2416755f7920a22caafac0e9239157ce020803d1bf95376a8d94dcabe313ec2d8858aabdf1a9c2c455ed82e64112af5c03f007a0d1aaf4c5b3242d4dde3b79376abcf058482255e5883e1dc436d91d4abc7107c8ea48cf8d9a233aaf0cf0d1cde06546c655df8e561f0a930c77124c12c362d28b0cabbb083431155db8daa576626c870e8e371e8438d55d78da24322aabd1132aae1622aeac649267614443bc55d389b23efcadc848701724eb48e9450b90c6142a38dc7130e362394434850b920a142aae8d0e32a7a240a389c6870e25573ea5f8902ab9b1b5c87d54938dae524aae5c4430aed572605d8186ab8f1ae4020803b2b6157163d386e121f5570e0b9923cab8311643c355bf94f64a0455855bd919241e2addc45920a2444caabc5010a06555c35455b98d72136421755b78aae48d2adad3ad2b6702e405a80cb096956c626c95af88aa122a95cc4d9257156b618982611f0e23040f7947aab57110420255a98b963f2aad3d4d523a9569614a848eab470eec8d953518eb24d42ad0c6d90c5d567e3ab92af20f1546e020803f0c315376a6e951aab3b04740c0559b81ca0282567c63925112b36567858d159956662819050a49b13d4926559788b21232acac17304ce492aac9c7790a2217eaac8c2070cc9563e39787331f7d563686d869f0e71562e2f790c6ab131ce486dc31521b5561e3b090d6ab0b40c439c544b823a512aa9fc4f52a7d560e22f8586ab0312f42f1557f8dce4052abec76b256d55ee2fc83f2830700ec01e8182aaf3006425853318e464cc2abbc6e3096d4a2e3b2928a990310d42654bc197823202abac41b2ae71da431742a98092011415455718e4a1cac3cf556f8d7a4c72284c7790a124ceaab6c05100a618da197c759061a0cbaab5c173294155a610688d2aacf074c10f46218d8e19043aa8620aacb) (q (ReplayFast.packedGroup 6 0x62a2a7d0a5031514a608194d6865f1eb44d78529065e153c88dd3011621153e3e7854f167e0e949db890511921cfc53b835f29165584343c6392235153e1d283110e7e153c2848b3b0e9a0e949db890511921d64993835b266e497c3bc8553240e16ac3435207880e107c4708b3c8d0f152485594ea8a9f1f3c59f432f8f5a14a44d79049240e1f3c9ad81cd074a4edc48288c9120e232c18885090d921d6439f930114ea264c4ca8b2106be0cbc1cc877d141e154c35f85a90d0e52c42f18af704be07c425e86af0a9e0a3a9adc3a506221e843ac873f15222cac1af84f529b223c447788e311fe19fc8645207935e1eb490385288d0f0c443d08686a6670f0c8815207a0920e943e7930116564edc48388cb0622142459086c9132a264c3ac873f2666283c92481fb240e51e431c844515ee525c8f886af06b61bac16b92cca6674c043e78b2b0d92095caad88ec8d0f47d49c484f302c2239434388ec8a6f1b4429b53278eb20ec4a4b925f8c72190488dd28916792f9e2d5925e8a532f9c4d787cf22362bcc575932715b2167c2949192a64f2b4c980c3b12325446e88d8be7135e2bcc3e781cd15d62b7c980859115a14c063ac93b7120e232c48288c926022b9439f932714ca0d7ca4595610c7254c2980c6c90e7e192435685ab26014c9e4b98975276e2414464890711961b243ac873f28f227fc35885ab26024c2e31c86412a614c063bc86e90aa65602946c0b508b61232502c6bd21b228140184be7935e453c5f35261906a09f242fc75906be0c3442f523f84c24db28a7c1732ab12f9e5f3911b87622bca881c74d266e1af42468487016a0fe4a72803097cf26bc5f38af2a05f0fbc8a94be78f9e2bac9db8905112e58e48248ad8940b0fe424349af80362ac24d6c35f251925ee320820d106d22b612a82d904f919be36e935a8987130c8de44a58ee2548a0bac311070d006e00d84a5076e05d45ac45798eb2155c2d0910282eb05d427b87a3003612941da8759073e1cfc8a785791356269c3378a4716a258fc4838905118e58645a7877112f626b45a588ad14f62b3ca4749ad8bce4cccadf82d92942285a4bdca470eb258fc48388c72c322d3c48288c9117a1eac252838b03062d2c498c6bd211915e60ba84f70f46006c25283b5076e1d641cf873f2236571c498930b0cde291c50b963f120e241441d88c7109a23242bc8b4b12f629ecadf835f061a522c2f4959092f7095436889ab0d720c4c925874d0d3a49845a7820d22e60a9431c82d72bb115e64638a470af252549258b4f0d3a1dc4af149318f560e2c0b7816b1356434c7df48ad862655720c1c73f2ba905d625283c9003622b459a8175063e05cc0c18185205e24be00f897a82eb05d41898a7a82eb57f40ba81730306061c817806f017922b600d84a5076e22b44d789ad23ba2cda456c01b094a0ed43ac88ad2c7e241444b963916324c9c59a48ad926224bc8ee8a428047042c099401b95c21d6439f801b140a006c27b8ae106221e94252802307721d6439f89ab148e22b493b85910b2a218c5808455247e2d3c826841f004e51fa00dc01b1669281658c85a11159150608f80850401008eb14801b8eb212941cf873f0eea150450283b90f8e2b845a88a470f4a0c4400d856d163213d42ab812917ce0f24ae48b010e262d2c0118a7b06be217ea7794d88e271cfc1f8933a803728143e3854116a213ec2d891f50b1616c43b784a507721cfc5708b01148e1c4c5a5801b14f60d7ca7e96348e27552445b885f0e2528164278b59140a19be58c84a5073e19bca2b4a058a820c0435d87a9094a0e7c39f83bd04ba48cc1478b0103c2281448388bd0c022d2c2f79110940b2d648719634909f1dd43e84541a7521f1c570854116a21dd42b687a5094a0ee43ac873f1356269c50b8a4716320b6436584f50aae04a49808be7160254545a58a0514f61d3486d884f0e6e52ca86dc3c71ced2816252839f06be57ec9a5484f8bde1d343d487c10f7656222a0c4a5077213ec2d891f50b162d44502876f06221d64252839f0e7e285c5238b0104ae0b6436595151696150453d835f29fa4ce44278b4f0c72081ca9245418bde269c4d585b10ede13ec3d4874d0e720c5418b90db02c222e4432883b118e234cb0c8207169e1b7c2a05457ac722c629d4c4a5073e2b8450b8b592c662c648c9d6390cdf169444b95f6804749240fd951d240e1114017850107b651fc8df90bb2599006e27d92492a3a481c222801b004600bc23191930cdd4e0eb01912497cf0c440b090f111722f9c830533d826643c4acc5301878e1f0473b90f1271149b632494b69907097c9804997ab8e0ef435c86d70f5256ec0b8816d0d72116436b87a921a6420416182652772136424383db26051506a6a8636894b2ac4b138c8323ee150453d835f23f21cac3e38b510e7e1294496926d169e53f452344a5ac4e320c81c816f23ee150453d835f23f21f1c5a8954306361cd49ce873f267a291c25294fd169d25ee038811e894b1b64a3f84a508364334a54897b0b22265a99ecc832466550c8a64c83aa8645349d493832c4e1dd499e945729921af49ce839307221a7413687250e560c6c64154c98a82291ca2f94c8a8af4cf4aa193a9270615045238b3516962d4453d83ad0f46179c1869456a67b4ea49c19627273a) (ReplayFast.packedGroup 6 0x3144ef87750ada006c3d2837d132e166c44246098f9e40dc0628b6f0c1216a406287a506221d6432f8b310aae14345b1874d2b3e2dac4ef89db296252bc013802b062a07cca8e94dd0682288c34a835b03be5364103821b11ee297441d83a311a5182606287a506221d6432f8b310aae1f3c5b7850d16c6277c4ed903708b251e451183a304ae18242ca85d30baa4ccc44246098d7a1d342ab84f50f4a47d49c494b10e6e140c0b0817103e6223c82583870786182463f5037818a40dc00d858d168940de062873f0eb22d14b1580c50f9e2dbc18887590cbe2cc42ab8b45206e276c4ef859116161e94acf8b6b039a1dd487c85db0db61154258910306e24eba9c1c5b323514d760ec8224a3ab106c8ea53278b2a1f044424a7f8c8218f453f524f8b36493a990c7cf135d4abe1d18386a4ff0c441d1818d070d197e824865ea4db192458151e9aa561ea49c1511b8cb61852826c593161528ae3638641223523ce36386e891730e84515465f91e61f1c32f450d8e7e143445c465fa3d2006c4799165167e267c9368b3b24fe29148e88b3d28be1b642f7876f0f4e16d4944841f2bca4de432f8637005e009c0e981d90e46422c82686930c3147463ac86412c3247448c2527fa44e23ca936c55d11e6459439f87590c921ab4389936b15fe23dc47888bd119621842fe81e1244e291436591210dd649b416b8a15248302ec14652278772517a8f4c7c911e545962c687c9135d446e9ae918491e7031488d8b450f9e23ca88dc0c5168a446c47951218622459288dc0c50b222dbc585911b018a07342c88b0b0aa640d288dd121018a1cfc3ac8311297e23c43bc8641223544862f4911b97ce2daa81bc73f16de2d8ca61936aa06b16ac87c48f38b1a006a45cc5e7255e4daa284c77129910ffe1ed83fe865f2184453955a818b0cbc2dc85092b9a03141d283111172095c93f40c5818a0c441d2890310c222e412b83870eb2241442688c9120e20ec284832f148a1b4488d91850c724a2459e820d2481086636a84b4818b0c441d2890310c222e412b934b120a23242849035065e1d643d280c50bce1cf4aae88e5224240dc27a88f30e7a17dc4cd899f167e1b5c17b86b9162215748c2877d0c7218f41ad870f167a13a4277936d213e08649135121920621844798a76818b0c441d2890310c222e412b838702c2142481a832f0eb240dc479890310c22414464899b133e550c59d874d0d7a1cfc2ae91850efa18e41ad91cf0c264cdc0fc81f32096436405a8269014e031404581c52b3940de28495909173142481a9321065d142619787590a1244841d290350a12240c43088b90f4a0c4448290370e7a1d642f388e509e605841979051208a13d42c98af6a06f0e9481a85091206218445c8161120a232444b87a9065e16e43d687590eea40dc828938909e6140c27d8595264e4d2c3e886b92b8e1364adc958f251a02e49a091d30ab647a29a0cb21132a29d48258639230940de1d290350a12240c43088b902c2411481b930115ed213e26086af0dd9142619794ef0f4a0c44482884f0bce1d6439e88e509e6240c43087a90a121b5c17b934108b24144b1195c702e205b412993c121014d0681a832f2682095caea53419206218442787a5062224142f387590e7a23941d2838702c24d0481bc593065d142681a83a50622142450f8257070e058481b484f920a23241978759109e4612829c6c90dd1213e31c9053109e1ae436b82f72bb1414e31c890310c21ea481a832f074a0c4442786d705ee575412b934b070e05842c98b031312262c53786b70e9a1c3caab905308c611041fe55d58b262822adbc6af1411523e2c98b06a68313d48bfd04515ed40de27a9045165514261d283110a1140d639f95b70f520cbc3ac9341224240d481b86c108b252b4900844127a610041ef94af2c46094c8b1c49f0d5140de3ac832f2b6e4d048908907120a232418883a5206a40dca4788c70f4a458c29b816122fe179ca4a88e509e6157428484f50ef21df431c835b0b262c145838af70602544c9a392cca2ff4c048228b20a2c7164c51f50378eb20cbc8908905119240da890c3a521924484b1f917f0b3258c45205035865e1d6448288c9206a458ca47d3412b6e28a429b8161208a523a9a0c32f29de4d0481ac35f065e1d6448288c920694d06197934129de179c91995b7065e1d6418887a5120a232447285930aba13d43bc8af70c7a5746b188b04a6830cbc2c9825d24660bac581934114dd573e9448b10ab6f56dcac8d591065d57368c69120ab7f115424755b7a572213e19785b90f5a213aaccc70f26d3121c31c9368a2c7492431c9162ab2316e48a652678daa499a888c7a92221142e3d4845f222216240b690d2865f142c1be832eaabb1cf41d293b71206218448386c90d625572ac4c69b091d522e3a0948aab031e9412b86b10d1555769369482a6d71cf49b5555b8af61a244795543942a4d2c53b48b986220e1c45c952584ae2782a91c129141d545695e951108c212daa77c59d2241219e2d28b108d0321a44858867115613e42cf87b70d0215eaa72c1d1258e07a2a64c41f0aa14ea612b93a8a96701e408e94dea9530974167548fa60229d2a2bc4a90d514ea63649032a6db1dc436e8630a6b7020403f837aa64f4c04507525f84fe0a1c3545207866e))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc3a987b307562a72332c59d24f50e0e1d5838285df1d2c177964716e10bbe3a582ef14b20ecc8ec874b0cf62d042d185911612199457782ef14b21c8436a90df144245ec26c84550daa1ae4ace874d0e761c8438f83e9275a12d460d870f0c7249ec8ba9552a2f7136422a8c4d8d72121a485c4d908aa1b548bd84b12a4e4eb488148e98ebe1eda33dc74b0cca2bbc4e889d523b919963a582ef0cca19ec5a091d90e9a136436a84590d7256d4adc467b8e960bbc52c867b165a16943ae927d1206229c27a91d90cca1ae43a687210e3e05a42bd844f2ba519ee332874b05de29648248b410b4605a433d88e916ce16345f38b548cf71d2c27b91d90d72567439d87210e3e241c48188bd114e15ec2c6867b089e1b5426c8b552b3216ac62646658e962c243a587230b222d04823964085df47643a582ef16821f3cb2142ef8e9651d48ec91e315de0bbc4e889d507561994b078161070e0c4456346658e964764a3a84d92b3a1c7c390931514421ad422a86b923c62bbc39d871d10ca22f49b488691216218c42683ab0cca438c5b354758e9651d42d185a51682412459654758e960bbc584947523c62bbc39d8591168256545b38ac70d9a1d6c3db890310c20c44929838709ea05848228b2cab2b1d2cace8b0928ea478c57787a123b2179c39d871d2b2a22f487c8639251219945638b2d2b62212aacac74b2b3a478c57785e70e761e8456396310ebe0c4459684f50fd519969448665158e2cb4103922ca8eb1d2c8f183ab15dd478e3a591e3246e56545a052378b222c228f1c26723b21a26390871f1f7d0bbe3a582530d061a248f18b4109ee0bbc510825704aa2bbc52c923724960e7c0b08ac70b4615ec3af947485df47643a595f714b20bbc8f18b4104a6164487a8b08abef1d2c8f18b4113a2275412d8aef0b1a16445aa93971611478e3a595f715de1c9412991e2abef1d2c8ec825304b6296412b8a210e421aec88855cd903e216285ec7a10622418485e51d98e9627444ea91d92b9a477457755cd8e9657dc5aa95cd2c73164c584561d8aaa2cb2ae6d1d92c7258743a586c90e4641440b095cca3b347643a58b40abef47643a595f7168158763a58b6ca3b358e43a591d90f5a1f428ecc73b0e965674b1c961d0e421c745b68ac715de13dc364875f24a229641d785911612168c8328907120a20ec4638897291a2d9c36d8be721be2cb4510812911a64764295561d958e1d7cb0e56498d921ed2153c25505b20a9a914c4f50aaa48a2b1cd6472c7148a63d2831102521d9491456478e961c8cb2393831681591e3a587c92c8716345aa56418b262d52b1fc723270558e63a58b70ac6b18ec47956158b6a482a840c6d7210156b63689614a72f1b049cb4677887e092433b53798db64de29cbd3972b5958ce02580490c4558ae0bc83d2ac5310642a85627876e570ab11c3b7215a1a743e156038e1e1a4c25855ff85ee1c3aacec74d0e962d84ace89af1572006c57289bb137216348ee8b3aabf70394065559d8e9a56743a6874b16c21c94aff91ef2bf557fe3a695ff1676168c3a58b610ea6292c2c8927d1606241c48288c7112e2ae42bc8b2117ce2d743e7961916bd57fe3a6874b16c226e44dd91dd2bf72b9400d8ab8abef1c8c82355e380362b2a0c1c907120a22f44648182ab9b5734aecc8ed158d573612d825714b248cc51055b5ab6a121aae3d3ad096956c627a875d0622238aad0c7230b5247d295ac753256a585a864d0cf2191567e1ad873b0e4a47bc3e48a5d16e253f4565559d8f922d8aac8c6410c762d820c1c7530305563e21e8420aaf71dac3cf555d86025812aa6d1b9046e08e43bd55438212547604e8176a9df0384a36545b8892516aa72c5990eba2342a6ec1dd063953261329110a9870c343a388e2a97f16dc258543d8ece1f0a9f4c131025a1dac98b53c186360e5a9d8c4d9090d4d0620d8772a21b099c8865155a2aa4fa2999c4510d154c9e11494e4a61f1cd4aff51fb886255ea8e5c6bd2a9942063d49080a24f08ec9d846018e861802311c75b0c45440e35c95b0a1f31d0c893488f83ae50f2442c049261d217e39e91ca8a1b0dbc28648498c7218f43178b6a8cbf020433b46098eda5682286c249067d006e304865f0a1a223c3e4801b0b2629bc42f8af68a1b197c3ba888f0f921f1c00d856d21f24cf4442801b0aba1e9c304865f0e7e1d6418887a5132a264c53a8b2b07460d7c286877d164223c447786bd10c221249a583552a461b7c89250f9911e1f2400d858d0cbe182453b885f162122162ae87a50b3604a444290378f823ab24cbc3991445223e062865f1662182454a885f874604a442f4609932e223c00d85930aba1dd432f856d0c121d6418887a50f8e2c1c8a68af713162624acf850d160a2c0c993874d296224b418a81f318ff0f0c1a049978c12265c2d98c7f132e197c99e888f003615743ba856d0b3604a47564c7f8c12265c3e3888f0036157418f865f0eb20c443d2899513262cac1d1850d164251e450782570b66264c8fa93890a0605840b8934123f60e1a4cbc6090f8e223c00d858d0aba1dd432f856d0eb20c443d28b11133e266c59f959f0a1a2cf459d947926464c9c3b6920b125a29141e382d90b363f3a447c7c90c130314304801b0b262c2c062865f0c122cc481b87750fa2) (ReplayFast.packedGroup 6 0x20433854cda772444aa4ac24503fd4ff661493fd182151d634f85ef0d1e17cc2209453891a100a8aacc1d17122ffc06b813f22a9512699b80b321a550160849404a7630c341a9526b88923832899c1832bd649aa86ac4472265188e88a90d50c4526be4d78b54a72f1afc32e931c80cf111403353818a4e1df29b5c68d28a5498e3b784fb24c5447622f911ca6d31b7c22a84baa2171b54029804d08aa442a99dc63b15d14c8636c876d2ad94b5e21e844709614ac67a8861d1e8949ee01f9448a4c7013c0298550a49f1caca66523b8b823cd291ad427014111de1d5927d20864302236c47708da1a2a896c49b22591fb602987eca45b115424083db096947fe07680f325f54766072935b07a528c61d883b31461470e1d19234a36f053c94745c583de1712515c6cf145546be26e85e2a327092c1845165874648b28aec0cb239248ea890c18f1b59447636f84ba8d07091418446818b3e13e4340832f070e240c34187b6a20b1154abb50f9a1c6435447550e588761082232c1830f521a7c2329584a05b060c3d484fb0b621dbcac695f08e3713d43ae871a9fe702d42474e0d8be217bc3394c7f816e0a32626d10503852d5e1d29384959f1d742d287b694570e84890820d22ba0a92448c25d112123ee0c19347043a09041a048f7849207fa46cc31904d60e5a462c2751cad230e6cf8f27032a3a2a45fc3f9091d22d60c18c7e91231b8488e4849812e00c2423c7a92a9d20de1038acf106d1d362938b570aaa2cba33bc183007e00f41a2463183060c4caf593808a5f14bc2b645c583e6427c2a3c6370cee18c2177c5c52019060e2a382ef22ca060a2a3c5472c7e060a2a3c2ef0a8e155c3ab81832b3a1d3444588ef26d61f1c59f474d8a8e0bbc0c187c9135e13d49278aae8e97383428c8ff28af335d40d68e4c8a8f151c0c185b50dbe0bbc3a5801b06fa15e429389af0e9a0a64ace873b0f8e1dfc87c86ad0d96224455f8a2b0b26211c25e8aa3080e46ba3a5c54703061c74424874b153921261778183116a21242a38183076e517a45ac2ef0af226bc2a3874d03061c748e8874b0a8e1d3414c818321f22ba2448c7550eb22afa2a3c74d03060bbcace92b10e2a151c59587c90d5a192436583b7135e46148fb88f7141e232cb0847158e2a2aa2424c7c70eff2b0c00d8aea8e9b060c177871d0e9a49443bf961515511dfe00d961515b11d365198a41003628ec3a5c5b52c451c5600d8ad88e2708c416f8841103a1f9400281e48c9f074496b929e87df0fbc32785fa8c3f1b04ad245798f92060a2b0c49907cd151e3e381828a371d5c872418383060bbc2bc8557166215842af85530e9a16e4ace851b16de1ab44ec89dd10921cec391871d0b564dbc2a38b6b080e1d54363861f1186231446388b511b223dcaa485fd0dd61ba48e1823329dd15e63a681830e2a2d14ace851b16de1ab442482ef0e961cec391877f0eb2006c389933b0ef22bcc58583e911ee23bc26b9345117a222c24886950bfa15e492581e1166205f42d59621067e567c5b5477f83062b2a3a6c1830e2a40b45a247158a361d2c3e895a103060bbc3918b0b0b26464a28dc51b03060bbc58585932641146e26c851a8d130754137451b8a360fa434486a71899146e26c82ef0f9e149c4d791b70d121a9c34e86b91092060cace874d0e761c9438e92011446554c45f88bd112223dc8c2877f0e2a1d541ad851b16d6045424393ad11f618da8dbc183168a1f3c816c2ef0b1a26ba424d59d05de19240c1874d0e3a2dbc42493ad236e26bc2c9858d205a47645a251e3abc62bca8ecc45f0d724ec28dbc2ef2b3a19240c187cf16dd212631e864916de2dac3698848a05b0bbc8168ad100362a8a816c723205a060c58587c9229943e6391871d0b6a4de20c1c2ef030643e4391859d2327411c4d74a5194a22ba287cc1830b4643e40c1859505de5674391871d155e29142d287b11622241c9bc88c7292a2cf287cc2ef24a22b7c0628aae908f18f44234a51818a2afa33dcac3018a2baa293c55d135d060e1778a510a4e26bc39181830b2219ec8238ade8cf7060c2c882ef2b3a1c8c8168aaf25064c044838b11117a46dc34390f883075674177818314a2149c4d787530e9a1cec33d8aeb158627244e58b0725064c04483890516564e5c45e88c9143e1ad4ac98be729e9060e0c19616a2eb1064258502d82e657bc9254a5185de031429389af2b3a40b40c18a50a05b0bbc29389af2c2e29463e78ac28e3f05140e1910506cd19ee17793210a4f19ec293858d0b262abc392872323fe05cc4c58989205a0e5233dc2ef0aba149c3a9959d0e764a0c1d89193120a23248c2877d0c7218f41ad858d0b2619ec93187232b9e47fc4c591dc8cf7270c4e091dd1679149e17787532b3a149c94183b1018a24144649193230a2b6431c863d2a61149e33d890511920bbc3a9959d0e3a15748c2936b0c7218f438f8a510a4e0bbc3a988c92b3a461431e8abe94a3242c52886d716c9242e36986dd14a91c7eace82ef0cf624144648753230a18f42ae936b0e3e1b6c36a8b648e3f0a64177959d0cf624144648753230a18f42ae936b0e9a1c7c5b2858d0b2645d459e8b0508b21ae448584d92b7223d4ad951758b1a412459e471f8e3a0bbc33d89050ea623248c286390a4f149c9448aa88cf7)) (q (ReplayFast.packedGroup 6 0x2d0e09f8b29879e3072578c29d079a313a562c22b045e313c5628c9295cf14742f885f30a421494647958f19152b162f785f10f324fca1b4c3692b9a0792546c4232b6a10ac52bd5991915294e39a872106862ca2526c0f9234128d62ef8c8e94371a7c3478487257928068cf8c8a938f08b41a7820e938b034406e8b9e92db1b243668a1a927317c42f7866d16da2d9c510959129e919de31e863b16d919ce49c818d031e2e521aec35d159628d433b839f0d421a3c1d183ad147a25b433982eb051d19ce1ae839f0cee28d456583ad074628f44b685f115d2299c2f78a4d0ce628044e281e306be2da44e34a4d87462b9a51ac35d073e1a8439a903c93e7013402882d492db1a5c35085f120da2ca41664677951a17c42fa822506ba2b2c4b6834b069a2f5c027867715960eb41ae496d95e21a841ae839f215a17c42fa8a8d044a19cc5658c3b146a25b456295b292db2a342f785f10d420d741cf90ad159617d41128673187628d45268a5312da27cc6448a5692db17c454685f5044a19cc61d896d2aed2bc633987350e420d02546c35d073e19cc34b86a10e6a17c43908a8d059a41b41a04a8d86ba0e7c33982eb15192aee1a88bda938b28042f78ae70ce617d410189c514cd2a3634b86a10e6a1c8498783412b660b324f9cc6d069631224e3cc2d186e0d2c3fd8c2a92b317bc2f887cd0f9e19b21aec35d1595254e2f885f5047e088249ec9f3182524e65e981a11731249601e85f50be6027408180308ff717c42fa863f848608821aec925157624e4637867318b624f41ae863f22de44ea31fc6730c7e316c49e8955227518fe39a8c5b0be21c841a0834320da271a1aec6730e6a1c8431f8bdd06ba23e41a1435d86ba2a5231fc35d0ce6316c39a85ef0be217d43908047069e04ec61e8221044a0b14835906d044e090c5d18c4b068231e40698953150a2a3431f91b886bb19cc62d893d0be217d41ae8959187a088411282c520d641b40428ba3189630bca0187fb17ba06845fd93bd170a09d4047936492b319cc62d835f063e17bc2fa834f17ba25640968085029608049f34959863e19cc62d87270bde17c42fa85f30e42040408493e717f64f541008c790112187463984212b3241143cf8b4302d22bc249ec04f00a2316249cc6730bde24f449c801f00e200844ac811f280524e649e89250d2e1a8439a85ef0d1e17c42fa85f312724fb49ff8a5d23de0bac147906d04020b3c042809500622a5434786a127da02ec61c8af3176623e461f4bb38ce61ccc39a8113026241145a2816917660c9c5fc4c398bea17cc9dc942a92731a8439a899723de24e41ca499795e6265c54a493d924a19cc39a8721068224f433bc7210ce61cd41a08c392b663e1c2f887210ce61cd41a0906d0cee1a5c350913b266e28f486980c9059d4f365eb8bef0c3a2f8a7c3c7210ce61cd41a08c392b6617c483683430cee1a5c350837d1f0e040c869809d059e0ef4b154f878ce61cd4390834311f219cc2f887210e6a0d048368677187f19cc5e88169299a2d1261cc6730d421a3c5628c3905252f465fa8bd1069e2fe261cc7350cee1c84a244ac585d6297249ec5f120da1a5c35085ef0bea01cc026893d03fe0bac16749f3a79a30324e3c8f918b127160f18c2c924b2b142f885f5053208944e2820d187e0f1c5798c3d18721a8439a83951f0e271c5c082771249271e61e867318761cd42f785f50e42271c0be8343040627cc1398c2a9f0f1cd435083950ce630ec347827127da0a4c4e387350d420e5433987211f0e05f490949c782fa4f924e2cac50be2271c4e2913b15d131665ee834f18792b1655d837d0be217d414c8225041a0ef461f4abb8be22daa339d59307862aec62c867307422b1461f46738ce61a5c1e686a12b260f0c16685ef0be2295c5298a4d19131f2c31e8a5a98b319cc39a86a1078640f42f785f115ce2ba431e8b698c762bc43e58aec958b17c45b48abb041a2daa55dc6730bde17c455d8ac10c7a18ec56487cb158928d61d08a3496d319cc34b83cd0d42564c1e182cd0bde17c452b8a53149a1f2c31e8b68946b2ba41068a3c8ce71cd435083c3207a1a5c1e69593059a19cc6248c7918b2322414e8a3d146a0dfc1a88c09238e2fba52bc5ef0be2294c52b863b14992da65b48ac9041a296aaf1c0d722a55026a048bceaba7307cae7cc0d0c3a30a2adac431086e323aac9c5f10bea4e8a4b6c96d138e083449e558da7b630a289dc6a10e6a563245cc8b914cd19ce3cc86729d9b1a5c34f913a8ce717c412785ef0cda19cc9358ecd00ea01f43e79592ab6717bc2fa9494ab632e242398c8cab4b30441398c169d9b17bc2f8824f1d993e1e34b869f0e6a1a3c53389591f0e27ca766c4450ce524e649c893d1d9924a65be8c1104ea302a492c929124a3b325cbcbd1172e06545f855a188963832acfc7270e421c1c3cf559d9876187463051358bde17d401f8245226a07faaccc5f10be614ec2105595985617e462055938d3e1a3c24394cd229956367668394a7b74f6c60555858b1e2d12a69d4d316c555de39a86770d4217bc34785f50e420d0499b88f721a602cc1495553820202548694a8d8bde17c4546554f8e6a1c841a15549806e54c611991529fe71a7c3478ff2a99b17d42f994cc951b2a1431d8a8ca9eb078c61b54ef8106) (q (ReplayFast.packedGroup 6 0x2e946208331847e0ad446641e981fa323407f800718be050401a87270d2e1a3c39087e7009601240228c8b18822e940f48089087a10fc4668c8f19261e7c15a8777189e1c3c3738b6c83d300d407e8c8d01fe001c62f81410fce01145d2804b191656642558c8f192217040248c41000e317c0a08b730bca17bc198834918620cac0f489450386073460e4331822a1cd42f8872120da0d1207fc4230866109c52b8c8e81fb001c1f680fd17fe03fc60e81598326063c0ac40ff87a2313c2af8c3101fa2ffc07d800718be05041f78117100a216c401881f01fe1cb4198827318e10cc62f785f113da27bc94f833118821fec649472d8abe1cb2198c00718be0504198455f81fa2ffc07d800718be05041f78117100a216c08a85ef14a60d246278c41210a0d2c1e48c7a87df001c1728c5e81fb001c62f82e5000e045434f87350d1e17d42f9872101fa2e241f78c31068a31c49ff8279121e24349dc848f13d616444f343ef81fa001c08a86a10bde1a3c2fa8a5307de0a4c10140fd81fa05ec60e40fd81fa035c0688b89174a00ec02684a1280a32440cc8be081fb001c62f80ff01fa0b961938c7081ff17bc2f88227047608dc6498c4f0e16112433840fd800e317c0a080fd05ca31ec0e180ff10d621042af83c71862313c638827307391cb6350868f051d157e00381150bde17d45298c4f07de080c1a4827111fa310416f8299053e47245d243ef800e0fb608a954e81ff001c62f814110ae20041b681170aba03e4647941517c103f60038c5f16e6179440a8817108607a461880ff063e03f207fc00718be04545298c4f046e050401a85ef0bea4f541018349192609c462092d905be322c14f849d174903f60038c5f022a17945b981e91862294c6278237102a215c40987ff028200d408b836d06ce000c07c80ff01fa1d6439f87e517c2238c2af8a8d11e21de20f4c81510ae204c40d87ff028200d4119832b022e0db41b38003001a03fc07e87590e7e1f940f281e90fd21ad445b83ee800f0fb40038c1d078631ec172c19f0336056664884a11749001e0038c4f02b20fb4172913f0d3e1ccc347817b18e22e24247827701b202ac0478ba50942160c2f0914c800f056417287ff0bde17d40038b890076025c94e8c3118e20cb40bd8c1d027e045c07b80f921a6013c5f0400785ca44fc3968007174a023c05582712b6628d461840078e5a28041728a1b18620f2c60e813f000e28d613c8c708e5b035c3964a01863e2d2451a479d857247220acc79d183a0b9489f8bff02b22e2450083cb189d280606c8a0125bd1e765ff813f15e105665ff879d15ce313c0ac8af198e203ec17287ff022e0c7c1968b49186105660ac83ed01de00ec172881b028604dc6478be1088e421c7db8c41048e30c4638827327e92b9e1f6803b01f60b943ff824b15ce045c0a18137191e2f842238fb695cf17d42f7929d146b30c41968c708f3b30745ff879d031e2e923cecc1d17fe0fb4250819319210fb6172881b006a564c620804910121e74627822b146a307409f8ae705320a7c5d293f115e228d4ac98c410f3a313c115804907da00d45c48a0122a92bc63ce8c4f2b26310401a804905ca206c404822b146a307409f8c8d07da2b9c14f8ba505322d0c3f288892392020c03f913709a2323c2dc879b0aed2b9e6468b4307da46e251ac79d189e0b9440d95931882202489f869f0d1e2b9c5c4817b090e444c28a8a3522992b9e0548a012b6202c2500c5ef0bea09c413a92c118611e76172881b2b263104404913f0f3a2e945738b89011e02ac13895b3140230c2573c5f50bde4a74618959318820b9440d87ff18e20cb49fa827115ce025c5ff80fb022e04fc3964ae78d3e1a3c24395108f3b0b9440d95931882202450d879c958b0cb408b4a1b809a092c172913f0bde17d401f8b4903fe4a7418f82711712001c96f813717fe50145f0479d85ca206cac98c4118621e745c48a0198e209e49fa479d94361e746384809991a17bc2fa80e101aa036c6278ba517124a7450d8c7118621e7613893f487db108c57842e5ab2600d4620804905ca2f8409b8ac50f3a1f841f68a0119190fb662082e517c204dc562803500921e743f08ae707da2e2406c80d710112b9e43d8447087611246478c8b1926148c30e840e9403038406f8809989e1cb61e58c1c87db00ec62082e517c204dc5628035009220243ce87e1022a1c9c39987350e5a17c43908a01191e4f648cf8c8b07da0d4463d83bf189e03740698c1d174a013404a817b27c1280662082e517c204dc5628035009220243ce87e102ba280428e8ae7192217442b74a0181f204dc095835118f60efc5948c4e8f3b2f842118af114021e74649842b1916126424e8c91035e2e923cec24f0f3a49aa500c4230e4e1cd439685f10e42323c21493d914012bc62f785f115e2323219dc02502590b961728c7b06760efc627433b85ca31ec19d8b2981ba2ca219dcc4104560b9463d8049006a0cec5c28b690fc12e16546879919250cee1728c7b1882012401a85ef0be22da43f08423151a0cec6494b69827e2ca61e08c1c95e310cc6508c8f0f3a0cea172cc4115e2310441f83cd189e08ac5948c8d01c20b945a1c5ef0be21b943738c930f3219b2594cc41079a313c1158049006a17c48388c93151a2d0c3f080dd1651) (ReplayFast.packedGroup 6 0x6642508c54919b2f640ac84a117ee064c62a488d975e1284654412b8bde17c4095471f81ba070a048c34f0e3d001e003948501211e76073879c910b17bc2f88e0d2b3e19c2422c5ef0be2192432089b287db013c1f64091800e17bc2f9944f012117960e192db05bd0246003888d0121040606e80d71705024634b800711e2001c04881bd0082013408090d3012a02740c341018202001c9e980830d2e1a840129593079a0f0c16680ca820304042f2480b844e23348ad47fd81be50022f2c5ef0d3e001c34b95c68203040400388450e6a1c842fa85ef27a6022434f91ed03fe0d14a3a87270f3e549ca0185e509a6329c28a8bce8bcb1a5c34795fe8203001c02693d30112020c3fe8041299a1c9c390879f01224f5c0de86970d3e17bc34785f50be6045420191ed251a23f40ff913b216a271c442880b01960ae438781010bc60fba080c115216a221439387210f3e1a5c34782b90e1e134c34f839f232247b42ca87c106ba243c85a88850e4e1c843cf84d30e6615343a987b3120a240c4308101124a27e49a58a988203134c3a385e5020213d4940480b8d1e4a34065880b110b30240c68bee90171a5c35082cd0e4e1c843cf85f1101622145e88b67031a4f32442c5ef0be22af455b82f70ced202e39387330a9a17c44058929124a221455387772b3924a62f8801b12522ba43bb8c44938f17c42fa82209273329ca038c9a925330ec55d8c5c924b202c442877718c2148c5ed4885831a2fa2080c4d3151e2c8c1af959c8123001c04888850201243e2f7893916c123f639a85ef0bea1c841a081ff01124f4a442c6970d4217c42fa884527a60224a3a952707a20f2411082cc90173014604877717f1134e2f893e3124a19dc3248a868203024447e8007020221145c986a10bde17d41e883cf2a9e2e8c5cf90f51742080c1938b9b04e627c2080c88d1015024647e80070bde17cc5cc944f111a30a44e38c0b046a00dc02680410be217d4610843513da5214611809118224ff44f580e109a620749d28bd30202434c04a89292746303494f831f2169134e0708889290a308c2f785f30b8e243c269409193da52146118c211852013402087270be217d42f987210662303404880db16fa025401885c702022f4c1e68c130f3e1ddc1a78b55157a178c25595d28123271c6058331181a074407389ed290a308c08a8c29184210d411a8037009a01042fa85f301222df404a803102022f4c09e888506a20d3c60c83c318250246606804917e230a46108435181608d401b85ef0be602444f787e1227e4c7c20149efa90a308c0a483cd182527b6a428bb50a2a308a4f5cc1318521c9c39085530eee1e7c4f549c79852271c609823b111a308421a87270bde17d42f98721290a308c3cf81490eee27ac94e95b316fa09c420193ad01b6119c60f804b208127ae34b868f27fa1c3c5b649c7911a17bc2fa824703fe1a7c8f68844928b093c85249258be22a249f1490f88ce100a486c0f9069e4c2247ec007111a001c05f869711e31a7c3fe84b4901705fc40543c5834e0f145c348b78d2e1a7c25a48498bde17c4424488d88824f4a424c70b234521162f785f30805202e34f85ef0d1e17cca2947fd8bde4eb23bccc970ef2147c2908be28ef332542928be88abf05349474159809e04243bc400782b21ff42e981590ffa176c003808d8d3e1a5c25b4007811a2f840268007178624942af408d901632340268007178605643fe85b9007a0404869808d012a2e24ad880db015a1fdc4469443191620ae21e9598901705642ed87fc8abf2ffc415818d183905664158c1d10162ffc0ac855e9017157c4158c1d0ffa001c5e18115174a06742ea8c908abf323c4158c1d0ffa16e40038bc3191a10cc06f855f17fe04540be8ba5171256c4a37880a8abf20ac60e8845000e2f0c01e855e908b05840c3882b839a1ff2404caff02d22b422afc55f031e2f845d2804f2aa51ff60038bc311f21ff2403c7270e66013c029854c8ffb2f843fe800717861a7c39981790b12200634f868f100120165a7858d16790fbe1f78b54900305fc3fd47fd8abe30723fdc48f22991fa602692588e5b1c34979455f800e2f0c0c6819517fe04545d243ef8bde17c45a343ed8202434a172c13b069e271c1b581e990562162095c7070cd90456026892481ff17c42f990e481fb149c2b1400781fa001c62f8115046e08cc6278a53186103f607e8c8d000e317c0a080ff17c203e41f78117100604ac40f83ec825703e40238c8d000e317c0a080350be217cc3fe8803100e1f9c2118ca1084e322c210851d02560d3c3fd8c4081ff03f4646800718be050401a804f01fe07a4401855f05ca2e9402287e110361cb4618832b2846045c5ff80f7001a07943bc8a3517111de62fa85f300762122396c0fd191a157c07f800705ca2e9408a87350e420d0c003811514a6313c0228c5f028200d42f785f506924f541018c41192609c442242e583d2200c027800718be05043968c31007e50145ff80fb05ca045a396c1e910061cb462780fd191a157c07f804f000e317c0a080350656508c08b8bff00060034a0287e10076206c5c4827503c91cb6027800718be050408a8a5318620caca11811717fe03dca0280790259157e07080df189e0f4460e41e981fa323440f81e907db038406a8809189e)))) (q (q (ReplayFast.packedGroup 6 0x3aa225cc95d07622732206c0451aa2103406380451aa210340748ea901c6334c0738e7901020124734893b043a088c9a381d90c5618a472e82911d621c3c13a83ef123110360228d5112762fb45f5840d095a02821f7c3ef0dce39e2206c0451aa20124734893b17da2fac160942887df1b940228d51009239a449d8bed17d6039c11f82b506120fbca14909d009239a40228d5101ce0ad45f58bed12760fbc31580a087df1b940248e69008a354415a823f01ce0c241f783cd1d0d0fbe1448cd3008a3544138800100ae016c972893b000a2fb45f58271081a50a413f83ee881b09c414383ef9d26397419281e487974c6c9689422822b035495f410186563842006c0f7000e00340808bd302fe14645d84101801a03dc066800707d21a7c35087350d1e04040bf817d17e2305c1ca81150796308424380d508de2e64568837f07de30621e5c0f7001a04040bf811502fa2fc433985f50bde4a7400383e902fe2124ac685f106621274ae98b5c822b0034080817d01ee05fc399869f0b12001c2f785f11822034c0708b99184203fc24e811b183e1444611811527a20d249ea893d2b9e2afa08ac68f0d420a3c60595a50bb64c8a080c00d01ee001c080817b022714645da4101801a03dc3998735022603fc08087330e6a044c1e2800d00761a7c2c483cb01aa034c08a85dd081a21244a9800707d217c4402914d1fe6434c02988cd281110360d08bf68797001c07f851917250f1600383c50a322f2208ac1a1180504063398bf081ff00ec2fa85f30fd1003608080d9022a00341e28c52801b154408a93d901fe040406780f7019a001c1f485ef0be221242eb800d12a60f2c5e98b99184630a460695d3183e0d442918c19163a0ae49ed91c927a20602006c5d70202033c07b800d06620f2c5cc400d8bae1544424811527b203fc07b806100ca018c003888d0796308c60695d3183e0f5c291840d09722204006941a911b175c07b83cb17a5175e2a88849022a4f6407f80f712a6175c1e887270e421e7c60985f1184630a4ae987771579175e4a983d1127915462a88100822b040408a855181b603dc61080d907a2314208ac88d020203640678b9f093a175c0ad8447022a1542446c3d10bad1ff600383e90bf256549e2834f17a915463938733094215442b745d78202036406780f717323044250849d01ee212419895d31852307c0268bd3088e033400383e90e4e1ccc2f785f1184a15442928b1d131e4f6c898824514a6055c86a41158202036406780db01ee001c1f4869f0d1e17c408a87fd0bae177407f85d117a62e646088c1f184a2124198852508ea574c2478af48baf036c07b85d68ffb175c39387330bba17445cc849d0aa1175e2ef8c20822b1c9c39981150b56152a08ac10101b2033c07b8007022a1ff44468511000e17c46118bab18a6175c42483310ef2311423a8af4911b001c1f488198d3e1a3c24747fd8202036c64e83c58a22001a08ac101019e036c00380ff17ca2ea464e84ab193e069460181150a2e2f1a1cbd0492299040608088cd16ed04060808b8d01c22e0c07b83d116f9040607b8b7d02022dd40698b8302f20f145bd410196f204545bd81a50ff903de06b80d101ee4f7c5ba8101072e2de23fec4a1171d0e5e2508199171d040606b80f702024f7c4248b9101a22dd41988b81093a2e2c30e8397009a50143fe4397800e17bc2f8803f072e26c23fec0f701ae03445ba93df16f612840c98b8e872f17e45bf40f78202037c06683970ffa013404a833118ea310c07b8819180623c40c88c7c903317d42f7929d1866001c1f4869f0d1e4ef45e393f504e2121c05e43ef812a23c207bc0df072e17d408085ef253a30cc3fe833118860744026803b012a434c07b806100c6033440c881f100622345f292ff07de0d3c63e83bf18c5223663a803b07da2b145e343ef80c603341a892fe872f03441cb888d020217d42f7929d173600ec34b869f097623f4a1d803b072e17d408085ef253a03445cd888d11fa013c5d3800710922ebc0668bab07de243c5ce823f0116052c28b8b92921f001c2fc943710f6206ca05831f0a2e42d45c943ef80760e5c2fa81010bde4a740688b9b111a23f40ac8ba7000e21245d785f90d421cd42f884dd09be0fbcac98b9d17460e54a1b861d10f62ba440d940b07324e4a1f7c0d1072e2eac0808849175e1c9c390879f0b920fba47ec0d1174e001c0808849175e17e439387330bde2e5447e844709ba2eac2a6852303822c5247ec0d1172a001c0808849175e17e42f785f111fa2eac9ec8523163a18744a98b9c91fb03445ca80070bf2040403180cd0bde17c44a98b9d286e187444089b3105a44c49698ba0911b03441cb843b0932001c44695990a222eaa446cbad03322e521cbc49d02020e5c003804d277a1ccc2508159066221242fa85ef253a034439385f10aa222344668bb117962edc5dc8bc50bf218742928b1c919b1464003488d97de066444646818ebe0c443404397812a040442484a1119a0e5c0c98c08872f17d408085ef253a0254250849d119a03340c98331000e1c9c34b86a10e6a17c45fa8bf3180250dc0e888f10c3a22043e1839717fa2ba4416835d07524c1a478c2b90195233608080cd119a301a424c449109123360c880cb05723212080c0dd0202271406f8c51119a) (q (ReplayFast.packedGroup 6 0x47444d341018f8e00ec4ed407b84b628aa020c1011fb20cb4702403b807a00fc204894d05221eb401d83ff0fa100ee03b829100ba01ec020830907de00ec01f8295089d01061f78041122200f401f8de11eae0c9c7aa83c312c60ebc7ac43ef8522272403ec91105ae0fba020c2911392244402e8077007a00ec01f804100f601f416b8309079a0a5419f894d089e27443a987410b1e26e435f861527da18e41308973075211ac19294968b1f1d04a488962889f0a444e489110da200ec02087cd0c22269c4dc844f0d5a235437684bd09822624360848a80fb0a444e4891100fa0fbe16c85a680fb0fbc488807d13a21d4c2c786b511a9163e33282911392244436886eb0b1e1f7a332c29113921ac42d3d52b123d163e37586ed0c72243c239898880fb0a444e489110da21f344d3844f11aa01f44dc8749007e0104a8d86170d5652d2227c91111fe199203ec6ad134e01e4020807d0dd618e431d85f913824a244c9856f0aaa3f121f7c291139224441f7803d007600fc146891f05b232ec67d832d089d0fbe01e803b007e0f3419f894d07de32fc1928cbc87df0cb41958d0685231f2c2c783ef11ba01e401d807d13a20a4413a87cf0aee149c68842918b1e0a4403c803f00f60dec2068f608b1f0fbc46e803d007e09cc13b87cb13a2163c4a6818320ae1fa22c7c31f11990fbe01e803f07de113e4a6840983060cfc82b896306e625cc06289d087df0fbc46e803d007601041cc897322d607344d391031312163c4cd817303110fbe48888dd04aa1b9414883ef0b4e26e4204844f13811ad647f95ac88d70c3c962444f93a21d4c4a686d112c610341d7830d29710fbe148894d1222237412a86d10f421ad40f1918f07de20cc45d903f089e00ec01f80411eae339c386870308d6122c4c442919222237412a86d10522258c819897291bb00ec01f88dd123d244602e893482030c94080490f807e0104aaf44098d6e102247ec18320ad102601f804122350a460c1916080db0c34399405d8522017448f9251129a01b44dc81e3076a102401e803f0082258c1d88de70a323dd2036c29124a225343a3806d081200fc02087490c2e19744e088fd133613dc8f789630616168c92948fda2320a464b9829112c5143e48388cb20a50a4602e890f123e24443a185e7052210243af803d007e095c4a6839903c642f447e850f1bc924462d3806c921f017448f829108121b24b1d894c91fb247c4a694832a8240fa418c6c90dd5184601f80410971169e02089b90c222722148d15f00db01b42d3803b007e262448f825d0d820bac148406d93a220c44a685a7131200ec02088fd12e61eac133910300f601f44b189c9250a26e4498806c91fb0df423843ff807a00ec1ff45a793a201e403d847124a20dec20685a700f201f42bb95f28b4f27442389251081a01ec03c837b007a010403e8dfd0ae616442d3899a919b01e401d803f00f60dec2068ce4911b0b4485b82ca9063102492887e992e603144b147df937219244e447338bce451a37fc2771eb91bf60d481a11c9d1a6e6bb81a51a7518ae779832d1e35154675d92991c89102620487c513b512e63a4920488132744204847192c6006c4b94409881201e403e87c90aee494403d807906f600f40208dfd081b258c4a6835f13a110264b489d724a225541af807b00f20dec01e803b008201f46fe906f03150ffe0e6818a87df179c3ef8831231d01b601f80410d7a546c30a87490ce90176175952a80af014402686a70d360b5202ac3d700da220c970840880030124022893b1cd23544206800100ae334c02e80550d721af484f80591cba3ac41718e7904ea246448a83ef0bf23aa423f8ea285c7039cb004055881a24ec02a86b70c560b8c75480491cd2017420680550d6e427c72e805719a611c4488897f04ea17e473c86ff1d610b8e0248e6900ba103402a86b7213e397402b8cd3127610ec38286fd07fe39e47588ea304ea17e448a4055808a354449d855100ae334c49d82e31d620fbc4c2805509710b8e171805d00ae334c000840d008a35440248e690486180c3028ea31cba11c448882751cf2039c18444b980ae334c49d898508e24b7475142e380ba015c66980491cd224ec84f80591cba3ac41f789b5130a17e402a83ff1d45017602b8cd3081a0124734893b0d821aec35f80591d62017421d80551d520fbc4c2405d881a1afc36080451aa224ec1ff8ea30aa224ec0248e69081a1aec35f80591d621b0402b8cd307de11c44c24059848610fc314867080af01146a8800127e1015621d84391d5211c47514001808a35440248e69058a3a6c15a8e790532015402b805900ba12e48368e5d000209c4749828d0e260cb46e4817d02fe0b8a000c0491cd212e48368e5d008a354415a8e79000209cc74942e39c6e06447274001800212e40228d51009239a4162840d0d1a24ec48b891905c6249c3e1943d0ede246c85186411d610b8e024804b0c4500060248e69097241b472e80451aa20ad473c8299081a1a4c000805700b62fb45f586e529261ae495e8cd304ea0b8a25cc0491cd201146a882b51cf21034349893b17da2fac3148eb10972524c35c86b7213e4af472e8cd304ea24542fc862b9d46175e21c83fe897324ec0248e690c523ac40228d51058a24b474d82b51cf212e43738551893a) (ReplayFast.packedGroup 6 0x2c6c2d08b36987b182c9aa4c3988aa1b6c25a4c37880e4792619c0510486022a618c24d061130be37690cf2195075e0eb820282eb095c0ba44e384ae0e1a26ec4e309ba022a616c7430e8e2a12586c5a3161930ae9ca86ff8dfe09cc13c8d048dff1bfc67943bf8d2a1a3416783bf05a9309611d8145189a0db2611c31126c130763a185fc947b0eac51e4c1984f217e450c4b13810602241844ab384ea344254dc9db1afa09d46594a3d947a2aca524c59d0b36165c5894a3d87462b8a4f9c6950d1a27ca512c3b10766289251bc039006e00cc6754a2f945e2b8c55983a1149128be5178a37075e2a6a517c3a9074a28ba516ca3d076228b260bd3a1040a0bc41664c118ebe0d4a4a4c9492c66255a606c02d005e0c72604ce37032a358a602c089010a15ba601c2c3092e1aa2600c59d2c912ffe7b58fd10656381a232c31503fd118e231846497fb331c0ca8cb097f7106c1f34bf9883612d25fbc6cf2bb92fd639f938097e7383c1958f7097e30d7c3ac877c97d314cc2b6471b8e8e0c3c38d4be38b522ca25f0c08724292f765b588f38d5e13044794bd9818e0bb4a5449bfaada26fa540c7430e8e2a02527c6cd0d92293a3cac25f0f292f562228bd187be1002513c589020e047a45cc8b9074a0ebc5134bcb853a035c115936505be00244208829041d2f261a0831504392f1e07c93fa81fb04f4214852301f92f1602881d316512f0e35f931c9773055ca324bb7825243ba5dac24506812ece13383b505a12ec6a618902975b071c0af4bab847a559a5d4c09901792e9e22484f0973b425425a496f85b2539a4a1c7a326650a5605d829523d9244e01b8033173a339c489896f0732250a5d2c481016a28125d1c45707cd2e8601980391a46342c3bb8d1e973f1af43d586a9219a09b48e58030903f1ac440f4b9d806600dc6768cf10a4633125cdc31b14351e4e3a18792972b169409490e912352e4e0768308820b0414a6b4b91861a490a5c7c7cd139d246e2d29064915b0c4c03e91b4903f00cc01b88ac90074fd4196881f1006246a5c4c22b069e0fb61939308802b00541f64b87802a43525c2c01522752e0e00a94cc970300548164465802a11923f6c0150fd9142e00a850a96ff00549334b7b802a569a502c01514092de600a955696ef0054b074b75802a56ea5b9c0152aa92da600a94d4969300548254b47802a537a273c01509cd2d0e00a954a96530054a584b23802a527258ec01528f52c5600a947895eb00548184af1802a44c2573c01522492b1600a91dc957700549dc4aa7802a418a54cc015254d2a3e00a919c951b00548cd4a89802a46b2543c015232d295e00a919487cb00541f24a35802a448a480c015120128ae00a912e943700548734a01802a43624f7c01521a527b600a908693d7005483a4031802a00c2045c0150115276e13b8273195d275e13b827319dd249ea45892711dd27462f38745061a238a4e6c015088e447a4e4c0e723b1271e2cd9228938b0eb493442e5845a0b924e0c313226526e639b924e92771a9449d49b58f56443208ac0450229221622488848c9f08a432749b18b42487a4d3c18320e5246e09b891a81f703ec9fd499b884a51424c9c3130681029e23080a6807f10f401f48f181ce23c2171c2b505c5263e1149412931313f4b2249858b664472448c3b9112125fe0c1921292e7060c7da496983064cda1a3c183068d0d0e0c183428e9f060c3a74001808e00022d8c5b124c5217e0c1885e92c70e9c9bb495d830653aa4aac6ad296d253635e91e8927b0994a67493b8d2a474a49ad3d3211524a63b89378924f1d049a849258f52528a48fc753292d029634f80a4923703e408b4917802a0a1494e8097140a544248ac04d00a612cc48a85b708be12d436a89cb1356014c02684b3122a16dc48c920100a6013425989150b6e117c4ef9303096a1b1448d8595222a241c4828897119620ec3ad8995126e248c1d9905d0d620b6448b88d292372454029804d096616dc22f84b50db6270a48cc5931315245e30e86ea922b26ac82489118b1a267a487c68d0d2612d247fc19b035a392a46ec71d0e46153246ac147028a1df2466cccd08e63a7a45dc053009e13ec89c48338336065c6a847e98b8e3d223efc4d7236212cc9f792ec8e5b04249b991c88d6b12bca2b434583060d122a2c14f025a04c42a293168ccb00548334611802a516a2d3c0e723921154a1340138092004c108458f8e0a1b0a238c6ad157111ae0e8940b0c7a084a19bc247066e4dfc97b445b8066033c3eb444f87aa0ff2206c083010219d2204c7850f1e04421ffc4470e5909ee358825505b209ea1f7c0150e62448c87d434183060d020a6c14d230d029e13480c9014d0a4613382cc82030a3414981d5040101f61e191f880f31b74a7193a129b500fe29d92e3005a108201ec02908b64a349e4848e807735a41518efc802b00540c1803d007e415c01e8015007e0cfc1b9847113a1005601d89db00f201f400a40798202272202ec7c516d9005e0cd81ad1c7d005600a87c50819005608089c900ba24d403c8017002a16d44c9812f0f82258c03bc3ad025239bc1e68e7e802b005402e8077019624d43658079002e0a441cf83b712c604b44b983ef13821db43f983c31c010fbe3b194ba8523017449a87c5125a27443e489c112c6))) (q (ReplayFast.packedGroup 6 0x38e245bd3bf116d3e4622a94aa9ee70a741508d669edb05148584f57847e282a73ec28105121aa2702c68f0d420a4a60fcf0b0dce3ca25fec69324412e66346960c96fb38145fe40af800e574c5cc8c21183e02bc5be4e0b83aa080a6faca1b096937ae7ab8fad065637d26e9ca6f098229ea6e8d44d1cd929fe73e8fd106a23e4243ec28b10f929f63728a7f0c9229f2020c6e700810b4616886a709693736218842b202d18ae3158dcd1ba20c946e94d899bd63624705832b1ed937ae6c48327064a37aa020c0411ee5447e35895b69fa75644a798b5c9bff2ba456c958715c936267b28dff065a3f4a022c04b009201146c4503f804e40fa873c24114153406680911e9d13065c0ca8da89a97012c6a54de3846e08c46f14bfd97fa36ec09d8dd09c5338a40c8818d1cdd38a676781971c513a060cf81991d39394e11382231989332609c81451992394c7408e89183239f268ecd1d21cd421e69190869a3b04e40a28e6b0dce3a2267fcd1d19fd340606e8d00a23f340407080d919b944760cb8eb0a237065c70b510d9e1a3c5c0d88e3ea20700a4a8b4abd8c76192455e50fba39212ea874c1db06393bbe777818d03263ac2777ce3903323bba7cdc1a51c9537663738dd89dff3f340cc8e749af335e477f8e509f27115425a4eff835a3cea5adc64b0ca2190c5ad4d2d9b7637540d68d2c9ccf399c7ed8e97069e3e6a733ceff1d060d2c7334eff869a0d447c94c8f869a0d4477f4551991e154281fc02b02ed3aa60ce8ea89ed340fc6b94ef99ed23c4c77c82731e51439e09c81451d05439611b822b1dfd43662f99166a1ab068c75c4dd99bb206340c98ea8a0df0d3ca0e4e31808e41ba6aecd5d032a38c2869c19d1a713bae0ed803091ff353447f8e969ccb037c21a91529bb33bac0cc8e329a17011c7324c8d81ba342a2a8c551191a35540d68e249b9f373c6ec50cd869638f27cacf951a15432671481931cf142f60c6819703323b92715ce87032638aa2f2c0dd0bc9381609f8e04a14735343738d529f2b03847ca508b849a3e3a7b4ce4b1bb23ca477c88031e05348e11c8231046e3d7c7b44d1d9a461b9c68e445b811e00cc3f2845b0fe20b6405550879ebe377a831c1d7040617d439c4f5f844e4ecc6624ddf846608ec7af4dcf9b9e1b9c6ef4f259e121b9c792445ba0c6116a732c04b00923992837c049008a34fa77ac04720dd395672a8e53065a39f2315c62b064e0cac77a4e55864e0cac72a4d439b2e065c6a15075a0ea3b3c0d68e28a0eb069c0d08e6ea0e71a54132825d24b541be0228d3a9a6308ec698506b9c6a065c7714bfd828204fc09b8e408ca72ff466b464d8ca619343228b5aa0cf08b477e50638ff24b2a647cc8d191e066c0cb8d38a0af07d41b7833ea0970914125833e86eb060c1ba879e9a03412c06b80df1a01412e66b80db1e25072e0e58d69019e335a819d0331ae540fe72581af1e9140ce47f8f34a06306540cc8d929c0b051409c8dbe81c70134071808a9a174ab49558d8e99631724ad446f19c0a342c695433988820ce2377cd691c7e06bc78b41cb81ae034465841c7838e072c04546798de219e4377502d8d92414c8c090c8867303bc19c49238d62248a812d5bf09e1371602684a90956322269acdd91b8a065469a4fd9869e507a7e2c0c701e9310611b8fb5027631027dbc6030d85050e09f81429f6b499416f4f9581a635ca7c7c6752642022a7c3c1cf041d3dd63618ba89ee3109c812443980a610e40454f63832a38ca7b0c27701613d762e585c920513b1e0288ec69a9701146a54cad81a603646564f1b9c221e6c2ba83c328bd2f2e13b8bca9de706740ca8eb09d8f2bd401881d3068d3a7e0ce81951b9139760ca8cd29c230dcc3e84143828604dc7264dc78272051c6e34e05832a066c6e04de5832e354a6e5c19503363a7219cc33900d135f62fa868f0e6a496c1a24d7b904a133a698c43727d5347e912812e9a17065c6984d0781de13c267dc543026533ce4b4812c99df1e5ca384ced8f4e1ea42db448b8d1e1a7c2454ceb8d321a8c2584ce7866a1ce2672c6e3077933361429510998b3314666823904563e52666ccc51f0a08bc7d84cc5845a08ec11b8f8e997f0c9c1968f62997b3ccc05e4cbb828a5522659c2b5195f08fc10e4c9d89ea2e563ae8b94992f156c4d849b9863626e264acf37192736ac0ca8e9899231dc42a64b9b86be083460849b5876a47bc4da939d1735323e7178ebb032a356a646cc8d034e06440d18d3a991b15440c7818d1a8d1bf634d86fd031a064c6a8469b991a1bf434d4c8d9aaa38940d78ec299172a6c6c58cb104f235ea644c3e715e9321636f85b522e931f622084f098f719a4335808a98eb03b48c94a038aaa280a340c1690d0131ce12e8c718bde1afc35443ef8e6a0fba637d2450f612e1e0268b8698c711049794283850631860ea81fc98bf08ec01a814125b1317634c86a30969316e01280ca90eb10b443a84ca8fef03a4026815d0c2102be21283d7015e102c44187f698b3056c2b74c558dba538a37ec18f0df9314e042935698a3356475a81951c51313e015802504dd313637194be9417076c11049f593ea04a45054c4b9e7a11d466e4c43a33e30342104c41828205146dd4c3f9daa372c1958ec680f70b6403d4b1b8f8a16da586ca49161a) (q (ReplayFast.packedGroup 6 0x45323ecc6c90fb215ea972c5bb25c714447a052e19e72172480952df8106021c08f8a86a5bb3cdc2e38f34a5b7172c2e49013201a1bd4250818b290e324a840c26521014afe36a845f0f52136435c84872b2e477491652ab9fda1454703529f96322b845ac8a470eba58b423b4f47aae20d023f4cf470fd113be955929e89d313bc274808a8deb1bd495f52d383aa4b46122925aa54f4a9c2e485cb1ff54b2e2e492c59d2206546d0502784be00c2649c5c919251fa681387e91e9943ae3d490ea9e8f16ec2df85bd1e8d409e2e485cb204d4b063818ba8a57f1c04956c0ef17514aae2dd85bf1e554a9e79585c71e514a7e79685c91ffd497692e8ae09b53172c6d481951d2d4a666bb9285835a393a931c6f524c54a06537904315a1450e52e914315e5497692e8b58a4730eac91c526b847208c41158f529d973b2c14e82a11aad3b2e6ad829f1d9549a6003847508de2e32933c58d0b262bf2932c00707d202ec40c50438b3a0eac9a590432521498e38086a8a32b03bc65e511ba2363722682c0dd01ae341210bc217059d326e2219194884b001c2188425193549760628ab0a4b326841f8897ca49f07d4045489f859e0ef2434c40711c10c5e434889e85f3013402984b285e70bcc17c808a86070c5418b826f16fd0bf617e83030115491636a960296732b84523853715612bee57d83f11671490e35c95daa4730ecc51c51d187562baa882c5f9264d434e22a94272209123679885191ba9115e22b848ca133106401850758dc2099c7ab82d488af115c84c42bb855e0aec3544f9b89421542781c1a91add28b61d183af1459350683a8d409d7f107c61c4c099436551a34dc6fd0d3630240cc90d29c971af42174dd99e060d3c7254cad9bb2348c6568ebf19b61b9c7cd50979706453201ec0b5007935b66d18d6c984748648e846fd82c21bf2340c3a50d0125be1d18c22916f1ac44b7409f813e425a046c8b70119373621a8dcc9bbf08dc6ef4c8588ba32126e3c13f1b8d08a611493349703115cb0443ff8bb60ffa2d8c5b11701468633591a0931311744c44e838d9648e2389c0370e252b9e35f8ae688d708bc235436984660da25bdc77116f52de63d48b7896eb1ea45ba4b7383062dca5a1c7a916852c763538b1c9a8336346a081a31ab12ad6574863b15c9192e859864b0c862ad200bd5e1002e35040cb8d68918b23146654de5a6460b6490f4d999b3206547414d799af2372c6f252359f8654847865229842e0b3234cc6990d4612ea912c4db01153d7e12481de8bff1ab42ff48b18b9e22c4b244911922226aa11acf5f0469488698c81d90679487e523858d1489109e21390b2a42b1154a7484b085a31b8c16845fda67e17f2909c797250d425e1609096a40b51042eb905aa3d34784a35909f268547761f4800705920b0c23e51d9a196433c4185019828a04e47434fcda01e55fc7e14d279f9a34842378d269f9b11cc23a90189d8b1a3434a82cc99b73d4478b86e71e91312e66d8c4a9d7f3ad476286e71d7d3c7e78f80df01ba3f3278fcf1701c23d22176cf251e3d0ba617682e9011536d606f80d11b69474e0b985b699ab09cc13b8cd4a3a34d1c1128315068146d61cc8ad0973b30e45ce51ad848a3c62536c78d0fa129ae535863b14d9116e215845aa34307dc5e15171806a45c2775c0530136106c775519f81e215c28cec6c92302466e99686eca32f1ab43588a189e8746043c44f199e5e08125cec45525da2e74248427b83c209ea671cf4308ea338a016c02d08013c3e66b8ef11e1e3c2c60c8f18a063112c85d4eef83e21862728c1cd0ad9354e6a995329807300c0504cad9dde3942377d0310ddd072e65681caa06340c4a7f8e789a47348ca855195888e12426cacf191cf606546ca4deb943218ec50e4cdb88e611bc66d4b97972e37aa8c9caf5068d46460ae856ea31f15fca604505a94e14128b7c6bd0c2a49740fe802b29ad3d561ef85049be7076410e4de188aa4c0a5cbcf551be60c946f046738ce62e5a656c0dd195945ae36082929f2b1a34ac44c8d991a3e527b1c2852ac535ce1b983409abf35cc6af818f1ec5357e6af818d1a9945868b08e331abe06b47705161a2d645846a6516b834e068474b508b81da422a874d0e9063a0774167496389f2258a75ec4a92469357675e8d5d031e06346a45167888e13c2628cc5122ce063c0c68d40a2cf35a40d08e3e9ae7392c6b981a11d7d45860d18da8a2bf198c0454d45832e066c6a2515589560ad431b4b8981f22e2280bd0171dce063474e4ef39e6a392c0d18ebe9b733c340d18eb49aa73bcc6dc8d52a28f025c05e513b82fa1242644cb830b0232227d0ce9d1f420d3c7f051399f7a3c2c0cc8e6ca26f1a3c34f84869e5f11941a14c1f983e3cba232c465067d44ce57a8342a2631f143e4856c9ca339447a881a51d893d566f5832d064e3d5288ec343067e1cd443e4c8982e215fc64487389e7b447480a4d4b808e352a6e7cdcf0a323d0c78786e71e7936e60cc8db89f6302247d8512f862a0d12892c04b008e3922864c08300fe15ca843ccc51a161f9267fc039006633fa7d8c0850ae537667778dd91a453b46a5791029a4743240cc818d1da108d68438d231eaa08d47d8512382ba0dea858c08925e92ade55e8ab50c822ada2ffc63b267e17fa80bc191032e) (ReplayFast.packedGroup 6 0x4064682803320dd14de56283bd0dc6117c31f94af165212ec1e38265087614dc210463f878e0f0c04f84990afe16544f28ac5077a1b8c0b68c2d073e2f84097845f0fa241343d982bf22221b0c8f2906d1e8e0d0418a863e8f67310c14c8161097a0b3c1328abb06060f9c20291e50f6533d62aa8aaa996f155459847b3839646043d989071212232c3ed8cb723021ecc4818861036b172466495d502ea06d456c4cb78b9e523c364911f20a61bb4aea92cb08b709dc22d8cb699cf05246984cc98aaa2aa2621c0ef228d30f609d8e4c985b2f8496f811f1a0e062a4f2c09f08be279425080e90b062e9c1e18c03a6621f424f2c09f08be1ea45ae82eb0dc6097435482cf13ca300c2bf849918331ea41e187d1259a0a2c836818b066a49e2601c3c31645279637182eb04ba0b3c103845f0f5231c45628627278e341c21d905b0b2a15fc1f38abb043627925bbd1810f6527968c18b61073e27925b0cb3115e62b2c61689c693cb46043d98907120a231c426948f13ca37fc55c916516412d7656283bc93d3293c3da49e5a91e435c2c98b0493b72c4c97948f59662265c56581292596390a39dd149070d116e0df819508b51c5e96285ce8cb706fc38b845b025206546c8865b13b627a222dce7719a2353c22d8277011e4d8a38bcac30d921bb422d81950cb6276c4f2445b8472352c6688ea508b6353a32dcd81064a366a313c2eb04ba0a3463895f8813f2b1404f451b84ce0ed431344778d1209bc0ee834087070c3c23b4303888210ec1f3409f86061ae41c19597251a48043f480b9013e196c35c9597017248049468459090e1ea40b6817d0daa146c17b908124862aec50284450a1a48b4797837101c5027e1c187e906061ae4acb80b924024a3404f865b96ee1ae4acb84590f52146a04fc3030706480495389970d72565c05c87e9251a116424387a902fa1b547df851b05ee42049218abb187a4afc91683d3013e46dc2a786bb0b8e172477c451b9f7e1b5435c848727e218b4137893b245a23d484993ad0cb6488438e945487071364181c7cb0606061c0c2851b07051c061a093430e6e118c2c4462d8d52026434443838706521c95e862d0deb0f0c2a846bba01a172c79b462d8f521b541c186f508be4af425a94670b121cdc35d83410c591bd618392c08d77162439183d30d761bec5bc83bc8d77582c387909f0d2a227a316d2bd290e4a9c4cb95d52c72357c6ae846f2501146e18181870f521bd41c1c6d508be1aec48043038f964c7c1c183030a3514de10d82ce86071ea418183c323c614dc2a7c3ab07622a7229bc7e90b2a4b6c96e43038daa1fa42c081710f5214dc17b87030d520c0c34483408a6f1b543f4858102da463c2ca817102c21ea41e983bd23c6153c34a86b70df614dc8f484ab08360b3c10d8aba8a6f478c0c187730e7214dc300cae916ce006c55f45378df61adc3f48595073e4c3c4848811120e231c14c86e520b258cc05f92bd058a06dc6808537198a371465881bf006e101421191b88a9f0e7c36a91110e1e0b0c1328639096a2aec203841b265914de48388bd0d561adc29b854f0c021d0c93746018b262c0a2a7cb050c022d7229bcb090c022d8228dc3830fd21654953931f02da4b7c4cb8537079a0f0c1ad86d502c2146c31691110e1e09941278abb0a9e0b4416584070836081c31190428a9f4af4063854e8c5b4ed476292bd018e09042a7451ba4ae1c5c28d460f877a0f4a29bd31f07064a9c4cb816d25be1fa436a85810b2a1ea429b82f707a60e7c30786fb22220b0c13284b520b22aec20d90428c1f43c41cf86d50fd2463c0b0870f0d2a1adc3a784050c1e18b416284ab0c6518b625a82cf21d218b439c460f846a1b5438786b70fd216549538997261e24244088907118e0a6437287732086310c83190592c6602fc95e81b71a02244c6588cc91eba37348dc4537a54e265c3f4859502c2495c28d90f10a6e4cbc1de877707a63cdc97c8da887074c7c0b6860f0705194e694901b1f023064815460f89be1394543846d82aa42941b7811e87074c7c2729147150e137c36a845f0e0e4e3c1cf816d02c21b943d4933305320bdc8f1870124c6300c12982bf04ca2ca455d918f09320f9ca3584050ee60e0c0c18ce70c250e0e8c0859d261e24144648907290e38c408f904321b204d439d860f0706244caea846d1b2a09cc13b8cf488db5754236864795de0e64549446d8d9a17a40e587a12502191c236954d0ca54cce1de938e81eb02dc07a531fa63e0d6c0b087a908be43aca49825f1652165499791e3a3c62dc2997d257261e14dc482875311922fd2996d30f11c224145b395bd164d4c7e18083d30f52117ca4983bc87074c3c48188610706164c568531b95a22c240628aa28a37495c28d930ea4af0eac92b47178c721c3c35b8716a4af0ecc51d4717a61e241438b88c915ca2b64577873d0eba495a987c7b325221d745964717920a240c4648861261e4c7c388871714ea495c549451b920a240c46488610a361c449878a650e822bba28dd31b263e2b6428d8aeea63f0c3c987531b94ea146c549421788be12d420b841b01162aec1328216a0b31b5425a9059080e18e4311870f040e4c6634a82cea61f4304a928386a0872ba450e8a8b20862d9a97fc753265e1dea29bcaef14b214dc56352f5a4ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e5c53542599b12164c535412f813e1f42061c09f0a6e030c8288185030e140c05c812f02aa047c1b784d5011504be9c4818720a2120c39487232b922b143e8879f093e2dd487f860e818714dc04f87a901861284074849d165247d48e484d509461f4439187370e5248cc13286650f3e50cc35e812f05c60b141e9412f9ebe4c32061c0c3079a030c0b6853708b2027c097818b04b252bc59491f50fa21cdc9988aa70892093408e82bf0d7a150432e848f0d3a1b8c975822303bd0afe394873717aa468ca56893d18a50966097818b018603cc0b68537013e127c26a8259091a0afc2a0c4590f521af457386a9023e0994629448d862a04741a0824501150afe1e3845909aa00bc24f85950316521c16b816d02c212f45628401023e52b42478c530d2a0b5410d88f5044e2d9488a890310c2474415f4259813e2b14061812f0afe2aec3e8818b0f520964553878b0f02047486c42598186027c5628537025e05c424c857f15762e04401847f0fa2116424f87a90d52094c26a85950316521c16b8161097a55c493c825904de2a2408e88f5044e0b7e3258ac284b30f1c12985950316521c16b923305f6497c84e8f4704b20b7c238c46d0af233d41d185fe88db17242c342df945a48e4238919c84b3165412c8c931c8a3c0478e834f1595096652789e9120e2414465884d04b2467433c847111da2ad212cca4f16ca2b0c53188ed1472271456b412f818605c40b68537158a027c3d493c7017605f42418803005e44cc09791f50fa24cc4a6490fe825f120c0be80bb278e0b5c25e8595093e1264799826503aa076487f8c530c2a18cc09783c7091a23d491c8227a32e4672061c6f50a6e150422c8ac5013e1ea426a84db018652bc2778b2923ea1f4439187370e5219943cf83d3073e089c2478f950d2a12ec407889e844f18e4a2792eb259e19741a092f120b6265c0ef82070b3a30ac4f48907118e23ac50e40c38a6e136c26a86f5031615040b6816108b212f4562809f0b2a15fc24f8499044e123c40186950d561af431f94871a96072c3d483d3073e1f4444f81d303b628dc93c8341023e04d41de88f505322ddc4818861057e40b48ce823908da116c21b87d70fca1fe442082df15360964061446da05a2ddc48487db120e232c458865b0e2d0afe5618a1f02ea2baa113c499093e15fc2ca853709b6135437a854108b212f404f87a908fe1aa40c5816d08da094c1f4818b02da058456287a907a60afc3e883bd04ca2aec5c0822724aa116e1cf8cc90c96465c22d8cb68bff155456d445b8d92116c476855515a9116e364902d11da4cea113c3bd05321dd41cf948703961e4c0f0820303fe23dc8f4822708b62cbc2ff891304ee39dc6c881951e29244e6868cd1069e33e2325cb6516de1b344768aea8bff286450f8a2312da23b42ff8ae888b7352c0e58ac3232e27dc22d8fd51a22400479581450066192a22dcacb205a22c422d919c8f270e7ca43879326863d1c31b863912262cbc4808a1f232e40b451149139586465c8168aca8f270ef43ba839f290e352c08f891321d2021409a92790ce233144fd8b2f132e24045bb896d1432241c47688bd15d21e4c4fe49fb958627dc4808fd50c9640024fbd197143227dc4fd863b205924064808d0304f23d6a597cfd51f320d3c748490184ee09cc67846f58a6e027c05c817d09061bd459487d11202075456284d522221994307494d8b9214546ee490189aa2b148fa87370fa22ca4332933112024cf40af49019866559430746f58a6e027c9e387a9093e13544018f3304ca1bd23a6c74d01ba03446c8474d9e2a034c6ba46f581722b14307863f8cca1f42246cc930919161e0cb819b1a9d15060b690f5295a02ec4a6825f0882062c14684db0a8204749274537813e117c29b81870b0e341c25084490c7d194e14489008c7f16240c2809f290e1bd460145378a6e027c5f0816d025e117c25e863f0942128c074849d1652160c63e8ba709e2472439187290846099431791110d56194c16b83cd26622cbc9708aab0e9a4674616c3b115852aae7a681971d59194e13284ef17c204bc1e982cd03a6185c5558c2d18860dcc3298b2f8b3a16ec3a6819f03623932329c6ff141a194a555c29909de09c445c817d15562cbc2e48ddd0a2e3d02597ce1f1f9e3d347c0813f01ba0cb4389463f8a6e027c5f0816d0c7e4bcc63183cd0112200c5978c2d13b60c5437182650682074c16a4b2f88be1ea4175825f165e074c5e4811f03160a2435486db04452cbe12f845f0f52529408f818b050a0a240ef86a90e6e127c2c1463f8a6e027c0b683d30c7e3844616480388be2ca455d857f0ac118fe29b83d3013e05b422f8ac51172341c31f843b20b6200c555c59d209916ee2dd85bf1e6d200e40192e093cb387c28c901a8c7f027c0b6853707a622e49e3845f0f5215fc24f849924ea18fc1f38abb03b61f4493c92189173062c97b828c8c7f14dc04f849f24ea09c45f0816d025e117c56287a9278e05f443e863f1007495c826463f8c7e1724246479d944a22e4530463f9d323e747f68e1510063de229bc09f17c205b4097845f158a27941de8c430a6e1284074849d0f3a0b14594858318fa2e9c1e181cf266218fc3d9c59d0b362b6c555801b165d18fe31f85c925c918fe7a68fe71a5240ac75690231f52) (ReplayFast.packedGroup 6 0x97c24780310b6e54741ed92f08a6f062c08188b88a1f00642db450b80324532238c4412881119626d84d50cc9116e2dd92e0870f110424741e39962078c78942278dc631ca0f1c5c71e29030e2879648813f020c32f40198186027c3e88019030a504422f81e302aa384451341e38a02140c394873708be06140c387e90b2a2b14998863903c6480405c80b50062089c3718b750d561af418e8701023a078484f927b0c6e0e1c1e981b505ae119461691811062433c4684387873e11945bb8907120a225c45e9181183a2ae45db8b20863b289c49e93ba844f0ef461883d283c74cc428085030e6e06140c38ac503b60ef417641db88be1ea43718b7900b219a432e8c7308424af4487405996f21ea436180b310fa00c4380952f2776289a00cc0c300320f0c0da87e90afe05c40b6809f07860f3456287a90fa238443c2878f0e720c740ee81db05be3b14285401981861fa42c0817102da4a9c56280592402089c1e381b500321af45029597090e00bc0be83fb267a44cc0af89971512495a00cc227013e2b140618059070e0bd417887e90dc60f1c0da92010afe1ea43e88465254e30b40f18f2f02fa047497d8491220e0064ab8825924f20eac55a41e3a34a1e8422d83ab14ca2b64572875d29ca13d42aa81e3120a1ccc1908f6688b70eac4ff4387878e06d490092f918a64a3c22d422780b2030c3f4857f02e205b456283d3044e1af450283bd04ca142a113c3d3073e030c02c92010fd215fc2ca92a7158a027c3d487d1044e0e1c232cb6316622bcc56585e70e86271a1c3d649120621844828897120e232c8cb816108e2060c29b83870ed21e7c39c86390cc60c54232883103fe05f42ff8900870f59244818861120a225c48386c923020e1c54e8bb715b10e1e12b8175070e2ae455f87110c762552238c5370a822a742388ad88a83095c39d453793f2283c238c75f176d094ea9189f8844f2b0c5b7875f1166241444b8bb7165501e63208ae880b3030c3f48595254e2b1404f8059078e06d411387d108e20bac17a8253132e01e429b948e84a752cc129453785d6447c16b919d09822b441d18aa288e30f1c176c1b505bf495c8a14227818601641e382d70fd215fc2c081710b2a4a9c562809f0f520bb417586c30a16509c132930305be2aec2098a89234652cc12c8997291e089c2608dd3236a37aa22dd25708e10bb656280c300b20f1c826925703690b7e371930308362aec132821b05a9085e6168aed07462b0a0dac6bb0b8e172479a405981861fa42c081710b2a2b1404f87a907a601643e885370dc631cca4781b5042e062c7e2811d04a731ec7a381f303f22aec04583f70826113210bc6e3073e05840be92bd22660cfc1a19303083641b41859571080e0b3c31c8253042e0b7c46b8bdd16150b7e430838715e5085eb2488e11206526c57441b58f521fa42c086e318e643c43a4839f02da05842ca92a7132e085cb24818b1206218403c92df023e021409a82df036a150216fc7e90b2a0e7cb24890711960b7c31c934d14110b7e3f48595073e592448388cb05320b7c25582c504b233146858d010d9219e450184370982213c2e491bd0066337216fc6e3260641ec7e082bf98c20b3a10bc6e30e924af48a39303010601e484a842120fa00bc1678695297904be0be80b702be022a02cc3d3073e030c3f4857f02e205842ca92a7158a027c02c817d0a6e1b8c7e282bf023a523c09786c30a16094c161904d042e592448388cb05da15042e3845a825f027c06187e900b2521c0978537057e523c08e818307a605f47e286e305320e7c2bf858102c21ea4138828d04ba07d40f783350d52022c55d873908261e043b49303183202fc82686f504b10afe1e98537025e0164a43817d073e030c3f4857f0b0205c40b681610b2a4a9c562809f0f5218fc15f86c3132e142cb2482c304ca241c9818abb0406232c2eb841b023e4eec16f82ed943a28246f588f2857f0f4c3718299073e1fa4138828d0c4e0d24a2280bf095649e41768781057d0bb612c86f51596183c2e482ed0b8e3762307ccc51a16340430780330cb63c14790834f1c991bd66628d0b0fd21654b248909102219e42e481b68cf334043f485950c1e00cc32d8f430dce3c5232dccb11a3a1b9c8de864b8856407a31fc09f291d150630782770a81183e69285cb19bd0b7e48082df0bff275c2e68cd48a8332c478a42df99623c3a12ccf5d1e96171c7a7405981861fa42bf858102e20584562809f0316016495e8a870d86020c04084051e323cbc307850b2606094c1328abb083653bc16f8dcf04b23d7202cc18b07a6030c3f48581158a1ea402c8ce52239016606187e903160f4c2c08ac50f520164672887c857f1e2c12492e680b3062c05b827101861fa4097877507a61604562809f0f524ba429b825d0d5243c4355815f00b2085c3b484ab23d501661e990f105320e7c3f4805909560b14685948f209a2df43f4859516ee241c46582bf0c724d4c81688312552131c26291bd0b96439215fc6c902be0944662808b0846150426384c1057e3d744188f250c5631022a0cb7d1b123be437680dd1f6a1c4c7b2405996fa0a643f48595191a12d4167840728ce081c02c85411b9e3d7465886e7047236247da8d988a832d942f4862316c114de5ae83d284b3096426082bf8dce)) (q (ReplayFast.packedGroup 6 0x456846811481a3011406880192b061132068c01901a211365708b1916b22cd43408ab0859f145470740fd8d8202ec21784d509b6295c04581f52481034602294af0032034422680fd135e0dcc22f85830e6e4cc4827834125d6117c2c1873706820924594817d023a07cc0ea82cf0d8612442249224859f117c49294c90db60ef4a7782ce81fb0064022844d0a6e26bc09794af1ffe3cb42468515028e383c0b6817d290e047c6898e93010e055406b83fd038647d440a933111424b3c07e8ff8889b011400c89af089a0dcc0b68b731645113600c844d0a6f2d64287c5a516311136022845f0b061c8c00c80d1135e2ca412f844d03e201645e188c12a3d113622f844d0b0512367fa85111ffd11362798b5914f62c645a58b5115c21d1c3ae85e70d92473218ec64910bd076e39e86490d92585c95a890706b6232c9a483d2808b011456285b680b31afc7774045808a061c0c28595003216dca088ced290e15f42818383135e01640ed8537063a0dcc287431d8a02140c0c380b5006202e400c89af030a1f2c394873707a64cc412686390612532435e831d091a198422645a79e4e3a2c0c68ed68a6f4af42a841db935e504428187cb070614043948737077a0f0c371933116f218e40ed80b9016a1af4018831d023a1c0484f927b0c6e113650b8ae116b22d445588b4b16ee1b243a1890712aa58f20edc3f703b501660c28503135e14042be81872b9202dc059803104be01642a884a1095e12ac3298c7107a650b422640598f9614042818737077a0f0c3718c7300b24cc2287c379023d0fde2248d06859f0c241e94045a3a601140b080190a1e0b3a1c1ca3d2c6e2b8a167ca1715c2095c5708b5916a22ac436488ec822b04545ac41bb88fe458a022c5b7008a062c1c1818302c2165400c87a90b0215fc1fb82eb0dc6524c12e828d0a6e07bc19a81f5073e1f4439c8769044206ec16744859a3a454a1fbd1d302c2165400c929e870716dc02291d302c2165400c858107ee0bac1c143f78f52058400c8b990a6e0e7c28783bd0c4e06ee05f8b1916b22d4455886c90252419432c81ba87072c645708a7b16b2291c3ae8382822b2c6453d8b4f156213d43a3830d24a501162db804502fa025c00c816d022a0fdc4d78373209e0dd419f8f2f226643c418a95710bee0f5450289170c164af4646865b0c2216ec28c8d3508de21d21fbc115008a16040be91d302c2165400c89af07ee04bc32f84850dc604bc51783bd2555121605c87a908fa12142ff893a890b02e43d4848529922aec91683f50b4e477433283d28bff4b3c24293ad0c5a4c721fbd2bd025e197ca339303253d04be53d8a1707322b8208ac5810f5205f48e98019022a04bc37189af06e60cfc1de828507a504be88e8373135d045600c80bb016e01142bf85810f5205f48e981610b2a26bc08a8a7b0cbe04bc1fb865f1cfa17fa32fc74b0a22145470445ff94f609c4a3384b52392089c32f41158032474c0b0859514f604541fbc6e30db62b845238b5923020e0a097c0b70176100c8d081f115760fdc8788665025d100e20284030112505a08ac019017629ec02289af016e16043d4817d1cfa21f435d84ab28ce04548db86650cb6108c21f89a90bfd04566fe8d890c562e5c0a28327064a1c7c11b8de91a5e045440b46bb8032474c53d89af04e216043d484b52392089c8e482990afe1ea432f90f10d761136332879908991aee6fe8b7d0c562e5c1938de30bc9197e202840326a6021c947865f181a4e4232fc29907a62df43158b97058a49ac2f240d18032143a022c5b701de12840be809700321ea42c0857f093e126428793c710060f9c32f8c43197a07540ec9193008a1aec4d785110a2a11946998de91c32375c6fe80d1085232ea35dc74b04ca474c4cb9257077a19e6a7890048cbf12642c080190a1e4f1c24f87a901de12840be80bb1cfa21f45f08d07174e4a3c2118d4b0bfe196e28885151a66375c0ca8dc28bff1d3430885870b7617fca7846119bb6146479f45ffa552371c8a98ddf078637f22ddcea1032a36c2287c7cb135d143614291ac8a1704f40a48e4089bf051409c8e8488db24047b78ab31f75006600c846d290e061221cc3070871116e12689eb1bc20c2200cc46d0032143c26f83c708b629242dd44df88da061c28787e901de06142858095093a128c28683d30bfe032c0aa8611257a0974166824113da137c3e88e110f0a4784110802b023d16ee2dd863f9d86068c72745bb83221724776450d8a1e11b40c3850b003214322a0d2e31e9914363f484a3012a03bc52480cb05861fa431f8f332299142e236850f0d3513be3828301255911b6286818b290e1434287850b0a82006432d8a4903161fa426d84d50bfe0f3426c87d10c1e16ec23684ef273a518c99182791df617247c0446d82065474236465b8a1a062c28784ef0a16150400c8a490fd2136c1e385bb0cbe0ed48e4865a8cbf040ca8e85bb0cb74c8c13b86ee8c7f32942e48c268a1b143c285801902fa1fa42408a49129a27921bad04f0a1a1cac1ba460f823a2a9c04582451e8d10e622a86d522f60c1421c84b48bff13641e984650fa116ee67085c91a5114de29b83d28a83006428580bb2466062c2a0850f078e292497c948708db116c23692988a8302ec0c581030d8243dc87a8bfd04c6) (q (ReplayFast.packedGroup 6 0x1e6c3e68797000e0fa439a85f5004226341a08ab324b601cc84b4ab39c0a05f4889914c931b00843e6892f212d008607f879b0f9a1cd42f78343131a008484b498d81fe1a3c4c64aa5ab4a302a4c6c18b0d420a3c95e808c827f04fc0a28bba81ff001c1f485ef0bea17cc3e6898d0ca603fc5528ab3110a44dc9e5925915764532559c735010a09241a09538954b03fc4c686530f9a001c1f4868f154a4f2c442959f089201cc040902502b22aca552c98d0ca61f3439a834327aa500c53d498d878a05544c680ff830e0f14552811b01fe23e43394aa58f9a0f14552892f216a2ace3e293d900311c7e339859d09421c7a552c7cd1533001c1f485ef226e4f2c54c4a9b878640f254cd259212d26361b9953892f3001c2f7897907e2263253fc249068129ce024804717ad29ae03a806f09e118b643e862c94c708dc83349a38ada00624d0cb55134218f44d14a4980ea01cc7064a3d947a304c09d8bd2947b04e40a28bda8a473f1c2918e7494730c142744a37a4362b0a517c23b045a08cc7a94a2d9af6214a344c03319cd09be344912f04dd287e216915894071ea4841483d97320a345fe883d040127b67148db91c7d169e2d389ed21aa390a4fecf1d069e3c024fdcdaf1b963cea4fbc08701120dea4f6c197032238b21fec02f07f9279698d8b0a89bf10d42198f70828f051c26f8c3d1e41275e858912292db0a346418292840b3184863820491e7196c9d042a1854223ca3bec75326b21df23aac7590ea925364a68a7f1d160d3c7cb49558b8e172c790494d94fe0d341a58e60927b36fc6f683511bf51d563aa8ac085430a7415048b99f2e3ecc14f8d9e8b834acc2e088b8827b371c09e493b80622a34b1447178a92014c54c46298e3a1c8c2a54539a39600c40f6c1ed0c49050e29c9168827b050c38b813d1b75142e5d08b8e887f10fc314840c828f051c285456b9fda3f443bb8ff08ad315ac2b4808a8cc319848af4925a19a390248dceb90b9a3b6a489ccbf1bce0c946fd42a185423612480ca33003628ea47bc4330ac517062e185c11e5123d67ff85231d2523ce9cf8d8a91af2d345b641018d820402468c55b17e122e67fe85cd1e5922ce5778a2116da01ee52c8ac700f62d9a458c74117e114963a48669239d147e28f85251d2117f635685fc8fb313e43ec47f98c821fe2455cb2d06be2aa244fc7610eca2b02036c76500d9224e552801b161d1c5638a8b2c90eb4bb424890952361217e7e994f6882f1b6c20b86612ae514867fc8ff70a423a32418c6dd043618da407c1fb272d09ee41a827a90070ebc8ec47f9ac32224c45b47d791261ba23c9c8650db23a0a3c5c6db29c11e063b48749269d1d3637082908e971d9418888e48e7b2fcc7eb473b96722d62307ceb9034a390a08ac60f022a3ce2399c4891d7606c4712471f980e06345f547179b8e050c6ed40fb806a482407d471383064e9a21fc43f284230ca245c00707d2122a2aec55d2c391c4676c8feb03463a3a37cc24703f90cce1998ef28deb15742aa8a728d7753e48ae40d181a23b0479b81a31c99197e4bf9103226518fe31f865f1d3206846d5465f8346069c6a746278c4e17fc0d18d508cb731cc12e93c2857f1b8c63086050d6a0afa329c7210e4e1e7a0eac1d52929024e04986531e6d196622091f087bb11041ee465381263b040d38d748c7f358477181ad1c69189e0d385fe8c23100472591f0857f4e8415f460f822a18fa2ffcdad1dca068474d45bba0263ab40d18eec8b0f12c4a1f84b28af3161c2bc45378a6e064489045379dca066c6b14115822a42f471b819f1c5d13be079870b174d135634a869d0e1d12260d281ab1c8911366668285004e518a1f7c55514e90cce1998191031a3a5a199cee1032e38ca191c6f909dd04560c8818d1d3503f60768e7d17510346918906a8127024c771818f1b55024e0c8819b1ac1011674f8d368033011400c8007161a16dc2888ca2808b2e0c00cc0d100322b14586401981a2011400c90fd030a061ca4393f10d3500660688ac5012604540be811d229a0064022832301fa4c8c9288313290e05bc3d584550666124497692fb2af10cce08e831f09aa136c065808b1ada1f441b787750c1e0d0470081cb0dde092413b8d53184a3382191cac52b72453208ac0d1012605f40b7816b158a1eac0228019022a0c8c2268537076a47bc9ce87250e561cdc51a80310666047c8e580870fa255c49dd86dd07de16ec2448c4c8b7746645fd4537889a006402280d1158a024ca43811502de05ac08f807f18a6032c3778de516a112366708e5d1971113600c804501a22b14049817d022a56e4191c16116b2285c58c8b01166a1d7427c84510af622ac484927d148e0ed41338ab106462d44364891a86470bdc36b82cd274230aa190cdad1d36065479c411581a209843d5801906421b0408a432181a22b148a642cf8f560ed417591ef07a60a345fe8b9918e6223a049c0450642024c1678ffe8643034400c8313209e26ba049c18b01a22b14022801916322d6404983b5245e2ac41d890f28127006453d874716b22c643ae84f5166a05848c58045243e49f448188a70af61a14471809306420c8c8db8e0281274fc48a680d1008a006422a844d096e024ca74444da7e245342418481089a196c7a685870cf111368a687ab0716) (ReplayFast.packedGroup 6 0x48bc73145df875a55a22e8c1b11c8113363bf8b6c884b1094266453788be551a275c19b1cfd134e6cb8d87069e351a266cb310b422d12245ca5116d5122676394a4808b0114a8144258b46219a1ffce011aa61ddc1f8c3f12a0e06740cc8d4e87e348447a641938c1e064c0cc8e2c82b304540ac8733217a38ba1e2d11b1bb90d763a9877a8663067c39942fd85fa0cc40d5819f03663552198c2fd0a6e3b0c0d38d7685fb0bf41988f031d750cc60c9819d1ab50bf629b8f3885e754345b8428f8b3e1f620ffc1610c4d075617c8c08811b0c340464159832612220a0c311255d04fe2cd922282571d4c3aa41138eba227a07fc47907b903ee13f81d481ef1ea464440af82ba3c6a046c3af173500e67058c16802b1cac775400d8db64552003c0150072003400383e9015e244440c817b2225005607b800d011a056c01c801527ed03de5c18039051d02361e28b830072003400383e9100100e60e6800d802a17c401c805100a6292400695d31385003601c8015149201c40398075001a001c1f485ef0d1e17c42fa80f713421724046926524b615dc00a8a4900a6014400385ef0be230d462285f91365023601c80150be200342f780f71342164c04640f780720054524804f17de01340ca8bae8073003400a800707d200e407d9137088e2c7c07d800707d2499401c9137088e003400a868f0bea03dc91585770c72496c0ae8d7d280645ec26940f7802a001c91580f70a322f3a07dc039001a00541cb856c81ef0054ad04039801a005400383e9007226bc07b88190b1a0f149de9113002a17bc2f88b41100a18f459d40f7801a005401c89af0b26001c2f785f10b1a03dc5c1814081ef00545c19266807303ec00a812b1532003607f800d00721a5c029869f009a174425d4039800e17bc07b84eb00720fc44dd40f7802a29240298051000e1c9c34b80f701f621142888c45137d03fe766800c811b00542f785f1130e260c31e89808073014c00a8a49100e25e402885f1130e260c2ab8c44801b044c2ed81130b72001c01c83e90d2e1a3c2f885f312b2328409f93bf2b1e10f44158567001a02340ac8c2918422f4c07f846f0996011c387913505e62224073880b0fca2bc451e4159800e0fa489b808d001a00e434b868f02b203fc372870f05fa44d4179833101ce54544058a7315e249a451e84cd193e06645f24159995206645f7414195f618f457c413fa7ba174c089c7cf002a17c42f7866d01f603fe00a85ef0be2217a07dc0070a22329a07bc807002a2924029804f0bde17c44c889b7137a19dc49c405581e6111c578404382ba2e1a010c14101f5005600383e90d1e0054010807500de010c2ef80f700aa008402180150bbe044a07bc04301ee0082021c021002a010c07f811382f6444c48840ff800e0fa402180210d3e1a3c24780ae808700844038053009e005400383e90bc2176489b8042815f001c2f7891924b1010e3bc8978804300541e88043002a19cc07884470bba1a3c00383e9004205fc02ac7cb204900860218b83170a008433980150bba154c25e81bd0d421cd42f785f10bea0d0c3e587c5233e0d7487a8203280620143ad81ff025e16743c48a9080871a3c00a867301e2001c1f486970d421cd40218b850042194c442959f109211241218249204a0d040bf940307921f14166879d1781010e33985e1002900861e78015800e00e439a85ef0bea03fc010898d0f2e005403a804f008601440298071001a28f40ac842502260d0494e95b304e202bc1ff85db08ce410402a8b8a815f00844c6873502260d04ad982710bde17d494e80ff0f2e0054028815900a6109400380390086013c0068a3d0fc21f9440a913f009a122c057813f24d249c44be85cb171904fe2dc81c2822700844c680ff0f2e0054028815900a6109400380390086013c0068a3d0fc21ffc497805300a2013c39a85ef0be2294c1a294031282251c4a587fd279a31b463c8bc7179d005634780ff0226055c3e68021000e0fa4339844701e60ffc386902502fa3fcc00a813e8ce72e0c3e6828f800e0fa489b914c82b3056411d822f18750566636822d189104fe54480cb0ce5044e00381130f9a26340108a530e6a0d14a01813f030a1a8407f83ff11822e143cb800707d220640ac895322b629cc0ff812f0f8a2acc1e380f315820bc48e485190de107fe0038519177904fe01087cd000e0fa489b8b8325ea2d1a07bc04d0119008639a8021131a03dc1a18341000e0fa42f785f524ca3fcc08d81ff00e627ba07bc0210bde17d409f800707d2008440c80f702fa444c07f91370bb61a3c350828f26462a944c680f70042001c1f49137103203bc07f8ff3002a28f4006879702fa444c39082350bb600e42f894d7100a423c128820707a61f141cf835d21c643e44838431118e1c7cb19915281ef00842f785f501ee04fe932820281ef001c0898021131a001c1f4872101fe1e5c11a87c506ba0f4c1cf9403226e176c40c80ef0eea00e42f880f7027e06140ac8951040e01445c1880521c643e44838431118e25247b685191775254607b800707d21c8411a825114e629e42df8951158303dc3ba8007007217c42f98b830ad216dcac78c69084a3db2559c59d06b929e600380390bde40bc53c498d8f3603fa010c7cd004203fc3e58571072e417a010c68f01fe)))) (q (q (ReplayFast.packedGroup 6 0x1ede00e8a8e8ec7007454646fd803a2a22368c01d14ad0f9600e83e48d03007451a4665803a28aa2e1c01d143516b600e8a0089c300748524031803a00c2045c01d0115114600e866485df00744e0428f8c7a1fa212dc25b191e27f212dc9251c8901d603a90130b9a403a03ac5c305dd01ce358899080df38441e94053878e1542028c1ad1c6d01360cc8d6e803f389c0ca8d56803b0074026825b003e267c88c87cd0b59013e364919a809b014c00e807300ea01344b8868112bd013612d806f003e073400e804d009e0ed4028889f12bd01ce0398053003a13841474073803e01cc22884d71315138600f81cd00e6013402785d50df9096e00e89370da201bc029875d07661edc481876312ea2184483801f00e613844e584d713161abc0e687ad009a013c12d899f0b520ef41904763803e01cc26b914f117501460398051009a0ed4133849f05a901d603984e1003d01be00e85a500a5007e4d5801d00a61664037801f138644544828897027e259a038c6ad2c69014e029899480df26bc48c801d0f5a2452029c07100a6013c03a87d70a9201bc3b1891100df01bc03947d780e601bc3eb4915a2161f423ebc5af122116b64b38975018a2752037c5db0baa25f200fc6db003d015e6b381a11d65007e029805124a900764ef807100a6007c00e804d009e01d402b87c90f8e1f1453589850f8216d40bb85750b5a18fa02bc7c90f8e015c9908073097a01bc03a84f10dbe1d543e289cb1246270c4b389370fae275202bc3bb00ad1ce609489828b5b26ac4ca855b13a9015e02b89f30e710be6a0592d5131d01ce2d682f9131a24543e389ab0eea01c40378051009e01cc03a89cb0fa24c843e087bd1f1e270c57d86411f4e3aac808835112cd26364ea87c513192bee029804d09823e4c4c5498d922a16b62d687cf139516b63e689d505f216ac4c685ad0b2a445448288c90c8241e44ca45ad85f216b44ef498d93860be4029804d187216a445dc98b0b22267a3c8c7c50aed1d8e45d85768d3343842db41db8d5a076a30cc76317ed14a60c385290315159e6b8819d03323522298c75326ce4eda284ceb71c5606640c68ed480cf14243e780668a1314c42848151251251c436d928921c2090c298850902a21e442b38b870d3214f22b3c4b10d461dea298d28919de14c427f872f21c21dc436d956d00fe159c25884b30d26286c10d80a08acf45e494487070acb1cbc391928921c21b6caa28be108aa1af425d860f05822632033d2890896438412187710db655b42b291b10ace4a1c26e808b096212cc0338693018e24a49a387230c312be607780bc84df25fc137487589ae21d2578c18315ea17d2576cfbd1f76170c7854ae78d82097c3074ae381763e42535c04d00a60be49b48a6a95b71d1ca9f4ad7990a1064afa8984940723e40c44297852e280a56ac3f10a222b4e7a08db3032a3a8a560c1ab034a3a2a47fd0331d1223fa559c6e317652a9611b823b0dd52a6674e81a11b5d029e04c80a68667171c1994a799e1a36340c78ece94e73b4c73f81a11b2d1a3e749818d1e5914f6347853d2439294e342938694a311441474a4992fe05e491e4a3d903621541b34a03886605243f149ef8daa4f1a4dfc049237526f61939481178d26ee1468b9917fa196a4dcc0cb00620a647c349b78b222cea4dac7fd0d6e51a2390d3f1092e1c8495e49b39fce0c9c70f40d781ae033c6bb49ad935a43dc1e3939c935b02ec36089a104c24b0c58e924702de22fc01849a1863605ac8e0499184aa0b6474147d78d9619043eb9618931b1b6c870860f21ba37ca367c7630d9d20e683681d3216e55ca367c6cf041a20e24c3c55516a1260e1af8e8492c704a438c45a18b42258a347c68f2295260611f895287d7111c1f5497d809e46224bcc68f02650cbe0b484f70b460cba3a6c20705ae1d324b9c75325224a848c24959912a14aa4a3c315128d254e9a38bc88b3f1d748b6859f09f242824a8c905250511fe131902680773dcc01d447988fe11e43074331848253420acd3470681045608a833102b1252e5578b4100362b7a4a4ca1b22ea00c24a3c1ef0681250636d8e8292731d2432e86bf23b524be20f91f322ae12cc349807f014123d61da90fd23de4e740b5816f213226e238cc759135914863b58a8d0de5096e12d92770e32250a28fc5210a3e23d244fc3b10641001e0038a02840b001c1024893800e566a0a1c007028503f600380fc857f001c15f4713800e1c4a0ddc0070375221600394c88647001c191487d800e39f2433c00724c5212600390ea8c5b001c3164847800e434a15dc0070575211600391949057001c75e4819800e21f2405c0071ee9201e00389b49003001c68f47fd800e2ea2082c00702091f960038b9e8a8b001c2a24409800e102223ec00708f91ad600386b48fc3001c92f47d9800e44b23cec007108d1dee00393e88ef3001c5bf4755800e437a051c00701451ce600395c48e6b001c60d4733800e4c52393c00722211c8600394928e3f001c7df46f3800e25ca04cc00701311aa600394268223001c08846a1800e50a234fc00728651a5e003938a8d1f001c98b4677800e4bba339c00724e5194e00386f28c7b001c79940a1800e0282313c0072151183e00386a88beb001c39c45f384b646aa2f8c89315a517be1af8b908bc3) (q (ReplayFast.packedGroup 6 0x74c5cc81c7051a48fc54d93310ce253841309571072a58148b58bfd0cca160c16795f5097610ec2108b6109e119c61a486f30cdb1da483646658f9a074a0e3d23f051a092422482612c0a19c40e9866522d62ff42c187f5207a19b40e390908cdb1f3420f80188b07074c3328bfd17320a34a5081ef0faa49442c187cd0cda05bc29080188cdb040c3c186f302de00c429083e320be43ea2c1c1d30faa05e4a504403846e08b47c641d3851a100c5c28a9b12fe199413081d30e560e545348b9917fa07bc08192510d125814149923f02f21ca45fe85830cd91a2604e95f515aa00c49a084b08cdb072c3e888f9051a07d418f8b990cda1dc457e8e3110be178c9648d5307e21a24246485f82ae2dca336c8f90cda217c6a94afd8ee2109256ac09d2bea45d40184a699536100c4bf828d03de09840e9872b072a1994b028bfd173205e4928897f11f2040c3e88e01013a4724afa803100fe12c420c93af0bc5100e13081d30e560e543948a9b0cca0a348b58bfd247e47bc5bb810302f223e42c184032a72535c03f91c91c0229a42c88a9e94d329a48a085a315a92a7e53b8aaf06be2d02534ca69153e0d7c57e41d384c2074c1c983c9030d074e5bb88f913420984b02923f051a2e6458783490a8e19b40e9866502f20b3c3e894d70bc657d46a94b0f96ee1994130960517fa2e6414687ab030652840fa81ef0de6044408e817902de00c43e883e317062dfa0e9c2612c0a2e6491f828d0f5618e45bc85470c5e0d240e9818329421bcc08883e3161d2e1692893469707176c2584b7f89ba178a5bcc2612c0a48fc42f4b7784c258140c5866516eb07343e84a9b84c248fc146888f15352dce94393af0c6519965cc83b70cc9235e50088d696c30204017883c96bb053447c818a969b4724afa90c90bc50116a818e9f1a56066402249b392224532332d5df23f116fe0aa95388a6b0e4c91e8c608a5b2d64ac28b0a843316444a5401d8f9e055c3328443060a260c18387ed06021f2c1e8856d0dee1c0c259910918ba08644c485350a5a1ff4230801d0a5116f64d985bd0b7e3cd25a4c25b0b96399a5a1c6d1292901d603a8f3724763ce2213c0db084d2ce60b6817329ba001a597d2f9030d2ca658f851119292c8e3d0875f1762419258fce951b4a06547984b1d996a332c0ca8cd88ee71dcc3794ad78c764762562c4d92b550fb628083e681f303e41f64a2fa1a228bc7f04a3581762b123a5c7a50e95286e3d48a3490572b5c822432f87560cba0ddc4550375029e257882a8147028c05349cb805e286a41cc23d107110a621489ca81431a940504a818e7e2a02033c06726dd107e94490e10486107c03386db09760b1410e877122ae01fca06445b913e116a4e0c3bb20e903de0c180f68a73259c29c465b8fc2196a21cc9c1087120ae073882a8fcb16b43f24b159c1e14647fa4b0f82de00c257dcb63124e2d1257ac9f9153a0e6452f4ac58d8216b41c391ec94cf05345624a6187620e8c5334a3b87460eb451d493d927a29846f7834f1b8129861a6834b1b7928965128a6095e30ecc1d68ac8958b0e4418d920c9227244c5ff4ac195823a4c76e81a31fdd2b065608ed7036238b230fc0bb051a0a5430f84410da118461ef8610947b055ca4448db845a07441928a3d11b52aee9f88180954f04440bb4a8fa7264b5498349ef85020a2434f41e986964fe40f4898e936b164c50b45dd888e177462c40ef8902110407789ef136a4f1a546d41116352a263788dd494fb0ad497c45ff91f205fc2a841a98bfe069653e81a9034a351a53ecd5b035e38ba535c4590f524804a56847f03750c76356831c924f249c3e78a48924f249c2c687cd16b1249e54a8b6f16e213dc2f387a30c92249c5654a57847645c2524c58d16b117c64d785970b3617c2039c6db00e5200e16c8802947309b40b78392862f584c1d58316946b13ec2c5801c925f532c08881849253135c95e45658db21e9c3b885b5083e019c49491570aca24ba515c6e317b1097e12f950894371b6c8ea4a0591f20602500ca7d152527f6a9481869367403c2e58f3891bb26cc7ff46298c52126446e45438b6e150c10c49f38d3a1efc85649398ed224e24efd28915ed275681b8e988e1f19ac0fc931c8d9b0f3c1e48a488557231c41d86d50eb61b3412a83af041a2fdc8b982ab054a101c31c80bf05ae243c3874067883e019a4e6cd051e2e036467049cb886610dc81040a18d3a1a5407480a0938705444c1480182a220021c0c3110701007600e8af0937300744dc49ad803a26b223fc01d08fd252600e89488a43007429048f5803a23d202ac01d00a9270600e8a38935700746fa49a3803a268a29cc01d0a71198600e86608ad300742b4493b803a24ea32fc01d0cbd267e00e950e88cb00742324019803a0062274c01d09d11c0600e870085d300741744995803a53124c6c01d226503de00e80f6900f007440341c7803a071a26ec01d09b9262e00e8ba4930b00745f147e5803a1f924c1c01d1399245e00e8916928b00744a24463803a118a318c01d0c611de600e877892fb00745024975803a2de24b8c01d16e9259e00e8b4889cf0074273495f803a2d0a49bc01d1651249600e8b229247007458e4919803a2c5248ac01d15e9244600e8ac49177007455d489f803a2a9a3ebc01d220d) (ReplayFast.packedGroup 6 0x13c3588a2083d3338406b89cd019a0bac8e48186829706ac10987d10426038c67080d701b63d240a581ab03d22734a9d8f51184e125c25187e104861c7498283cd1e5a3bec7919343064a235a121c3c7242d084e3ba8212842b1da431a42138296273467080d701b63d240f48f0704e201846138f2d04263bec13f82870d3d084e0e883cd078e3c8c79c832506960da20f4cce101ae036c7a481ab093a273407180cd042607a43e84213856a08fc304940e83d3273467080d701b63d2407182b5093a128cab990688297338406b814b01b6125c7a4414b99c2036c7a480d7139a038c066814b03d213641848c5316260b8c24e824b048a3c1c7a28f231df64ac40e8821306960d3c79c8e4f067623c2109c0e31ea201840328063042620bc412888310a6103c1b591270a3a1dd42ba8f4c83d3052c67080db1e9227344ed81ab939a338406d870d1e91052e67080db1e92035c4e680e31ea2019403180cd184e0a6415c82b5057a0ac43548f391e0e1a5c24e8f452562052c8b38c7d1e9a3d042c794370bee220445785270cad052e67080db1e92309c23384790d7a3d040a58447107d052e67080d701b63d2424e8f4507ae038c95889cd1ea2018ca1b887b110221cc41691fb260e085477d81cf029e2d0a071cc270caa11240a581ab01c633844e680d721fe1c2c12684ef056a0af4158849d092e562c98640e38356052c32a8c2701c63ce40f48f1701a635dc16493f083d3509487f84ef09060aea071c14b184e19540d5942501c643fc12684ef09061aa46bb81e913864a120f4c655029606ac61380ef0a81038e32a814b184e3c5c0698d7725761a7c05086550e0e19542248f1701a635dc030814b073e0a640f480e3184e0a0c783814f03564aec34f869d257a119c0778f4100ca12747a2930d07ae17dc1f98877105a263c1218efa8507025416382c11089090e071839f184e03bc7a08243023a14646ee4243a7420a0c19b41ab829619540d58f17139a034c4948d7683d33ce4121824f04923c1c7918efb06a207a2164c09505920b0c42243519df63c8c1928f2c829f0d441a58e4f029e3c8a0d5c14b0caa018403190ff113e1c2c14c87cd20fe06ac30d8ce101ae0ad415c8f071e720f349078f231e5a0d2c10a882510a64fe41ea8efb09924b8a0d5c65502961c2c87f8299113e309ca30907f0bee186c0d58f0703d613247a08511241d07ae77d932707aa3cb20d5d0ff20fe1b74a12870b05c60ab421f936b0c1d052e32a806100c6033461382710ca6035c6bb8ce101a63c5c44f870b050a3bec79683d50e663c8c3fb81ab078e1f3479c94610bee07ac40d885506ce41dc1a68ddd0296393a0d5c28105120a1438584491a0e4f1c84681aa8fef176c05d91668e67194c6bb80d3079a3c5a329c9b3139a4fc44d989cd1e2e09c432a80cd184e09743fb8f230e66128c24b869f1032194c77d8f2d10da018404282431e0e236c1a78e4f128b23e4096810903091fde22489451bba1fdc83b49b38caa309c4d986c10d3e26ec32a49b3984e19544d989bb84ba02824d9c4ef049a1a7c436c7cd2591195632a886d12630bac78f486d934e3c7c32a82bd1e92036c6708c2705624af417b886d1262178c14789ae926309346139213126240c2436c9a71e3e195415e8f4901b6338461382b108fa3d043cb883f8a223d3232acf4901b633849f889a68baf0c2438f92bc87ab0cb41928ddd02aa3c8a170cf0703a2034c6bb82d7139a3c7c7a882e11e820f5432a829927e10f5616b89cd1e3e034c6bb809500d209c42408065104e20bc40d8883045217dc9e785d707aa3d14958840a8cab4c1c24e8f4485c33c1c32a89b31ea2018c9c9881b107e0b8232acf510bf210c4783823105ae0a7c6bb89b32726208c40d886d0caa4ac424e883f1e3e26cc11882e6936709cc79649a79b6a3d2406a8d76916b0f3478f488f843600c2433c3b107562a5a42fc0c5157120f67738ee10dce3b3a39ed1cb04051a467658ec905463562272cd9d1a6e0cac6c1437f8e7a0dfc61f40a38dc6028a25cc08b128a29fa24ac13709710d1e36687cf0f8e12541a3801886e30474045436f86e20dbc0454495862613941ca8691068e1eac8c38867092612542a444e58e1a0c4c348869504c209ac42f888f09ca0c4c348885f0d2a0984135888f04da02041b7834112d220f4018488f81121124220925b1169217e348923d04d609b43b186a710be05ac018830309c9217e91e8313213605e44d38247068520f604581f9158a26223fac4a1093a1522348c3710d211de63d5877904da00c2348c11d12fd0d1e22383130d220d0c0ae8347048e1396272808a8d23055c3e583ea8d13092c5da467182ae006225cc047006a29320d5d0bb0972468a0d2c1a5036206cc0d58d388ccb1a3498c465ba73a20f21e0cecb1d9d0cde16593ef05990a4e12e82930d2226ea167c1c704c205ec1e48392838f160c0e3852904c245ac0e39605233e2ff45cc828d0f56160c1e4865b20724e3425b41d382e641520e3c261247e0a340e3888f078248fc14681c7066e062a0e3c1c703a609848b582cf0792178c4d942cf851a4e748fb91f9107a0924ab841c783a609840e382cf0cca55c41e4903c8ccb0a3491f8261059e223c1e0c3c120790b3e0e381d315364cc4167876b0de6152c85a818a859f))) (q (ReplayFast.packedGroup 6 0xab62ce850e84eb09d41568cfd04e633a2156c27904ee3d6213acf6b1f6609d468742a182f21622144c16f23810a1e0948aca850b011c09d8fd88507246c76c42818b5e55f213fc4f50e861d2a134c45f0dc625d2126c6910781090e3b489ca847f1d6c56b4229906e438202ac0551c8235ac0d68f1c843f243c20d89c0843711148eb4213a6da19bc10d8b688297052c79f85151bad08460f887950e4a4c1200ac0150c5d07fe4c4803083d70c343a087a30eb204a427c87191096229c52988e283cb1d5c0f241e7a0c20e120f2c741061e16820d5c6c10176061c0c481c507a2072430f955117fa123c220808b03ea07dca0c414f96ba280a0a5c5110a32376a071c0e3203a146471040e38a2a038a07fc67b16dd03f673f8f1d03323f7a071c5111c35035e7f186c10176139c12f899481330a8445c405183fe06a40288d6280d31b848614063833606446ac4061a46a01840d9819f1ad101866c9819b1e2d01566a1819509d500fe01f88b5007e269c06b8f1f00aa0a1404a8ccd00c2018c0668c271e4601a418f93f1056a0ae44238f071e721af41a5949527f225a40178853104a26e2034c0d7007e269c04a8f1f00aa33341228285019a309c8d28c6103fa1af42eb802b0d5242bc7a085111e9a1464a6b8ddc80cb25a44b34055807e269c06b8095019a032c02a803f1261015601f89a71e3e0ae479c82b51e0e0ac415e82991df6035c0718f51184e4af423e8f410bf20f34791834b03c900fe06b80cd00d20264059803f1e2e034c0658d76807f309c03480d701760a0414487d91e8a0a1477d803f1e0e08fc04c827101c63d4403280fd10fa01541ee8f411ec60f5c22f80ff136e0fca07fc06500c621dc438882110f2079c20581cf0c36087a07ec03f1e0e08fc03480d70176026407e8f4108821b6c1fe821e81fb01a406b8099007e3c1c11f8f2d050a3bec13880e31ea2018c2fc86db043e073c0f3881d10d60f341a8839c813301a406b80bb007e3c1c613809902fa37740a58f1705120adc07e851901fd052e06b809902fa377403480bb184e034c6bb8497044e1464ad58f408133026478b80d31aee061401f8f07058a23e408a409985d601a604c8d7701a63c5c01f8f0701ae01a411f8b930566309c15b82ad108a025c17e4099807e3c1c06b80cd184e025414180ca80d3035c3868f1701a635dc04a806909b22be2034c0d70e1a3c5c0698d77184e02ec39040558bee17e42388f40807f052c6bb80d31e2e1c3402a8c2701c6035c0a58d7701a63c5c01f80691df607447a880cd01323ce4151814f087611045898f451e8209c45474099829635dc06983c71e2d01560a58d7701a63c5c02a82a3078e3ce2034c285048a50945c983230d2e1c1424092d280ab00fc0a58d7701a63c5c06b80cd00aa01a4142868280d3015401f814b1aee034c78b80d701c63d4477d898f104e206c0348f410bf24e4ca05827118ea0d42034cefb131e20bc44188271036015401f814b1aee034c78b80d7019a12042208069051231d4a3485f703c901a606680d70882120477d814b1aee034c78b80e300ca309c034849b1e8a4ac4227840a80d31ff407e8271288217dc1144055829635dc069870d1e2d00fe3718055007e0a640a58d7701a63c5c06b8069087611047a08099050a509425d4069829635dc0698f17184e035c02a803f0532038c06680691e8202641229073011618f42268285296502660718f511df60d448824069829635dc0698f17184e035c02a803f0532033424092050bee01a43fe860d1df60d44993406985320a140f582e880ab00fc14c814b1aee034c78b80d7019a092c02a8f41090211044cf808b240a2d1c2fb828503d501561f4814b1aee034c78b80551e9a00fc14c80e31ea2018c0668069042220bc44194371e8a10ec4cf85171bb901a60a58d7701a63c5c10380d701c6073c0e88efb050a0efc968403f81c64ac424d861b01c64ac4249843b0532052c6bb80d31e2e081c06b8f5100c201940668c2710fa01a4014802704d2026405a84210d2e19dc28e85b9077e3c8c0d582131df60d440f2940b069e208c72788a5007e3d343bb856284270914a3194b30115079677d835105f106ae2fb880a80d3052c6bb80d31e2e038c958849301ae309c43e843b1ea2033457c8069108a120c7a08265055e42fc79c929d1df617e455c814f8696053c791824b0115052e0a580e3093a4ac20a5c0d727e206ac79184a301ae0254613814b1e2e0ac415c88451e7209c4142834b1df60d44327414b853206ac25180d7012a018c613814b108a09c434f828b1df60d440e892c703c9052e14c81ab1e46128c06b80e31ea201840318c270d4e097416192bd1e720d2c0a584cf1e9a2094429908506d60c7c1a88775040a02141f541ab984e033406b81ab1e2e128c10382130906120431e93f101c60974121824720e5090e7a080e31ea23bec30a82e10bf20b7450c4213984e033406b81ab0946025410380bd042609741e182cc84274fc406b41ab812a092c0d581e913de54420f4c48308f602ec354830883571364191414b8eee0d2c516836a81af052c0d587c902961f3406b40ff81fe3d0206bc9cd19c2035c0f482e31e0e036c7a4814b0b7203640718f5100c2019403183cd241e0f1c7918f390eee0d2c5b6836b10ba22942b18ac90eba) (q (ReplayFast.packedGroup 6 0x11d42378cce84ff0a04204951c8397340425081ca84f715744d7424585ea031c559418f82f200620c6c1c50392022a02cc05903fd015e24094390671007e0c78057031a007a0c7ce3d1c4e063c69f41e3a942264c72388fc832b05aca4f414589da02e44ca40f392321b0405d80eb807a27f2054c8d51cc902464cb80c515e901ee03d8a2080ef179c13f406184f6219202fc6df064643b2007c5b90571002e00582d914b1002e03b81e30dca003c05480eb00c20f343e885b900164fc4597400b84e2314c0058a9300f64e744a2946300aa0c940a4400b84e2314c589831f130233cc2a8805500160c24122904b029209e40be8b1c8017033407980ed11fe02440a48b1d006611cc005805f1c8a3c0411682848017051461281c313f6204c2649459227e21cc58f85f7015a10b400583f2812309e41198cf71996024466c41499dee395c0ca8d7e80c303ac054800f00ee078c13883d300c24fc413a814900f6481c549414987a6091c9f8939d240e07f2075c0770dca2dd2054c3c9078e01dc1de86b1078603ac47c897f15262e5c0f08ac714b22dc412a814f0f6202a4930890681d701dc37287d10b720f0c00780eb1e1238fc09d81490baa174c7898f1508660dac9f88c8d158e04a41a788f71dfa228c9a384111de10dae09d80471a02335c01982791de24d1c77e8a632279052671f813b008e1bbc69193f12bea335c789803304f211cc77893471dfa298c1a7842715423c4422a952c81d701dc37287d10b720f0c1de87ab01d61bbc69194fb27e24724afa838b028a34040408eff0bc6070c40a881710ae21fc0a48cc708e6132ca218c81085a39cc73d8e710d42180c9094149828a066461593471f1a100c1a7836a81d70f0c03b86e50fa217542e9814701d63f2c73a81951b1e12ac2d58523165903ae03b86e50fa2174c2dc80df0386205c43f80eb1cee06546c893f10956340c7e48473288503ae03b86e50fa216e406f81c3102a22840f186b111ee2b1c09487651cd6273c4e98b7125fa4762007c07703c609c4372840b01d61f442ea85d30bb20f0c1e385b91f723eec7d6800f1e16037c0a481c3102a228447b851d026639b40948ac688171b9420540618dca018400b87d10ba623e46fb440b8fa23ecc62983d106524be416185a70b5604c2194cf271b3e230c0c791871dad078e5188af114b503ae1e483c71e1644e47de80eb0e5a06746c5407b87322bba03bc07b03c601ec03b8a5904aa0b6420587c916aa1ac456383a106521b64741889928be04fc596432994b201dc56383a107322a4c36582d908161f245aa82710d621b945b38c23041a55a47c487dd1626314c1e888df0aee3c0437685cd1f3901ee03b8a5908161f245aa876f0eda44c403d839915262b1c5b38c23074208342ae8f9c80f71db403d807683c701dc1be8a5904aa0b6435882710dca2b1c45983a10f260e0203bc40b15de517c8988a5905b2102c3e48b550f4e09c43728323273a01dc5498183062648f485686f32b8625e40b58f552526078cafa8329002e0f3c0bc897e86531a5458989db23fe45440be902483c71a9c34e84b525f24e340f14077881629641918b2d05b22b1c18687650dbe57a49178b41075a04a403b87a309f22f7c745840f06521faa205c39f076e0f1c3e487bf0f820f243dd8b5514b20b642058aef07322a4c563840f10ca22640ba896f027e05845a085b11659103e358883b132255a45b3440b95da003c8a5913887d739bc6a38ccb118a023a1eed1c7278247121ebd1f714e2196a170c73706362e8c01841a789be0b84214902880c729e40318eb514f2018c0d38d6886471f2419143d59e4e390c3dc81b11e590c8e3b389af07aa0c8c2aa83230b361cacad1876f0f721eec8098391245e3ab40cb81ad1e9a4e346db43d58ede44c2191c7670ede1cac59683b723f2283c1918a750e8222ac1ea87c716550f563b6876f164e2aa43b38b2d0ea2190436386b129fa531c99c874d14810c8e3b7872b076e47e4507876d164e2aa43b38b2d24a229043e387f916550a1e140879e842b4a344be41078392041a0d7c2871661041e0e6856d0f8a05fc5dc81af0ada1e5c3c187cb079e521c0bf817907a20f245dc8553037a459c1ea84f30e6e041c1c894d718b20d0421e8839042a45341eb859506460f7425783eb1d8a25d21f5c2df07d60ff68268b5887d727a452789090fb60faca4785cf09822bdc5ca8aa287d72ac45ca8b1887bb12d43628369291e2b0c58b8b9516a50f5eac1914c87ab2a342c28b0d1a4e14b45838fcd06d20eac35d8acc835f1774248404d835e01321e0c1cd03090efe20e8c90873b2ee400c438582ae260a1bcc44b02ba022a1b4d1611a821b9c1b483791aca068c8514379835a069c71c43699a8245843738a9910790d9e2b38ad28327064c3478edc86a3009c0158488869716a48d7433b8a2a144c2838bbf11c90c8e2be846285fb396c72c85cd1c750be633c85110a2a384a174c31b00610a061e7879b0f9a1f143d483790f1e1dec140801885c310d421b864a858f08e41178e5e8587045415dc8f903090906120912280d7038443f884309a201ac173415382fa1a6a055c1530ce1023e04780cf0fde02aa15cc6e50fa10ade5328a930036297a159d0f1252a1612158c7a70d360bf43dd8712855f0ab45ac859b1661) (ReplayFast.packedGroup 6 0x325c44e885112c604ec9178a910c6e3a6429786f280bf04e402f8b6e827304e43e6815882732cac2d287650272295493e8905112e04fc5a84139965616940dc8aeb12a2225c09c41b9a4a205645958a91061a0ec42d287a102521d9427a874724a606e45b28a551216070c103910f10962134a6189050cfe23a20e1c7690eca315431b8b5f080e27444ac415987622cac2d28b6d02b22a444b1884d120a03620acc15916da494433d415996562db452a85a50eca49f4482812902b106e618685a50f4204a43b2927d120a213444b806d138a14ac5af8c3716c9056644b924c8277258c54881290eca081c1ab835b221e0c2c928815882732b0c595813f16a20df43e684cc82230df43bf401d83823db2003c305060204e438486b90e1a4a341e682f7060e032c3e587cf135e0f4400387e9003a01940c58185078e16f43e3941505be4e740b58917195e04445a48a24800f0bdc18381390d721c3494680cb0f8e1f2c1e887cf0dee0f341e3800708aa10bc21c84b50a862fa40af817d0bfd001e09c86b90e1a4a343e387cb07a21f3c4d189af0dee0f3418082f7078e1ea4992891108b2565c003862d02fa09bc08882b680cb0194797413982720f1c09d939d0f561c3418082f7060e0f448ae86f70e061ff40c3816b0ef2056e20c89aa82731f2c3e781390f5a0f444d1413b8e1a1f2c3e789af02721eb418082f7060e0f1c1e8813b228e4be40c5801d05d904ee3e7914d06020bdc18383c707a21ea437b87030e6a1ff40c588f90aa104e63e787c70f9641344d74137a7e2061a088d38f0c56172c6c4410d92fe0ef207fc3b501fd042e3238a20820f35b4074ce01064e0112066c1570fd901d6731829f1a8d016e31d8b4a809711fc8b540018002321c3d387ab05bd0006025915d01ce0f4c1618067013a4fc40e380e9019a01fc0408083273a00043968107043a27e40858d191e723f0c74d8f9f027208ac02d879b0f9a1e1403a871713e9016e02d837a82170ec41d689e2820f30ac37c90ad06e61a7435384b101c305ac058c031129201ae20d83e30ee5019e1919216809700149f88001058657d497c91c9139a0f4c041808100fe09fc1bd804900963a6c68c8f391f8604e413b805b045608c47cf93471ef5016e019900f1e72016c0e191531026205c89f806b097e02c202dd00f0b7201d405795cb0dca287c803404b94760b7c3e3892d146e46fc90c8cdb032e334c7348bcb1cf101267498fef032e3cb2002c8f90e5a2aea000c0050092012c7d1800111f2016c6f885151f51016e29d921c800b000400282c50221001602d800100960014774900b02b603848e2802b021a019c9d140e1820e012c002900b00b63ba40ad945f01c2032400088f91c3a3f9409b9311241a1d8c085806720da0d147bf832b027504de02581372015056e0258001253604de0c88f44800b00040029375253604cc015811399660f4a002c4a7093a000447c810700b60014a2f91f320da044c015810b19664e8c1a2813702b63b947f78e171f863f7c7bd82730795056e00088f906fe04ee530893e826f01240258ae90c4625da089c4a7093a47cc000920d238a04b40428223056a0f4a088c1110196009c0128461044a107c0994111810201fc10e802b0259041e02d800121fa041c0728c5b2419041e02d90fd00024fc4502405b820e0004aa1805b076a1cb202dc05b0002041caa18111095a0274084939d129243c2088c001020e0424aa18111273a170a088c00100b612c4371872c80b7000408395430f56000c02d80490096127425184972bea3e8c15a82c1071e23e416291c7215a38748058fe511e63dfc195895707624c22083c45f22560acc00040e1925603844ad83a912d5038649583af074225da06cd64925222db2010c1cd02b600842b7409581b23d82020c6950d1a48a2010c38b0792072408381cd07a20f3c04484230896111c221843d0ada1dd4010817b0abe326c3c1878d008233b458d80f70afe1604088817307da105c2fa88bb141651140ee828d29a20b7c4898275136a279a020c0411a4e45340b894af131a08d40708b15012a3ebc73c8df9027626f2070ccc10a32348204ac00101b209dc82080b1026e1fc46e48eb11d0e317c7534041961a117c2c3402187a207340e484470ada1f2c21e838b0792041c1e781bd07e6008490e82d1089610f42b6878323c253e43c68443088e108c05f809527de0da4201859516362a3425482690e6e140c2808ec5209e00c410388f3046a073c30b804115522b0c5658ab902261b243d78907118e435c55f4041808203841388ae303720e0c1d8904c8373244c53a81291c5e395c73f83cb1b8103864cb9283076224244898811037204a453a40419ba21c440708409042e0104530440992263a2c24a8e06880710f42239583286245321b4c6a319da4b5a010c3f3039a15b41e783c9088e1f2c21e84430896041c9f88403243a0f446a5842301120da48b08d4101c2105c7298223158624f44a683b114e6008428c8ede88070fcc9f881cd0ada0f241e884470f96112c1c5929b06d22dba1f9c10703110e665238ab10bbe2d3a1c5c1cd0f8a15b21b5cad9141e0e6453a434f95d22a2c1cc8a1c86733ebc6fc8e791f7a3e3420183271219074e2ca81d316190b8618c82e0826f04ec09b8e0283ff03240ff4285919a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c449458aae87c32a2c31d8a8287bf106c44743dd8d92460461743d7918635141eb415391f2054a1ebd37d1c8506ce026819f036634ea1b0cb590b2e2d12154c1490336065c69e420987fa453c3e691e281530474273400b91961bb421a883b055220d412a881f11a60a9c005820901aa02a460783611e110f2e602895286c31a2c1b0846928d90efe0058a2087771da44a043b7ac7a2ac21d4ca2305b2297202fc05f16ad093627d961f26e1005612680148743189c2db439d8062104c25981d50195068663093a106fd04e612e813881b3068426b82b880d31b9403440238dca008a02ec6e501b1001e003805c83d31b940f44347868e01721cdc6e50a8d0aae155805c871f1b942b2438b8dca29b21bfd10100b90de637283f686d3135402e43578a36017204fc6e5013d0d16372845a866f212402e4333aaba0172198c4e900b90cae922805c864f490c02e43238dca40c2184c6e528b10c1e3729024860b1b9463a43018dca3eda17bc6e518c50bbe3728c5285db1b9458942e98dca1032171c6e505c50b4637285c4859f544c02e42c1ab72017215fd2b900b90a8e372903a853f1c7c02e429d8dca15c2148c66700b909fe37290ba84df1b948d142598dca19d2129c7cb00b9093637d805c84971b5c02e423f8daa0172115c6d300b9088e35c805c843f1adc02e421b8dca0c220dac6e509e1068626c805c825b1f1c02e41138f9e017207dc6e50d85038e50a8591141103460058a070b22284a057d5392c4a047a04cc7c7004501be20c854c80d3008c037403b88aa135c3ef952d27e212dc36d909529d1008e01183b7064657a43e4803b243d008e3e283b70f921b841c7925129f205cc01183d1101a0f3c0bc817b0522128414993a1285e44c4033c9af264611b42e38d890de9008ead183b7147201d418d873729f2099c928838f0dc21f143e487ab00ba01a425484ab285e1ad41f391310046026400a80af01a21b0c23e84a114720c6c9ce818b135e16fc089806681a3224417590e707a502be18d81730e4a4e743f2914c8133180c10d4069876e28e4ad186e104ce0edc16a80691eae01d418d8737273a1f142e188070836005410f83e70c06518203ac31905d1015e19980d0807700ec1e687c5076e0a64191805703061bcc189962724060bbc856834112d214145898f550d2a4e6c07d40639af227ea02bc7c91222453401d83b714724e741e88063030a05ac14c83cd03161f243e289af195e01744d6892318a62c4c0968577211654ec02b806709061b7c85f8fd301c5019e12c897d00cd015e4c5805704b2019e5a48ab680c70edc1919217007623e41db829907a21f243de80632a72314c0b987552299018e3d583930aa21a5439a403b876e00ec14c939d00ba018c16c832301320e441c9831b04da00c403389cb0449019e02e806305b200ec04c83b7053207248ae8a6700ce27e41e7824d075a134c0d080748133019c3e481732645019e1db87c9059e1ef43aa9117229900ee1db803b00ce0c8c3e1869d07ba0f4a033c03b0f560f4c2a28725238e0e4201dc0af0aa2017403182d90f920a64191837d0f8a05bc0b9816b273a0f4c03380310b6a272c8988225013200ec03a81b5063e1bcc901839b1eaa4a4c4d789f910d62c7c506812910de266c80441b580ba27dc9ad91bf13f61b9c47f84f1135a094a01dc03b032e066c14e8d3e815f0c8c90b84a10f8a0a649f8805d00c60b643e483d322ba0f5c04189c913f202bc1d680e5836a26ba031c3b701ca088c00b8063238e0f4a111c0e505324fc411589ed044605ac8e4807f023e062a115d45f01e304c4099807f18b5039614c80f101ca4572078c0f102e61e1c9178d4081e303c45338d4081e3088c3e4816f02d605340bd939d006208ac078823f07c254b48a6423fa73a0a64a3f8225229a26b45c09323040609d464581ad0546397a078c7c902f605ac0b7939d006208ac19187ab01e208fc63e83db26d22e040dd838d0bea1f143a7423f81e208fc34686930ac21f0a11fd02508762e8c8a6422ba73a1cdc1f283df207a1a543fd42238f920a6419181830de60c4cb1389f3076e48f43db87c321e21b3400b915d27e21284041914d0c22124210ec179073902461be8090842f1ab411f40158e56005210ad0390a69079e1258330809b06c402641dd89fa0efa034c3bb00d1073e1278378838f092415f41c38d7a07cc10a41b9883618da0accae7126d04ee435839a821f13d49bd40ff8f8a26ba02ec05d16a204ec2c68b3e80bb1f245b787cd16da19ec56187c916de05643e681b901b22414464884d12062db409d8b3f00ba070c52a80ff24a246cc87e939d15220c2c39b810f02de1c6445880310242154c1df953d16c9070e3e48b6f02b21f340dc80d9120e231c09d8b3f00ba164458381c316ca186420385ab0fbd070e5f3805c83731f246168b6e82b304ec59f85a30b2e2dbc3e48b508277412402ec05d158504e619b829282231e9427c81e680bf01dc482405d82722dbc02f8aeb0222017202fc13916de1f245a88b2b00be1f149288b6d130e2a4445888ef2232222c64b8b3e80bf04e45b7805f14aa2d9410683ad06461f245a88b2b02520edc3e295e916da2cfc64b889d10a204ec2f0405f94aa0eb409c8b6f06461f245a88b2b02521b6402f85b30f822cfc3e28b6d130e) (ReplayFast.packedGroup 6 0x25c0af85ab11ea057e0af91ee83af127406685e28363062c23e8a8682bf026488c839f03be025c87e86e30636044c18c872502c2109492887cd02be06c43f28afb0762076c55c41b181560ec4a1540ab95962abc5548a511545025e88c81df073e026487e809703ae43c40f74097812e02640ef839f223243f40f181b103b2075c87885b70156099c0f3925123de01248ef83cd0dfd07fe22883030739075e04b81df073e05ba055c099223216dc1cf81df21fa43c404e81e303b2494410491ef273a0f4c39b807528c611740cd80ab031e45f437e419b873e090204bc1df073e446487e81e301320764928820904ce1eac0be8097010205ac81e939d00621c9439b91cb03ae066c9f7847d174607fc255841321e200648c88241a2ee0f140cb8e54833749440ef839f223243f40f18267010240f49ce809702d600c439291cb03ae05f404c81d904120904315819b09ca16dc371922d13110906133939d079a03ee07d83d28103025c13380bd2a224af4040939d111908d637182670f560d5c55984b503760bda0b7d39d21fa05ac0b791ef0e5649440c580310ec623e4a6b806e844f18340eb4221806255d411041dfa232077a104ca950762297a0efc099039a077c1d88a491689077e557858d156107668c68360836327e41d88a2282bf2dc41d88ac682970ccc56583ad14b904f614083d281f7079c446409188aa54b45ce408fa5f2461c1eb407b8462023a03ccc4b1a4e0664142404188be55648a290f1039a01ec82387290e6e16a4a57955902e205b422f9145130a1f34089804d169a1b8c4af80fb008201e42ed85372b1e0f7c19e952f05a218141a440798b521f34aac845f228a073403d804d208e044c5a686e301f6031c4c2895f0082022c13286ab0e521f248a785e3097a1274418807902be0f3404882cc80830bc40204079809a022c270811d07a60b5c1088a7d020a01e40cf8049233a265a03cc2b700f20d8a082c25b15ea012479381b11c8503ee0e6845f0b524b5c1a54091aab201ec2d481cd009a29f44c281d9178a117c8a2816d295e1f3408987c902e21ea42dc83d303163b1c4fb824127e24fbc49a85e3027a0a644af9313097a135c62190710d5609c411380910296179432682311d023e0a048d10d04120f740cf919c80f71f248a783bd0786073482387290e6e16a4a57955902e2117c8a28985229e044c3e687a90dc6257c159828b02fa01ec492834103e60b4443a80fa80f755643d485a908be1f348a78985228a05c4a5790470e6e07341e186e312be0acc145817d0d560f1c39487c90e4605b408981052a72178c1a5808509ae19644f2807b20b60f7c332407b8bc612f40a382b704ca1b8c14c839f0f9216e4162849d03be342c31b81e104b2142c11a836300f209c41138a8100f62cb45b885a507ba40b44e68b5b237901ee24586c70c820e6c671835f0bca53ea03cc99700f6024403c902c86c7147c38a428b84ca062c4c682b7020e0b140ef90890516178c95e8fb104090cde97c804c86670ecc1d88a3283cb2d5459a8b19148e079453d405b80b62d3a190c7c916aa16345a0419daa0212340cc819d195503d64808a58809b013407a429b9556404a057c0af031106ce2ca91a91619028634e86a7014212c2026c1b300990a262bc8c94834b1bc4696404d809a351c0ce8e4480a30694028421185d64be20f8c783071617d20f1c1e3078e43dc0b9914c83df2c342db80f483c709848568173053504ee878939d215628e418d8419006103d61f98320813f165407e819f0ba1020e0f8897c80fb0844144925104c242b41e381e3268e07d40f790f7062626844ae8099294205bcab588ad063e0df413882b900fa0f242dc865f023a05f45cc85830ba617540e5814701ea032c041809f095610140d38d0b19fe04ea07acbfd006203d40458413096904ee6628485210e04ec60f428986265284130833302fa01f44bf421185120844130833705350236551808d16090a6e4d6914c8513044c108c40d135a0844584914f0b222d02108c40f081a453c205874106c6100c1b1829b081e10348a7840b135a08442c883fc8423192431c914f13422abc59d830d07621afc9db8409120a4c04144884d162230443b882070c6a08445b44363881610348a789ad153e0d7c2c88aa28537102c3a0840f0d9210348a789ad04e2104454f836506c60d7c2d18aa312c2259455f96170d5e17a43208907118e232c4a1862120a61bac14d84bf098510468a784030c82104458244038806247c1d88aae8823453c2c88b3c881f103401189ad1616453c2c88b44881726b4537840b0b2629ea205c9ad14de453c205440d80460ae2205c59114ed0ff64d683fd0e8229ba1fec3fd135a29bc1af8aa287fb26b457f83fd0d9226b420186390c8249b458286bf081247e41cf877d0aae277a204c7250e56476a201c6c90b464bfa1fec023135a2c2a1fbd23716810fce419929887db015411d83d711fe2df454489bd1c8a36a406f8c2481d344c482491310b6a44c43e4802307da03a4011913128be0fcc04e89fd244e4fc21f9c18707724fc21f6c8f9030a042608494ca81d31a6c8a680e902ae05f41f640e98f9235b43b787a7299624bc27f81830f1a2c9407482b687db326c3c8439b95722af42fe434986920e6a1f2c74114c90f7e1ef907a87c7)) (q (ReplayFast.packedGroup 6 0x68c7f6407b81d20ae2037c79f0cda3d1a035c02f06a101a61da802880a340047f48eaf01f2388201bd3f102a500ce1e4802980a228e40148015273a05e43ea816b0062094c0bd81c902e605341e88011012e02643d581e3079e00cc3b58763006e15a43cb81f107160e340349289131201ac35a822704ea244c4f8406ba73a2acc86282510e7a4532034c011147201440b9939d02d60054014817900661dac0a6893a8067025c04c8b1b0042074c3034029802a00440288097013200a40198a3902e605ac9ce83d30062078c3c291c70f321e6c0ed80371636074c79c8fef1f863dec74d9013202a03741188437031e385c1968494806f1d8c037403380d2094a014c0150022014404c8007273a00a492890ad23ee4be413681b10a42570c0f7402980224e740198caf0052001c00a877500a2025c04c87ab147205cc0b58031006e16dc34c876313121dac035946305de0bb40d8808f00de54e45a383cd00f60e2c313407b82920694196939d02d628e401887ab0e4a0e349cc81bb04de0fb4031406b8022078c0284037806600a40038051009a50540d8813b23f100ce0148011273a00548f782f10e6e0c6c51c807504ce1b8c2e182d5044251cc82d823507cd00a69ce800700a2084417180e725f2518c403869300a202748f7807506361cdc14c939d002a1dd40088097013200a447a90f103a63a6c7cf8f7b03a20b940ff80fc805301440b986e30022026425585b707ce02040b740158022026400a82b9000d00560088051013200a40198015215a0d1c34e826b04da0f4c8e3803702e605ac0f7815b006100de0b59251215a09b41a3826b0d3a0c4c0c18097013200dc05880a0806f1eac0b983a101c90056019802900a200dc04e939d07a627248e4826729a247bc125880727460c6c00a403780520d5c019807d0022014404b80990f564e741e981db238e0524026801707ae00dc118827313f228e40b9816b03de08fc0188b7b083226244d580ef20e2072c58e83eb00c60b9c03d812310824b646d3403380a205cc0bd802900220b048a6402981320ae4008c051012e02ac0088a3902e605ac0e68113273a00c401483d30f9a17542e991c700fa00cc9f891c9139242b4903815f04ea038a019c8ff002e1b9c031803308ba1b6c5fc4033849e0a8c594402980521f3403e402980a2004497c939d147205ac0188113039a02ac04b82ed036200a401981db0f9a0f342e9805501b60a240ee8a9304fe1ddc0314033805200440e6811300a206c417682ef25f24e740b5817301561eac0c18313215a1f3434486310c4e1a54045827f051205141e6806301a21ddc02a402982260044177805125f24e7451c816b0062026422e8029062642b43e686890d3a137403584b4805302ac0288011039a044c0d882ef25f24e7451c809703b600a40be9511060a03b44898055068a1f342e9806315261ddc144402980a2004497c81cd022606c404b939d03b605241778329163a09e41e680db13e10046055815505e20bac92891ef23be0c6c39b83d102264e742dc8051012e1eac51c911900621f342ea85d3079a00a40a380af02fa032c0538033129e037c0088d0904f227c206fc17d19d23ddc2398a6e802308cc00889f104f2345c2198d14802300dc0088f352bc63452008c03700223364239827913cd00ce0a38f271fd63fb47458d0f1fa23dac06f8433008e00cca9840a7828e036c25484ab014e0b8c1f38d0b0602069c51780e1006e03ec192856b07ed03ee78e80111fb5038677b8ce91eee037c019915281b705241eb832500a9032e9ce831b00621cac39285b9023e1a048e58087061254b40d391e11eae342c7e990111e763f847be8d1b01b632ea057d39d23de0c6c51c803105d60bd41e88097175a2a1c37e83f505f100a60558155079a1f349ce91ef063628e401882f105d649448ef873705ea0f4416b811300a2025c04c88f921e233ec0a78913150e2a4c5c08ba30052465c1f4808104261b140958a0129da476454240ab80a2025c0e680ab009a461c47c94150f9a01fc2f1807d029e2a1c24082f88157014404c809d0f9a02ac05780cb273a2724856869d01c20282057c0fb24a201440e680ab0bc650543e6807d0226027404b82e301ce0af41e682f1273a076c8f787250e560c6c03a81b903aa0c8c1ed81d70c2e244c5008f3b1d024052055c0510f56176cafa849d23de03ec392872b215625e402885db0fea1f3403e811309ae447cafa86e324a2027425e81cd0082058404b809905ae0b8c1e691ef01fa1cac03a81b907ba2a7c2128b3101562dc40f58a9480a301440d480af21fa073409b41a980a223e41e040af80a2025c0d485d90aa1014691e88d9207202643d590fd14720e441c9807506361a740f381c52bf6299c028962f0b6e262420c89ab01de02ba0f3d0fd03bf061c0c293f10bfd076e37c946307a5025e04c8097029506c68e3918705de0f4a0afc6a70d2a05ac97d8487028a05f41fa836f12fd00a601490fd230e021c17882eb24a247bc8ef8725000e099c3d5939905c209bc36e847d029d03ee92887cd00fa4e7413381cd07a603ec0f3935b224627dc40385e309c24aec0c5408184ce1eac23e808082ab47bc18d8737273a494413387ab0f9a176403e83d301f61b8c12280c9095612a40f3837b00620f9c0aa81b0812f) (q (ReplayFast.packedGroup 6 0x1ea4052c2c9031501e619c8eb11c46400c5c48faa806f003400a80210f2e00dc0318e8109423cf201bc021001a016c01d80150f9a111c2b7815720be094c14e8455180a1f143cb80ab006e01e42db8ced093e12840729505040a55cc15483d72ade0c941f0407980b600ec026833714fa51ac0c581e90e5e1ea40d9880519321874623405b893a1264026403b9f360452006c0150f9a00ec3e2800d0b6d00ee00a87cd20be301412980210f2e1dd4055803b009a12cc7008d53078e033411d86ef1ada2df402286e7137a3da47548d4c807700543e6905f04a600843cb878d0f06016c1e38cad239201e403482c5087a00ea03cd1c90b0e01a429b80a480b700543e6905f00421e343c181150052472404e805b0a6e33ac553405b802a008408a80290f2e1e0c21e803714fa00ee768833c806f008405583d2802b15b4089856d0bb6174c72890c9002a01a403e921d00762a1c0078a3d006e01e200ac56d0ba61f240208553002a1b8c4a5871523c61644364800f0b3e101c8d840158ada00543e483bc802b15b48648fb10156008402d80150ba6013200ac041002a032404e81772392040c2e985db01ce02f49af93450d7a3cbc78c82b701c618aa073c041002a0324881809d0ba605dc081903f2a6e4d7c1e9865f28c60ad415b810501c7244c0cf819a817b003c03c91e7017903262e9811480b715b401094350ba60b0a000c001004200a407184550ada1e0c3c69131001a2c342db805b0dc64b5c2b7815103de04540648aa7184e321c0cb8bec80b702ac0108c0520be016a000c02101c644c40069233161a16dc00082c3286a07ba071c00d2299016e10d83d2801b01042b680e70f8a0abc01487a9004202ac40087830f2e094c602855301c604f416b80ed01ca0b0c2a8818503be06ac250800d05c62ee48b7805b157e2ae4565854f042d016e5a4825b00b6405a072c96902e2259c072833f0a1a062a072cbb9070a44ea071c0e700521ea401080ab008215b440087c504a6154c07180e501de0f4c1eb82110b4d03be0778b5916622bcc511813f07462a5444d934a81df1b2464e8ad92752283a072cacb153a2aa452f854f0e35038e020856d01ce1f141578029004202ac129905f180a117c2a9813d05ae03b407180bb04362bd44cb86e307620392076c00f01961b242a79649120e232c4278b19193a2ac2073c911008215b412980ab008215b4602905f22620e7c22f80410f5200841de86e301ca032c5ac8b3115e62b2c339813f1446226444a86b104ae22f443083810282265c0b089750e0206143cb87830d7a0784066862f16c6534c60e40e5a2620abc0728b1915522b64b248907120622f4430808d0f5200843398a0f0d624d2c0ba8a7502c225d438081850f2e1e0c35e81e1019a18bc5908c1d0c762c9a072c6c922620abc3d4855309ea1d745678b95120e24144818ab1153a22f444b88610b26417400784070ce627e412b934b14be1e5c3c1862f157e0394185932901a103964fc86b106860d045dc916f03c22ae431d8c1c81571e6c055815d0ae6511c22193af0ada174c90a40ab8f3615b42e980410786003c055821881c7326c62c852881c31eb405082ac81bf1d24abd40db876e285a048c0bf01210346395873708c61622065c099209a02c604c8b59008250aa057c591001d0286020842481331f2407f808d8b26003a03bc5b50ede01da00dc9f114521fe4545400f801e2c2c04c8ad115461f1400d8b0880ef20ac50d406d83c65282007c00f16021f3455180770f5a2c244f2807d00d2282451f806d0ff22c14980822915ed01b600781131601003e55180770ebe1eb40368b0913ca01a451f87b1120a23240078007011a29bc1a3858d230a2bfc31c817306d2492a046caa30f622414464884d0ebe1d04046948b11a20d7c115863915ee12949d8406d8b7201b42c68afe81370f0c3cf4077812e219a036c25300da5744036876b154601dc3a48b030c7631bc51f9119208a16bc568824d074a21a203bc06d0ed62a8c05082870c7231bc51f911915a20e9447084070b5e4dc2036c07714de2bdc036809b160901b63b4806d0e921974050828680db2c04a72890500ee29bc55187a1160613d403640a18aa62c0403b8a6f0f42028458280af15ee16643ae94e509ea241444b90b9080e2a8c8f2806d160502beb18914c814301dc537809b15ee2c042c6904915fd026e3ad85e916021e84a7284f51206530c55140779546028431c87cd06e6060c03b8a3f0f620ebc483883b015e251c9248b030c762c143b4879f2bca0f2c04d40af9412234cab482070f162c1203bc7cd160249445688311074a2d5c4828903112e218403b8a0909c602bc09f8af6815f05849289045101101de9288ad116ae240c48283110ebe028431c837312d2060c3d092491606179c3a1863b00ee0cbc4728b0515ee2bfc279876923c255ec10985330b1502861b989690f9a2c0405789470142546458185e70e862a8c058925115a20e942c6859d138e2bfc0618af7097a41142d786e302e22522058caa30ebe28fc3d88c6f075e241c58291d9117a0b5c60e824303c200c4059828c815f1f345808aa3223e282436480a7147e4944568825716ae23b44828161112e202409f917e814f1d7c40140a1abce203c5518a3f18de2c12047c0fd032e3a1a040cedb1d22) (ReplayFast.packedGroup 6 0x411458c928b193a156414b4023800a2d6412986c9063e26944d48023208a2c62011d28b19ce327200fc00516b22ac43af82532196241c465837312d21b240c191d90dda18e48228b19000604cc00f812900de0b1a00fc00515622d644d289a9163204cc0948c9d0ab2399471f401b801a00560028b59012e2ac43af8069148e575c483883b04aa1ac416c8399077626ba000c9af000a2d64558875f001a1b240008a170d62005404b80692196291c48380a705b2095441d8639054a55a4103878b169d00560028b5915c204bc06d4001800a00041ad8a7b15620c345ac875f001a0ec48658905109a0d4c9458207163243845a7820d148e0bac1e1813880031afc00a80012466097400787270b222cd2000c00515c22d64558875f001a0ec4865890310c2241453d830d148e0ef439d927702c2000459a4015800a2d64558875f001a0ec48658905109a1afc53d830d00d200cc0148a47078e078c91f9499238202cc9f8934700ea00541068b4f0836479200ac3590242007a000c005001a29ec5ac87a1208a000458c878115b62d3a006c253135d001609687c90f8a006c00a80050f8216cc1908035000a16d400a800d00361f243e085b30f8a0c8401d90f100460014006801b0f921f042d987c50642149c0494023802a006c006800500461f243e085b30f8a0c8401d84a12a8626bc1418191006d00ee01a803b0a4e3a4201dc197006f149c79540358a4e3fb2002c00d002a001401a83b9241601241ea819f03323a2a01ac00d002a00146b681930f921f1400d95f50b8226ba002c005001a521c8788184800b1b7c3e4801b001a0054011876f244e00d447c8005006e461c043807f021257040da93aa806f0034011801500361dbc15d8035a56e35b42a5819309fe547200dc0e9001b006c3e0801b002a1f143dc85b5226216cc19081c500461e9c01a813107a23eec1e78fd5046e3fb40e6800d01023a44250809d02f605e49c6834d1ff62a9c32f82930dce1d3c03381c700a100d60e6852680370f2400a801b02f22b040e280350261006e1e787c500360734011945f226244a415b85f104f6237200dc015006a1fcc1e7944b0e560d0c0bc83c9158100560118015003600dc89887c50f92512c01d87f30e561ca48d485f1079e0d0c0bc83c9008b09ec2dd403b808a006c01b8015077200ec09b82b08077006c01b8015289644c43e287c9008a0ee402a95f50075015600d803722621f143e487e9135d011600d92170e524e0c01b80152896006c3e487c52262008c2f8803f84f60a6a01dc27b07e100de00d80150ede482c03b87c5002a006c3b7920b00460c843e487f328be0e3c1e183c712d201ec01b88f9299500de4b492a50a920d0c20a803707fe547424e8cac806f047417484b880371f243e289af0b66008c00bc58d1295005600a801701321e9c22c86df0b66056200bc015002e006c3d6802301961f2457092330f8a079200dc58d0f8a008c4a54017802a005c05d8098802f026400a801721ea098c011803513f9005e1e3945e802b008c00a87c50b72005c011810b244e517c1c7839f069e2bd4320801b0bde03d201ac76f0b6a1fca00bc03500460dac01d87c50216156c01b8099290e4cf408480168077008c00a403780460054011836b2262166c01b8af5025240da01bc02306d644c401a828915ea00dc094803b079a39dc4ff8273007e091c72d403f80460dac2cd80350f5a032c89887a71d5a0f343de8455094239dc102827305f900ee09483a307863a6201bc02306d644c43e287c9021604bc01b859b02520e8c4ea403787ca2994468835f11de319c632810e806b008c1b59131039a04bc3e283cf006a042c532855b25361ce457a403580460734097836b22621f141e4810b0ab64a6c8e18af4802f008c3e4812f22621dd400b82c3006a0614250948700ad00d613d8092802f44c404c80230f4e1f041dc83c30f7e2bd400b869b0266521c627828f0301005e3ba80f10a120d7c15b40158f9204ba006cfed1d2206b46d04003a43a00543e6905f180a094c3e280210f2e1dd4055800d053a111c2b7813502ae000c01b80350076016c892803f0b6e33b424f84a10afe55cc0d2806303e208ec0228d3b1c9210ac02a9171019e034c66180170906039459c40559416096a022c23b034a26f41eb403f80b644943ba8045078a00fc7278f451e723d44215834d14ad011601d804d2bea48cc04e84a3161a1ea449b8265108a062a01ac0370f8a1f3401087970eea0f1c03290a700f2015402286ef1ada041c77a8035137a0db469d885901a61f9c218818b09020d9a02ac185078e025201bc021182a00dc03281851c0257d4a8280a4806f015404f84a11e45000e00a87cd001a111c2b7815720be094c14e8c05004202ac001803700aa027c250808e806f1f143e6802100ca0614a3e95f52466062c164872f036631aa001c0150f9a0034223856f02ae04d482f8253053a30143e280210f2e1dd40558037078e0614032807900060256afa923303160b14164872f0366315c6238bcd17da2e2463b40038476119c02286ef1b46041c01a80dd06da215489f87ff012a045c0ce800309023db4218836680cb00840c282530f8a1f343cb85b719da127c2bf891102da05c4a82818b03e20194a6e884480f306141e38d532bea0b149198079161a)))) (q (q (ReplayFast.packedGroup 6 0x21444b180152896020473b402d80f2002e028800b005a2bbc1d5807b010a0174041890314b2218402081690be600f454940858b460102041c07b246600b402783f6808301045a0407b801600b457786c91442095c0278b4102d25762027c04100a100b6028800b005a0eac0278041276e240c4a59149065d013e01680c5009e00f44fc402d809e002c02881cd13fe00b402080f300f6003a016c051001600b42a79617120a23244268a65153a258ca45930b15b1013e005854f009d00b62d1802c809f002c9db890512062324430804f01060adc9a5948b1539020e02793b712062184482884d001618e432082b70c024d2c54e89630105013e39f93b7120a2324358800b009e0d6c1ae956129b218e43008083a5121c52027d3b7120e232c0058051009e003c04180850c92217c57240858e7e4edc48288c9001601440e6853120f2154c81a8714810725a40c181cd0d7a020c31c9053097a070c946834127322452041c6bd0306259c30980b5251a07e4054818a809f014400585910082252a009ca77062e2b7a005c05100d2025c488807d077e4edc48389051196225c0058aaf148a28544bd88b7167a18e494480a10d662c42005c09700fa01a41df93b7120a225c48388c700a2168c2c8800f001627844fc86b32c32283c5f38a1c80170144034809700fa0efc0088591001e168c9db8903114e24143a986c9001624cc519804f0e7e13dc2d188c9109a1d4c3d0835f0e322c8c9d8948b252e049c34285eb0bda08bc00981670af5013e0088069039a28a41898195063a292c1e18993014a070c0fc80a880171cfc35893b7120a232448388cb107620d43a983c70d921e8402881cd0b72020c12a881f05b20a9c45b88d31112221c02783c301aa030432889bf00162074414913f015a581c235827c81071ac416c82a7116e013c06a8c8080f7164456f406b801a027404f404b8056003c2c9800d00961f3410c404b8056003c2c98041001900b60208ade805700f491989ad00ce02ec0158a71010a022401e89ad26be0bec30f81f7047a00b408f818b00960624768859521ea098c0bb81bd173209243608bfd091e4eb43199551097a0034919814d011e0afc824807b230201aa03dc08f00c601ec7d0406b8d921ed43c489050f4233241f7830d067500b636080bb17fa00b4247402b817601ac0158083010e062c0818186810f1b0405d81c907a2022c5fe83fb091d020e0e28082805701ac01580bb007a040410083d10c3e020e08c818a80d702ec03583d1030e062c17f800726be00f44d686c10a5242d408f85bf006a021c0288083060e4124314957b01d60fe4305847f1181020e36080bb08ae0a54946808280d71b0405d803d17fa012c45f8100807b00f40358fe30132187c08d81f501ad01ae01e87cd00fa01ac10c800e807b01ac01e914d019b02ec360825f0132047408d861f132a07d4028833081331b0405d9057031607140e483d1011655445fe8386807b01ac1b9801b229a02ec360803d0132197c0c4409986e6251c4b48a3500361b0405d85ad091e2f440c1811d0c3e1b4419a81f521ea022c35281c90bea061c3b5809880d70104067806b126e16bc067806b019a01fc068816d01a6480451a84db20ae071404540d3811a0032068c0cf001a062405d808c819f0334006811b2092117c2b6807f012a0a84ac1850114d60232066d049019a0034001809503560232066c06b126e03342d7803506e6413c1ba81c5039255c439580d113d61f5c07b40cd80d624dc2d78002800b001465b40a1800a0282064c005029502f600283a8815f001406c40ab800a06ba053c00507410296002810c813f00143d9409d800a074a04cc00504390256002818e81270014493408f800a0b7a040c00505e501fe00289a280f70014a694079800a478a03bc005132d01d600289dc80e700145b1406f800a2762033c0050779019600285b680c70014565405f800a2dc202dc00514b901660028b3080af00145794055800a2daa024c005144500ee0028b44802b001454a400d801a01245708015142e00a41e3803b21ee02ba028c00505710066002801880770014024803b00022cdc56e809700d22ab4521800d270a241c463948d166600cc028877100310146002803b00922b745568001001a01a45218b37012e4e1448388c7291a2ccc0288029078e43dc0398a1080a300ec8a6404980762cd400284f700021d0c558831106fa00ec8c585e716b20e0c3af88e510c622a40ec81692ab500ee00289af04a6412401d800116b22c6402f8ab08077244457040198006006201bd1a10e9215a402c860b013500d60028018804707cc18a8d72803f47943c081430005006e1b981fb2492468419f8669023a022c3688c7e800300145ac8b4b0002006c48c92492bce26bc49c86391562291c6378b4e8037285c0028b5915621d7c00d838324ba2d5412990cb120a225c4268ae104ae1b244768161120e05a40b28163166a007c822800500022d541b9896916b2094c3648ab106221d7c18f89a513522c6400180e1026604a4887928b193a156427a878117be08b41b6852b169e560442983d904161f4a00fc001000a0f1c00d8ae116b2095c558925d16aa094c36488ed02d22cd43af8383219624144268907119605843588311063e26944d483c9003e0b6c16e80230dd2) (q (ReplayFast.packedGroup 6 0x25a4011834100621cc405140118012032c03986bd0016149400880150f9a008c387800d031a163401d89370b5e0062008c00901960014919831f002207f4020800d0012032c03986bd0b1a221401d4011800a002c3e6800900e6032c005866b0e9207b4919831f23961af4006858d007622ec1344005801201cc00080cb0d7a002c29280570e92016c002818d234219ac38783a7009201dc312801500c2239a002c0090002002c00283730192004405e807728ed00161e980670003002c00480730e9201d403787750f5601a404b806300b6001418f87cd06e6006c0008023062600a402480bd11f6007c1e3825500660154367820d0c8619147c2801d1df9001600283c70051003e08f8912800b00b4004806900b6018c00587cd001a00f405e86bf247e268413089ad03c654d4a4c80b3016e003c49c9039072a0894260805507861cacab8820d06f200dc0028fa4807b002c3e6800d005a002400a806900b6018c3a4802900660f0c3c08055041a00f48628bab2c364d741ca8b972af6025201ecefd0b923e2a016c00900d2002c3a487cd005a02f403487ab0a7a00a4019803d27e214a201ec7ab18a21bbc0b98389014d00b600587830f9a468435f923f134252640f180b3016e000c01b82148057412400c401380161f343ea94a100060252004c02b0012013c0098b11000600f402e8c0112121f6c2ce8555009500ae004804f002228543588013007a16e40328b11133a2664001805d1802241444b89071196014401e84c5098e1d742ce86c900161dd42aa813f21de3f9c0928aa5216500460168010801300240158047001d012e2dc85cf037a00d2023c0090026000c01e805d1802241c465805100164d3431c95712bfa012a004c009001e00b62c9803c8013002c009800300a2002431c93312ae200f42dc845f0f52017460089091022167448891f520a205b404a8171005a413c24f849924f2014cab780470409014e01e859d0d922ad41f083171bd5011e3a485388013002c009803d0b72000c22f87a900ba30044848811120e232c028859d269a003c0049571266247d4828816d012a05c4827802d097a127c06186ab232e183c3a4853918c255ba016c16100e206f40bd8091036d002601e805d1802241c465934d001e244400580130006240c43088c70b3a013c364802d01861bac02988b705b601c40e281c90cc2011c593800915b1011e01e805d0026000c600890711964d34007859d005a030c038845f0a7e1b243758053098a131c0288555008e0f2474c4047808e04a403640718b7200d2036c2db00161dd41e48fed1fba09dc8b88d1702fe3852029c03d098a131c009800300ba3004482889700a216740058775141e248448e875d0aaa04fc8778125234e3f741e48954805b004c001803d0b72002c8cb85250cd6063401a4013802657b4009803d0b72013c0168a1500da26b41cb402d802601a40278a45155e00f402e8c01120e232c41d88b70bbe1a1a009c00b007a0174600890310c2241c41d8051009e1b2403d80812092004c33e86ad0d62020c59d8a1514ee14948d09233017646ac0c68a4502c2060485a805305ae00b2029d2a3017e014c62840138102412401e805d1802241c4658051009e1b2403884bd010a1bac16b80890026285491980bb0d8243d404395af12da2e6412f8263167a25a45bd401381121b2401e805d1802241c46580850dd601c425e80812092119c03d851d1206218446380510b3a013c0058271002622dc16d8a4500122cf432e8ebf082e198c79780c706e1002612b88e111d6233c1ec945d10f62204229882d001205940ba820e81131b2401e805d1802241c042807101024124233807b0a3a013c9448b3d0bd223840438a1504ae56041ec945d10f6114c557816511d9021e9198a4518de2aba042c03d00e212f4040904900a2013c364800b0c724a2459e863b167655bc042802b142902162ce801312d2070a038c04f010241244ce899900f600f402e8c0112121f6c4818861120a213448388cb00a21674364800b0eea1bb406182390c724a2459e875b00e2190c59d80df0aa6173c0df81c100561f8c50a885b062e095c557836d062249fc1aa40838d621ab433e800b0ed6060c0418a1500362cea041d32526561e72040c03d0b720e5a03dc04f20922b7a028c05100bb025c2a7405180160dcc1ad803d009e3004482884d00ba14740288a7707c60c34557405d80ba01440058373007a167402786c9142a004c02fc3c300510176027805d00a22aba02ec03d18022414426800b06e60d6c027875f00ba11949199201148a29dc58893b1040e08348708b3c80bb1d7c01e8c01120a213448388cb00160ddc1b9835b009e1b2400784c1269a213c31c82d700a229dc58893b10ed64a241038b3d00e2083459d8a450e9228ac09c856901350146140800a807b00f4005404f8016163401e40418f9a002a01ec7cd001900b603383d2802300ac007400b8016004403480788023002c02f805100b600440508063019200b403e8049045225ec02a4011801601442dc801126be02c2008c00b009e00ec02d805f009202f4016809700c625ec02a8011113208a402c808113610046005805f005a025c031897b00aa1d640288011078e20ec46588d3116e081c31c82290db6000c02c80ab0c6613e4203852b113a) (ReplayFast.packedGroup 4 0x460088001000a094c035401180020f3c002825326ea00fa001c05d0005002e0008253019900168248003001a00142c68aae800b0004129801300fa01a4006859d00ba004448288c9120e1d7c0028b41148a28544b98bf50c722a7c0058347268e0b3c1558b3c80270004129801700190046001928300064a44563400b80be264a004c0010446565c0bd89708007000c004800d00f224442c6803a80130004089400384a60006004800300ae00043a1800b0f9a003400d80590bce271c03140038012006c02c801100161f34006855506e625a40348013005204cc05e80030156436a008c009002200ec488800900ae00640248015003a218c9a583a300c50076004801500360164000805709ea1d142f3874b00c50066004801500ae0c3c3d280110076032c00087450036016435685f7001652b49009233017606ac1f493ad0882016c0b08401074e4304017886510c64b0c45e8adb0d3a17ec02a86392ae50046004809300030024000804f007500162c6800c8003002c3e6800107a200aa000c0090002032c0398011003200543a38057061e001491980770016536c02a85e90d7a012412b87a5003601643b08adb0222218c01d91fd0dc605844b8401b80120104006858d209200ea00cc00b001201cc06586bd00221d249cc800506e6))) (q (ReplayFast.packedGroup 3 0xc1e780050029000e00080050022019422f802904a6001c1e981c500420adc0018095144d000e008800f002e004c00189128013000411f8253015e0022009c001047e001c9d081a100720b2c1bf84a10521003e000800707a6004c0008029011e005c0028253000e0f4c010929b038a004411f8ced056e006444995fb043e009c0128203001d0066000800504a609ec31f401780020afc069401593ae00d2008c029000200141298007001a00441e9929b0042005404f8044802b0004003801107a60004009c17b001a0b040464011800200141298007079e004c00882d3216205740e780430fda0caa009d3750099) (q (ReplayFast.packedGroup 1 0x94c002807e8007000c0088005001a0194676808d000200a412980070446002c0578327053e565c884928d017211141b783d3001211da001c00104a6) (ReplayFast.packedGroup 0 0x2044c00080030792)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36420 : (runProg 6 (evenMask 217) (s36420,get4 s36420 0) p36420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h62 h64 h78 h91 h94 h96 h103 h106 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36420 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3415,(R Z7761 u94 94),(R u1 Z8 1)⟩,⟨Z914,Z5114,Z914,Z914⟩,⟨(R Z1762 u106 106),Z6266,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2585,Z7123,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z169 68),Z3649,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,Z5405,Z1105,Z1105⟩,⟨Z1963,Z6582,Z1963,Z1963⟩,⟨(R u53 Z2728 53),Z7240,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1223 96),(R (R Z5691 u62 62) u126 126),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2126 121),Z6823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2899 128),Z7414,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4492,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1469,Z5978,Z1469,Z1469⟩,⟨Z2336,Z6954,Z2336,Z2336⟩,⟨(R u128 Z3083 128),Z7558,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,Z7821,(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R (R Z5190 u62 62) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1815,Z6326,Z1815,Z1815⟩,⟨Z2635,Z7165,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3727,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,(R Z5451 u91 91),Z1137,Z1137⟩,⟨(R u103 Z2012 103),Z6666,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2748 117),Z7267,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z493,(R (R Z4183 u62 62) u126 126),Z493,Z493⟩,⟨Z1289,(R (R Z5805 u62 62) u126 126),Z1289,Z1289⟩,⟨Z2196,Z6860,Z2196,Z2196⟩,⟨(R u121 Z2932 121),Z7439,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4652,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1564,Z6058,Z1564,Z1564⟩,⟨(R u15 Z2414 15),(R Z6996 u94 94),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7603,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3547,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5283 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),Z6418,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,Z7191,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z295 15),Z3784,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1167,(R Z5502 u91 91),Z1167,Z1167⟩,⟨Z2044,Z6745,Z2044,Z2044⟩,⟨(R u117 Z2789 117),Z7302,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4256 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1336 u94 94),(R (R Z5835 u62 62) u126 126),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2232,Z6905,Z2232,Z2232⟩,⟨(R u57 Z2950 57),Z7465,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4702 u62 62) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u96 Z1638 96),Z6134,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2459,Z7044,Z2459,Z2459⟩,⟨(R u128 Z3247 128),Z7655,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3591,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z5326 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6506,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2700,(R Z7217 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z353 4),Z3833,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1204 u32 32),(R (R Z5570 u62 62) u126 126),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u103 Z2064 103),Z6790,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2847 117),Z7364,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z599,(R (R (R Z4361 u62 62) u91 91) u126 126),Z599,Z599⟩,⟨Z1404,(R (R Z5860 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u42 Z2258 42),Z6927,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3013 57),(R Z7512 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z864,(R (R Z5071 u62 62) u126 126),Z864,Z864⟩,⟨(R u65 Z1698 65),Z6202,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2500 128),Z7083,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3351,Z7703,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3424,Z7777,(R u1 Z13 1)⟩,⟨Z922,(R (R Z5136 u62 62) u126 126),Z922,Z922⟩,⟨(R Z1787 u39 39),Z6286,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2601,(R Z7129 u94 94),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z173 68),Z3691,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1118,Z5409,Z1118,Z1118⟩,⟨(R Z1972 u110 110),Z6594,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2735 53),Z7246,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3885,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1231,(R (R Z5705 u62 62) u126 126),Z1231,Z1231⟩,⟨(R u42 Z2138 42),Z6830,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u128 Z2903 128),Z7423,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z4506 u62 62) u126 126),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1485,Z5998,Z1485,Z1485⟩,⟨(R Z2346 u110 110),Z6964,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3088,Z7569,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,Z7835,(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R Z5206 u62 62) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z6342,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,Z7176,Z2649,Z2649⟩⟩,⟨⟨Z228,Z3737,Z228,Z228⟩,⟨Z1154,(R (R (R Z5479 u62 62) u91 91) u126 126),Z1154,Z1154⟩,⟨(R u103 Z2018 103),Z6702,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2752 117),Z7280,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4188,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1301,Z5811,Z1301,Z1301⟩,⟨Z2212,Z6875,Z2212,Z2212⟩,⟨(R u121 Z2937 121),(R Z7447 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4667 u62 62) u126 126),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1568,Z6078,Z1568,Z1568⟩,⟨(R u103 Z2429 103),Z7003,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7624,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3572,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z5297,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z6442,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z7195,Z2677,Z2677⟩⟩,⟨⟨(R u103 Z323 103),Z3799,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1175,(R Z5507 u91 91),Z1175,Z1175⟩,⟨(R Z2051 u39 39),Z6753,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u53 Z2808 53),Z7320,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4295,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1340 u94 94),Z5839,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2237,Z6909,Z2237,Z2237⟩,⟨(R u121 Z2974 121),Z7476,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4714 u62 62) u126 126),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z6150,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u46 Z2467 46),Z7050,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7668,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3596,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),Z5355,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u46 Z1926 46),Z6522,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2706,Z7224,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z367 68),Z3840,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1209,(R (R Z5579 u62 62) u126 126),Z1209,Z1209⟩,⟨Z2068,Z6797,Z2068,Z2068⟩,⟨(R Z2880 u64 64),Z7380,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4366 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1418,Z5867,Z1418,Z1418⟩,⟨Z2276,Z6934,Z2276,Z2276⟩,⟨(R u121 Z3027 121),Z7520,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z888,Z5079,Z888,Z888⟩,⟨Z1712,Z6214,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7087,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z7725,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3465,Z7785,(R u1 Z17 1)⟩,⟨Z940,Z5165,Z940,Z940⟩,⟨(R Z1791 u39 39),Z6302,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2607,(R Z7135 u94 94),Z2607,Z2607⟩⟩,⟨⟨(R u1 Z180 1),Z3713,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1125,(R (R Z5413 u62 62) u126 126),Z1125,Z1125⟩,⟨(R Z1976 u110 110),Z6618,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2739 117),(R Z7252 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4143,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R Z5794 u62 62) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6843 u94 94),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u57 Z2918 57),Z7427,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4608,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1496 u94 94),Z6022,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u46 (R u42 Z2353 42) 46),Z6977,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨Z3092,(R Z7578 u94 94),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z5219 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),Z6370,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,Z7180,Z2661,Z2661⟩⟩,⟨⟨(R Z254 u14 14),Z3758,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1158,(R (R (R Z5492 u62 62) u91 91) u126 126),Z1158,Z1158⟩,⟨(R u103 Z2024 103),Z6719,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2757 53),Z7290,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4228,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1316,(R (R Z5816 u62 62) u126 126),Z1316,Z1316⟩,⟨Z2219,Z6892,Z2219,Z2219⟩,⟨(R u121 Z2941 121),Z7453,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4674,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u15 Z1572 15),Z6102,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2439,Z7011,Z2439,Z2439⟩,⟨(R Z3233 u64 64),Z7641,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3579,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,(R (R Z5305 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u53 Z1879 53),Z6470,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2683,Z7200,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z339 4),Z3806,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1179,(R (R Z5530 u62 62) u126 126),Z1179,Z1179⟩,⟨(R Z2055 u39 39),Z6759,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2821 53),Z7340,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4308 u62 62) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1358,(R (R Z5848 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2241,Z6914,Z2241,Z2241⟩,⟨Z2999,Z7486,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4722 u62 62) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z6170,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2485,Z7071,Z2485,Z2485⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z7688 u94 94),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3632,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,Z5384,Z1076,Z1076⟩,⟨Z1937,(R Z6538 u94 94),Z1937,Z1937⟩,⟨Z2715,Z7230,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z378 68),Z3859,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1213 96),Z5585,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2082,Z6801,Z2082,Z2082⟩,⟨(R Z2885 u64 64),Z7399,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4408,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1432 96),(R (R Z5872 u62 62) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2291 u106 106),Z6938,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3039 121),(R Z7528 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z897,(R (R Z5086 u62 62) u126 126),Z897,Z897⟩,⟨(R u42 Z1729 42),Z6234,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7104,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R Z7739 u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z7805,(R u65 Z22 65)⟩,⟨Z950,(R (R Z5181 u62 62) u126 126),Z950,Z950⟩,⟨(R u103 Z1802 103),Z6314,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2611,Z7145,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z207 65),Z3721,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R Z5422 u91 91),Z1129,Z1129⟩,⟨(R u103 Z2008 103),Z6644,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2743 117),Z7260,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z467 78),Z4175,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1279 121),(R (R Z5800 u62 62) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6853,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u57 Z2927 57),Z7432,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4641 u62 62) u126 126),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1505,Z6042,Z1505,Z1505⟩,⟨Z2407,Z6986,Z2407,Z2407⟩,⟨(R u128 Z3096 128),(R Z7592 u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3539,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),Z5231,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z6402,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z7186,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z269 78),Z3776,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1163,(R (R (R Z5497 u62 62) u91 91) u126 126),Z1163,Z1163⟩,⟨(R u103 Z2028 103),Z6728,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2782 117),(R Z7297 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4250,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1329,Z5823,Z1329,Z1329⟩,⟨Z2223,Z6901,Z2223,Z2223⟩,⟨(R u121 Z2945 121),Z7458,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4686 u62 62) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1588 96),Z6118,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2454,Z7034,Z2454,Z2454⟩,⟨(R u128 Z3243 128),(R Z7646 u94 94),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3585,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1033 53),(R (R Z5310 u62 62) u126 126),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1905 117),Z6486,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2691,Z7209,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z346 4),Z3828,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1186,(R (R Z5557 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2059 103),Z6784,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2843 117),(R Z7356 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4312,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1367,(R (R Z5852 u62 62) u126 126),Z1367,Z1367⟩,⟨(R u42 Z2246 42),Z6920,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u57 Z3003 57),Z7503,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4729 u62 62) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z6186,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 Z2490 128),Z7076,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3331,(R Z7695 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3642,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1093,Z5397,Z1093,Z1093⟩,⟨Z1951,(R Z6562 u94 94),Z1951,Z1951⟩,⟨(R u53 Z2721 53),Z7235,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1218,Z5681,Z1218,Z1218⟩,⟨(R u57 Z2095 57),Z6813,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2895,Z7405,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z679 78),Z4480,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1439 96),Z5962,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2295,Z6944,Z2295,Z2295⟩,⟨(R Z3073 u64 64),Z7534,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z905,(R (R (R Z5100 u62 62) u91 91) u126 126),Z905,Z905⟩,⟨Z1744,Z6250,Z1744,Z1744⟩,⟨Z2576,Z7115,Z2576,Z2576⟩,⟨Z3382,(R Z7751 u94 94),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R Z7766 u94 94),(R u1 Z9 1)⟩,⟨Z915,Z5129,Z915,Z915⟩,⟨(R Z1763 u106 106),Z6270,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2598,Z7125,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z170 68),Z3651,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1108,(R (R Z5406 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1966,Z6589,Z1966,Z1966⟩,⟨(R u53 Z2729 53),Z7242,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3882,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R (R Z5696 u62 62) u126 126),Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z6824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2900 128),Z7417,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4496,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1471,Z5982,Z1471,Z1471⟩,⟨(R Z2342 u110 110),Z6956,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u128 Z3084 128),Z7564,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,Z7824,(R u65 Z27 65)⟩,⟨(R Z968 u91 91),(R (R Z5192 u62 62) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1818,Z6330,Z1818,Z1818⟩,⟨Z2639,Z7170,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3729,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1146,Z1146⟩,⟨(R u103 Z2013 103),Z6678,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2749 117),Z7269,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4184 u62 62) u126 126),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1294,Z5807,Z1294,Z1294⟩,⟨Z2198,Z6861,Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z7441,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4656,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1565 15),(R Z6062 u94 94),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u15 Z2417 15),(R Z6998 u94 94),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7615,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨Z88,Z3548,Z88,Z88⟩,⟨(R u68 Z1006 68),Z5285,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z6426,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2672,(R Z7192 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R Z304 u39 39),Z3786,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1169,(R (R (R Z5504 u62 62) u91 91) u126 126),Z1169,Z1169⟩,⟨Z2046,Z6749,Z2046,Z2046⟩,⟨(R Z2805 u126 126),Z7304,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u4 Z561 4),Z4277,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1337 u94 94),Z5836,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2233,Z6906,Z2233,Z2233⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7466,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4704 u62 62) u126 126),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6138,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2461,Z7045,Z2461,Z2461⟩,⟨Z3263,Z7657,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3593,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),Z5336,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),Z6510,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2701,Z7218,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z361 68),Z3835,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1205,Z5571,Z1205,Z1205⟩,⟨(R u103 Z2065 103),Z6791,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7365,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u15 Z611 15),(R (R (R Z4362 u62 62) u91 91) u126 126),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1409,(R (R Z5862 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2267,Z6929,Z2267,Z2267⟩,⟨(R u57 Z3014 57),Z7513,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z882,Z5072,Z882,Z882⟩,⟨(R u65 Z1700 65),Z6206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2502 u110 110),Z7084,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3352,Z7707,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3427,Z7779,(R u1 Z14 1)⟩,⟨Z932,Z5158,Z932,Z932⟩,⟨(R Z1788 u39 39),Z6294,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2602,(R Z7131 u94 94),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z174 68),Z3692,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1121,(R (R Z5410 u62 62) u126 126),Z1121,Z1121⟩,⟨Z1973,Z6602,Z1973,Z1973⟩,⟨(R u53 Z2736 53),(R Z7248 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3886,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5707 u62 62) u126 126),Z1235,Z1235⟩,⟨(R u42 Z2140 42),Z6831,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2904,(R Z7424 u94 94),Z2904,Z2904⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z4508 u62 62) u126 126),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1487,Z6002,Z1487,Z1487⟩,⟨Z2347,(R Z6972 u94 94),Z2347,Z2347⟩,⟨(R u128 Z3089 128),Z7573,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,Z7846,(R u65 Z31 65)⟩,⟨(R u4 Z976 4),Z5207,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z6350,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2658,Z7177,Z2658,Z2658⟩⟩,⟨⟨(R Z249 u14 14),Z3739,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1155,(R Z5480 u91 91),Z1155,Z1155⟩,⟨(R u103 Z2021 103),Z6714,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2753,Z7281,Z2753,Z2753⟩⟩,⟨⟨Z517,(R Z4195 u91 91),Z517,Z517⟩,⟨Z1302,(R (R Z5812 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2215,Z6884,Z2215,Z2215⟩,⟨(R u121 Z2938 121),(R Z7448 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4668 u62 62) u126 126),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u15 Z1569 15),Z6082,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u103 Z2432 103),Z7004,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7630,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3574,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5301 u62 62) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),(R Z6454 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,Z7196,Z2678,Z2678⟩⟩,⟨⟨(R Z328 u79 79),Z3800,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1176,(R (R (R Z5508 u62 62) u91 91) u126 126),Z1176,Z1176⟩,⟨(R Z2052 u39 39),Z6755,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2810 53),Z7323,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4296,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1346,(R (R Z5841 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2238,Z6910,Z2238,Z2238⟩,⟨(R u121 Z2976 121),Z7477,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4716 u62 62) u126 126),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 Z1649 96),Z6158,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u46 Z2469 46),Z7065,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7673,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3601,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z5357,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z6524,Z1931,Z1931⟩,⟨Z2707,Z7227,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z371 68),Z3841,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1210 96),(R (R Z5582 u62 62) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2070,Z6798,Z2070,Z2070⟩,⟨(R Z2881 u64 64),Z7385,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4367 u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1419 u32 32),(R (R Z5868 u62 62) u126 126),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2278,Z6935,Z2278,Z2278⟩,⟨(R u121 Z3028 121),(R Z7522 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z890,Z5080,Z890,Z890⟩,⟨Z1715,Z6222,Z1715,Z1715⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7089,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,(R Z7735 u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,Z7788,(R u1 Z18 1)⟩,⟨Z941,Z5169,Z941,Z941⟩,⟨(R u103 Z1792 103),Z6306,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2608,Z7137,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z186 1),Z3716,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1126 u94 94),(R (R Z5415 u62 62) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2004 103),Z6622,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2740 117),(R Z7254 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z436,Z4153,Z436,Z436⟩,⟨(R u121 Z1268 121),Z5795,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 (R u42 Z2148 42) 46),(R Z6845 u94 94),(R u46 (R u42 Z2148 42) 46),(R u46 (R u42 Z2148 42) 46)⟩,⟨(R u57 Z2920 57),Z7428,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4614 u62 62) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1497 u94 94),Z6030,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6979,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨Z3093,Z7582,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5220 u62 62) u91 91) u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),Z6378,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2662,Z7182,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z262 78),Z3762,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1160,(R Z5493 u91 91),Z1160,Z1160⟩,⟨(R u103 Z2025 103),(R Z6721 u94 94),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2759 53),Z7294,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4245 u62 62) u126 126),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1317,Z5818,Z1317,Z1317⟩,⟨Z2220,Z6893,Z2220,Z2220⟩,⟨(R u121 Z2942 121),Z7454,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4676,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u15 Z1573 15),Z6106,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u103 Z2441 103),Z7013,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3234 u64 64),(R Z7643 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3581,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,Z5306,Z1023,Z1023⟩,⟨(R Z1893 u39 39),Z6474,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2684,Z7204,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z340 4),Z3823,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1180,Z5551,Z1180,Z1180⟩,⟨Z2056,Z6761,Z2056,Z2056⟩,⟨(R u117 Z2833 117),Z7344,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4309,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1363,Z5849,Z1363,Z1363⟩,⟨Z2242,Z6915,Z2242,Z2242⟩,⟨(R u57 Z3000 57),Z7499,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4723 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6174,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u128 Z2486 128),(R Z7072 u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3317,(R Z7691 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3633,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1087,Z5387,Z1087,Z1087⟩,⟨(R u46 Z1939 46),(R Z6542 u94 94),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2716,Z7231,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z379 68),Z3860,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1215,(R (R Z5586 u62 62) u126 126),Z1215,Z1215⟩,⟨Z2083,Z6803,Z2083,Z2083⟩,⟨Z2891,Z7400,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4414 u62 62) u126 126),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1433 96),Z5923,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2292 u106 106),Z6940,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3050 u91 91),(R Z7529 u94 94),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z899,Z5087,Z899,Z899⟩,⟨Z1735,Z6238,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7107,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R Z7743 u94 94),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7809,(R u65 Z23 65)⟩,⟨Z956,Z5183,Z956,Z956⟩,⟨(R u103 Z1803 103),Z6316,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2613,Z7150,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3722,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1130,(R Z5424 u91 91),Z1130,Z1130⟩,⟨(R u103 Z2009 103),Z6646,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2744 117),Z7262,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4179,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1280 121),Z5801,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2160 42),Z6854,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2929 57),(R Z7434 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4642 u62 62) u126 126),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6046,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u15 Z2408 15),Z6987,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 Z3097 128),Z7599,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3540,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5233 u62 62) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),Z6406,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z7188,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z274 78),Z3778,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1164,(R Z5498 u91 91),Z1164,Z1164⟩,⟨(R u103 Z2029 103),Z6736,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2783 117),Z7298,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4251,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1330,(R (R Z5826 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2224,Z6902,Z2224,Z2224⟩,⟨Z2946,Z7459,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4688 u62 62) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1594,Z6126,Z1594,Z1594⟩,⟨(R u46 Z2455 46),Z7038,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R u128 Z3244 128),(R Z7647 u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3586,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1038 53),Z5311,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),(R Z6494 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2693,Z7210,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z347 4),Z3829,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1195,Z5558,Z1195,Z1195⟩,⟨(R u103 Z2060 103),Z6785,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7357 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4315 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1394,Z5854,Z1394,Z1394⟩,⟨Z2248,Z6923,Z2248,Z2248⟩,⟨(R u57 Z3010 57),Z7507,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4730 u62 62) u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),Z6190,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2497 128),Z7077,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3337,Z7699,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3644,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,(R (R Z5401 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1954,Z6570,Z1954,Z1954⟩,⟨(R u53 Z2724 53),Z7236,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1219 96),Z5682,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2121 121),(R Z6819 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2896 128),Z7408,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u78 Z680 78),Z4486,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1444 u91 91),Z5966,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2321,Z6947,Z2321,Z2321⟩,⟨(R Z3074 u64 64),Z7536,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z908,(R Z5101 u91 91),Z908,Z908⟩,⟨Z1750,(R Z6254 u94 94),Z1750,Z1750⟩,⟨Z2581,Z7119,Z2581,Z2581⟩,⟨Z3384,(R Z7754 u94 94),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3418,Z7771,(R u1 Z10 1)⟩,⟨Z916,Z5131,Z916,Z916⟩,⟨(R Z1764 u106 106),Z6274,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2599,Z7126,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z171 68),Z3663,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,Z5407,Z1114,Z1114⟩,⟨Z1969,Z6590,Z1969,Z1969⟩,⟨(R u53 Z2731 53),Z7243,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3883,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1226 96),(R (R Z5700 u62 62) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2131 u106 106),Z6826,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2901,Z7418,Z2901,Z2901⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4499,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1472,(R Z5990 u94 94),Z1472,Z1472⟩,⟨(R Z2344 u110 110),(R Z6961 u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u128 Z3085 128),Z7567,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,Z7825,(R u65 Z28 65)⟩,⟨(R Z969 u91 91),(R Z5193 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1822 4),Z6338,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2647,Z7173,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z219 65),Z3732,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R Z5473 u91 91),Z1151,Z1151⟩,⟨(R u103 Z2014 103),Z6680,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2750 117),Z7273,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4186,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1299,Z5808,Z1299,Z1299⟩,⟨Z2207,Z6869,Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z7442,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4665 u62 62) u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1566,Z6070,Z1566,Z1566⟩,⟨(R u15 Z2420 15),Z7001,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7618,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3550,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5290 u62 62) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z6430,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2673,Z7193,Z2673,Z2673⟩⟩,⟨⟨Z310,Z3787,Z310,Z310⟩,⟨Z1172,(R Z5505 u91 91),Z1172,Z1172⟩,⟨Z2047,Z6750,Z2047,Z2047⟩,⟨Z2806,Z7305,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),Z4287,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,(R (R Z5837 u62 62) u126 126),Z1338,Z1338⟩,⟨Z2234,(R Z6907 u94 94),Z2234,Z2234⟩,⟨(R u57 Z2955 57),Z7471,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4706,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1640 96),Z6142,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2463,Z7047,Z2463,Z2463⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7662,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3594,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R (R Z5338 u62 62) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),Z6513,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2703,Z7220,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z365 68),Z3837,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1207 u32 32),(R (R Z5575 u62 62) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2066 103),Z6795,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2859,Z7367,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z613 15),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1410,(R (R Z5864 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2274,Z6930,Z2274,Z2274⟩,⟨(R u57 Z3015 57),Z7516,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z885,(R Z5073 u91 91),Z885,Z885⟩,⟨(R u65 Z1703 65),Z6210,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z7085 u94 94),Z2507,Z2507⟩,⟨Z3353,Z7715,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,Z7782,(R u1 Z15 1)⟩,⟨Z935,Z5162,Z935,Z935⟩,⟨Z1789,Z6298,Z1789,Z1789⟩,⟨Z2605,(R Z7132 u94 94),Z2605,Z2605⟩⟩,⟨⟨Z175,Z3696,Z175,Z175⟩,⟨(R Z1123 u94 94),Z5411,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1974 u110 110),Z6606,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2737 117),(R Z7250 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4126,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),Z5789,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6834,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u128 Z2905 128),Z7425,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4600,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1490,Z6006,Z1490,Z1490⟩,⟨(R u46 (R u42 Z2349 42) 46),Z6973,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u128 Z3090 128),Z7575,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z5208 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),Z6358,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,(R Z7178 u94 94),Z2659,Z2659⟩⟩,⟨⟨(R Z250 u14 14),Z3741,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1156,(R Z5481 u91 91),Z1156,Z1156⟩,⟨(R u103 Z2022 103),Z6716,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2754 53),Z7284,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4199,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1305,(R (R Z5814 u62 62) u126 126),Z1305,Z1305⟩,⟨Z2216,Z6886,Z2216,Z2216⟩,⟨(R u121 Z2939 121),(R Z7450 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z722 15),Z4670,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1570 15),Z6090,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u103 Z2435 103),Z7006,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3211,(R Z7633 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3575,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z5302,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1865,(R Z6456 u94 94),Z1865,Z1865⟩,⟨Z2679,Z7197,Z2679,Z2679⟩⟩,⟨⟨Z334,Z3801,Z334,Z334⟩,⟨Z1177,Z5524,Z1177,Z1177⟩,⟨(R Z2053 u39 39),Z6756,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2817 53),(R Z7333 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4306 u62 62) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1347,Z5843,Z1347,Z1347⟩,⟨Z2239,Z6911,Z2239,Z2239⟩,⟨(R u121 Z2981 121),Z7480,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4719,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6160,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2472,Z7068,Z2472,Z2472⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7675,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3613,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),Z5358,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1933 46),Z6526,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2713,(R Z7228 u94 94),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z372 68),Z3854,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1211,Z5583,Z1211,Z1211⟩,⟨Z2071,Z6799,Z2071,Z2071⟩,⟨(R Z2883 u64 64),Z7389,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4368 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1420 u32 32),(R (R Z5869 u62 62) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2289 u106 106),(R Z6936 u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3036 121),(R Z7525 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z894,Z5082,Z894,Z894⟩,⟨Z1724,Z6224,Z1724,Z1724⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7096,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,(R Z7736 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,Z7794,(R u65 Z20 65)⟩,⟨Z942,(R (R Z5170 u62 62) u126 126),Z942,Z942⟩,⟨(R u103 Z1796 103),Z6308,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2609,Z7140,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z202 65),Z3718,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1127 u94 94),(R (R Z5417 u62 62) u126 126),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2005 103),Z6634,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2741 117),Z7257,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z440,Z4167,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5796,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6850,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u57 Z2921 57),Z7429,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4616 u62 62) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1498 u94 94),Z6034,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2401,Z6980,Z2401,Z2401⟩,⟨Z3094,Z7586,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z5221 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),Z6382,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,Z7183,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z263 78),Z3763,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1161,(R Z5494 u91 91),Z1161,Z1161⟩,⟨(R u103 Z2026 103),Z6722,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2760 53),Z7295,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z546,(R (R Z4246 u62 62) u126 126),Z546,Z546⟩,⟨Z1322,(R (R Z5821 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2221,Z6895,Z2221,Z2221⟩,⟨(R u121 Z2943 121),Z7455,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4679,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1581 96),Z6110,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u103 Z2444 103),Z7024,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3235 u64 64),(R Z7644 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3582,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u53 Z1027 53),(R (R Z5308 u62 62) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6482,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2689,(R Z7205 u94 94),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z341 4),Z3826,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1181,Z5553,Z1181,Z1181⟩,⟨(R u103 Z2057 103),Z6779,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7350,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4310,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1364,(R (R Z5850 u62 62) u126 126),Z1364,Z1364⟩,⟨(R u42 Z2243 42),Z6917,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3001 57),Z7501,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4724 u62 62) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z6178,Z1659,Z1659⟩,⟨(R u128 Z2488 128),Z7073,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3319,(R Z7692 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3635,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,(R (R Z5388 u62 62) u126 126),Z1088,Z1088⟩,⟨(R u46 Z1942 46),(R Z6546 u94 94),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2717,Z7232,Z2717,Z2717⟩⟩,⟨⟨Z384,Z3861,Z384,Z384⟩,⟨(R u96 Z1216 96),Z5675,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6804,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u128 Z2893 128),(R Z7401 u94 94),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z645,(R (R Z4416 u62 62) u126 126),Z645,Z645⟩,⟨Z1435,Z5954,Z1435,Z1435⟩,⟨Z2293,Z6941,Z2293,Z2293⟩,⟨Z3052,Z7531,Z3052,Z3052⟩⟩,⟨⟨Z901,(R Z5095 u91 91),Z901,Z901⟩,⟨Z1739,Z6242,Z1739,Z1739⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7108 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,(R Z7745 u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z7810,(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R Z5185 u62 62) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1805,Z6318,Z1805,Z1805⟩,⟨Z2623,Z7155,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3724,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1134,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1134,Z1134⟩,⟨(R u103 Z2010 103),Z6654,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2745 117),Z7263,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4181 u62 62) u126 126),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1282 u91 91),Z5802,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2189,Z6857,Z2189,Z2189⟩,⟨(R u121 Z2930 121),Z7435,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4643 u62 62) u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6050,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R u15 Z2411 15),Z6989,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3098,Z7600,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3543,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z5234,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R Z6410 u94 94),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z7189,Z2668,Z2668⟩⟩,⟨⟨Z277,Z3780,Z277,Z277⟩,⟨Z1165,(R Z5500 u91 91),Z1165,Z1165⟩,⟨Z2030,Z6737,Z2030,Z2030⟩,⟨(R u117 Z2785 117),Z7299,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4252,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1334,(R (R Z5830 u62 62) u126 126),Z1334,Z1334⟩,⟨Z2225,Z6903,Z2225,Z2225⟩,⟨(R u57 Z2948 57),Z7462,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,Z4696,Z758,Z758⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z6130 u94 94),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u46 Z2456 46),Z7040,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R u128 Z3245 128),(R Z7649 u94 94),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3587,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1053 117),(R (R Z5312 u62 62) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6498,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2694,Z7212,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z351 4),Z3830,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1198,Z5559,Z1198,Z1198⟩,⟨(R u103 Z2061 103),Z6787,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2845 117),(R Z7359 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4355 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1396,(R (R Z5855 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u42 Z2254 42),Z6924,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3011 57),Z7509,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4731 u62 62) u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),(R Z6194 u94 94),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z7079,Z2498,Z2498⟩,⟨Z3339,Z7700,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3645,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1099,Z5403,Z1099,Z1099⟩,⟨Z1957,Z6578,Z1957,Z1957⟩,⟨(R u53 Z2725 53),(R Z7238 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3875,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1221,Z5684,Z1221,Z1221⟩,⟨(R u121 Z2123 121),Z6820,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,Z7411,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z683 78),Z4488,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,Z5970,Z1447,Z1447⟩,⟨Z2332,(R Z6949 u94 94),Z2332,Z2332⟩,⟨(R Z3075 u64 64),Z7537,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z911,Z5111,Z911,Z911⟩,⟨(R Z1760 u106 106),Z6258,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,Z7120,Z2582,Z2582⟩,⟨Z3412,(R Z7756 u94 94),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3422,Z7773,(R u1 Z12 1)⟩,⟨Z917,Z5135,Z917,Z917⟩,⟨Z1765,Z6282,Z1765,Z1765⟩,⟨Z2600,(R Z7128 u94 94),Z2600,Z2600⟩⟩,⟨⟨(R u68 Z172 68),Z3690,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1115,Z5408,Z1115,Z1115⟩,⟨(R Z1971 u110 110),Z6592,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2732 53),Z7245,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3884,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1228 96),(R (R Z5703 u62 62) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z6829 u94 94),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u128 Z2902 128),Z7420,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4504,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1473,Z5994,Z1473,Z1473⟩,⟨(R Z2345 u110 110),Z6962,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3086,(R Z7568 u94 94),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,Z7834,(R u65 Z29 65)⟩,⟨Z970,Z5194,Z970,Z970⟩,⟨(R u4 Z1825 4),Z6340,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,Z7175,Z2648,Z2648⟩⟩,⟨⟨Z225,Z3735,Z225,Z225⟩,⟨Z1153,(R Z5476 u91 91),Z1153,Z1153⟩,⟨(R u103 Z2016 103),Z6682,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2751 117),Z7275,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z505 15),Z4187,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1300,(R (R Z5809 u62 62) u126 126),Z1300,Z1300⟩,⟨Z2210,Z6871,Z2210,Z2210⟩,⟨(R u121 Z2936 121),(R Z7444 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4666 u62 62) u126 126),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u15 Z1567 15),Z6074,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2428,Z7002,Z2428,Z2428⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7621,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3566,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5296 u62 62) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),Z6440,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2674,Z7194,Z2674,Z2674⟩⟩,⟨⟨(R u103 Z317 103),Z3789,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1174,(R (R (R Z5506 u62 62) u91 91) u126 126),Z1174,Z1174⟩,⟨Z2050,Z6752,Z2050,Z2050⟩,⟨(R u53 Z2807 53),Z7317,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4292,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1339 u94 94),Z5838,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2236,Z6908,Z2236,Z2236⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7474,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4708,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6146,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u46 Z2465 46),Z7048,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7667,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3595,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),Z5339,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6515,Z1924,Z1924⟩,⟨Z2705,Z7221,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z366 68),Z3839,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1208 u32 32),Z5576,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2067,(R Z6796 u94 94),Z2067,Z2067⟩,⟨Z2878,Z7368,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z614 15),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1415 u32 32),(R (R Z5866 u62 62) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2275,Z6933,Z2275,Z2275⟩,⟨(R u121 Z3026 121),Z7517,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z887,Z5076,Z887,Z887⟩,⟨Z1706,Z6213,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7086,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,Z7724,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,Z7784,(R u1 Z16 1)⟩,⟨Z938,(R (R Z5163 u62 62) u126 126),Z938,Z938⟩,⟨(R Z1790 u39 39),Z6301,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2606,(R Z7134 u94 94),Z2606,Z2606⟩⟩,⟨⟨(R u1 Z176 1),Z3708,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1124 u94 94),Z5412,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1975 u110 110),Z6610,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2738 117),(R Z7251 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4128,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5793,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2145 42),(R Z6839 u94 94),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2908,Z7426,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z707 15),Z4602,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1495 u94 94),Z6018,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u46 Z2350 46),Z6976,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u128 Z3091 128),Z7576,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3506,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z5215 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),(R Z6362 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,Z7179,Z2660,Z2660⟩⟩,⟨⟨Z251,Z3756,Z251,Z251⟩,⟨Z1157,(R (R (R Z5486 u62 62) u91 91) u126 126),Z1157,Z1157⟩,⟨(R u103 Z2023 103),Z6717,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2756 53),Z7285,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z543 u91 91),Z4226,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1311,Z5815,Z1311,Z1311⟩,⟨Z2217,Z6887,Z2217,Z2217⟩,⟨(R u121 Z2940 121),(R Z7451 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4672,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1571,Z6094,Z1571,Z1571⟩,⟨(R u103 Z2438 103),Z7007,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3232 u64 64),Z7640,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3577,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z5303,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,Z6462,Z1871,Z1871⟩,⟨Z2680,Z7199,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z335 4),Z3803,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1178,Z5525,Z1178,Z1178⟩,⟨(R Z2054 u39 39),Z6758,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u53 Z2819 53),Z7334,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4307 u62 62) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1349,(R (R Z5845 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2240,Z6912,Z2240,Z2240⟩,⟨(R (R Z2998 u106 106) u126 126),Z7481,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨Z811,(R (R Z4721 u62 62) u126 126),Z811,Z811⟩,⟨(R u128 (R u96 Z1651 96) 128),Z6162,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2479 u64 64),Z7070,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7679,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3620,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1070,(R (R Z5361 u62 62) u126 126),Z1070,Z1070⟩,⟨(R u46 Z1935 46),(R Z6534 u94 94),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2714,Z7229,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z373 68),Z3858,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1212,(R (R Z5584 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2072,Z6800,Z2072,Z2072⟩,⟨(R Z2884 u64 64),Z7395,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4385,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1431 96),(R (R Z5871 u62 62) u126 126),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2290 u106 106),Z6937,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3037 121),(R Z7526 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z895,Z5083,Z895,Z895⟩,⟨(R u42 Z1726 42),Z6226,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7098,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R Z7738 u94 94),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,Z7797,(R u65 Z21 65)⟩,⟨Z944,(R (R Z5176 u62 62) u126 126),Z944,Z944⟩,⟨(R u103 Z1797 103),(R Z6310 u94 94),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2610,Z7142,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z206 65),Z3719,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1128 u94 94),(R Z5419 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2007 103),Z6642,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2742 117),Z7259,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4171,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),Z5798,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2151 42),Z6851,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2922 57),Z7431,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4622,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1499,Z6038,Z1499,Z1499⟩,⟨(R u15 Z2405 15),Z6983,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 Z3095 128),(R Z7588 u94 94),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3536,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z5228,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z6394,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,Z7185,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z268 78),Z3775,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1162,(R Z5496 u91 91),Z1162,Z1162⟩,⟨(R u103 Z2027 103),Z6726,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2780 117),Z7296,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4248 u62 62) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1328,Z5822,Z1328,Z1328⟩,⟨Z2222,Z6898,Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z7456,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z729 15),Z4680,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 Z1583 96),Z6114,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2450 u79 79),Z7028,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3237,(R Z7645 u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3583,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z5309,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z6484,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,Z7206,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z345 4),Z3827,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1182,Z5555,Z1182,Z1182⟩,⟨(R u103 Z2058 103),Z6781,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2836 117),(R Z7353 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4311,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1366,Z5851,Z1366,Z1366⟩,⟨(R u42 Z2245 42),Z6919,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3002 57),(R Z7502 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4726,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z6182,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,Z7074,Z2489,Z2489⟩,⟨Z3325,(R Z7694 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3639,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1090,(R (R Z5395 u62 62) u126 126),Z1090,Z1090⟩,⟨(R u46 Z1944 46),(R Z6560 u94 94),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨Z2718,Z7233,Z2718,Z2718⟩⟩,⟨⟨Z387,Z3862,Z387,Z387⟩,⟨(R u96 Z1217 96),(R (R Z5678 u62 62) u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6809,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u128 Z2894 128),Z7402,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z651 u79 79),Z4419,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1438 96),Z5958,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2294 u106 106),Z6943,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3072,Z7533,Z3072,Z3072⟩⟩,⟨⟨Z903,(R Z5097 u91 91),Z903,Z903⟩,⟨Z1741,Z6246,Z1741,Z1741⟩,⟨Z2560,Z7109,Z2560,Z2560⟩,⟨Z3380,(R Z7749 u94 94),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,Z7818,(R u65 Z25 65)⟩,⟨Z966,(R (R Z5188 u62 62) u126 126),Z966,Z966⟩,⟨(R u103 Z1808 103),Z6322,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2634,Z7164,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3725,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,(R Z5446 u91 91),Z1135,Z1135⟩,⟨(R u103 Z2011 103),Z6662,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2747 117),Z7266,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4182 u62 62) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1288,Z5804,Z1288,Z1288⟩,⟨Z2194,Z6858,Z2194,Z2194⟩,⟨(R u121 Z2931 121),Z7438,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4644 u62 62) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,⟨Z2413,(R Z6992 u94 94),Z2413,Z2413⟩,⟨Z3102,Z7602,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3546,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5256 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),Z6414,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,Z7190,Z2669,Z2669⟩⟩,⟨⟨Z281,Z3782,Z281,Z281⟩,⟨Z1166,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1166,Z1166⟩,⟨Z2042,(R Z6738 u94 94),Z2042,Z2042⟩,⟨(R u117 Z2786 117),Z7301,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4255 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1335 u94 94),(R (R Z5833 u62 62) u126 126),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2228,Z6904,Z2228,Z2228⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7463,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u15 Z765 15),Z4700,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1637 96),Z6133,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u46 Z2458 46),Z7042,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R u128 Z3246 128),(R Z7650 u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3589,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5325 u62 62) u91 91) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6502,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2695,Z7215,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z352 4),Z3832,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),(R (R Z5564 u62 62) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2062 103),Z6788,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7362,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z595,(R Z4356 u91 91),Z595,Z595⟩,⟨Z1398,(R (R Z5858 u62 62) u126 126),Z1398,Z1398⟩,⟨(R u42 Z2256 42),Z6926,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3012 57),Z7510,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z859,(R (R Z4732 u62 62) u126 126),Z859,Z859⟩,⟨(R u65 Z1694 65),Z6197,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2499 128),Z7080,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3341,Z7702,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3647,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1103,Z5404,Z1103,Z1103⟩,⟨Z1962,Z6581,Z1962,Z1962⟩,⟨(R u53 Z2726 53),Z7239,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3880,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1222 96),(R (R Z5685 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),Z6821,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,Z7412,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z689 78),Z4491,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1450,Z5974,Z1450,Z1450⟩,⟨Z2334,Z6950,Z2334,Z2334⟩,⟨(R Z3078 u64 64),Z7549,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z913,(R (R Z5113 u62 62) u126 126),Z913,Z913⟩,⟨Z1761,Z6262,Z1761,Z1761⟩,⟨Z2583,Z7122,Z2583,Z2583⟩,⟨Z3413,(R Z7760 u94 94),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36420 ok36420)
