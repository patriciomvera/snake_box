import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30532 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353386082350) (lf 1153040262600785952) (lf 90117)) (node (lf 12416524455) (lf 819754093865517108) (lf 12416524455) (lf 12416524455)) (node (lf 123709085556937) (lf 1035945568885194830) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 972878681226281016) (lf 2023603) (lf 2023603))) (node (node (lf 7379454317793767374980) (lf 963882479503720524) (lf 7969885253729721565240) (lf 7379454317793767374980)) (node (lf 11363716797751741415444) (lf 98964100481076) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1008925627905540248) (lf 981902374027870294) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089087) (lf 1153029266142167052) (lf 2089087) (lf 2089087))) (node (node (lf 14161240211) (lf 119855828107354) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 100063612108854) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589553824) (lf 1144040757646000230) (lf 140752589553824) (lf 140752589553824)) (node (lf 3424565) (lf 8560181040999756775438) (lf 3424565) (lf 3424565))) (node (node (lf 103364831690900) (lf 1035930175722176558) (lf 103364831690900) (lf 103364831690900)) (node (lf 5436416069) (lf 1144016568390189114) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 1022413882771505178) (lf 614443) (lf 614443)) (node (lf 3391845) (lf 7969822184643240591382) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204359) (lf 98964972666932) (lf 140750106181670) (lf 1204359)) (node (lf 12550758539) (lf 837768494790950964) (lf 12550758539) (lf 12550758539)) (node (lf 14698569875) (lf 125351842578510) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 17181728956) (lf 16980549861) (lf 16980549861))) (node (node (lf 7453250302387237781643) (lf 1144026464464650316) (lf 17181409372) (lf 7453250302387237781643)) (node (lf 1499191) (lf 918834384776822838) (lf 1499191) (lf 1499191)) (node (lf 51133398294605) (lf 1144031961552912470) (lf 51133398294605) (lf 51133398294605)) (node (lf 3162371) (lf 675618015605342222) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145171) (lf 125353251962980) (lf 118209782145171) (lf 118209782145171)) (node (lf 17047216314) (lf 102260219166778) (lf 17047216314) (lf 17047216314)) (node (lf 128108474179749) (lf 140752723214348) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375425) (lf 6789122476433113088020) (lf 3375425) (lf 3375425))) (node (node (lf 6509830161) (lf 117653516173358) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 112157702914124) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 1022424878290599968) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375473) (lf 6789122479731647971354) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1105927) (lf 100064618512438) (lf 972881984928546864) (lf 1105927)) (node (lf 7583703087) (lf 98963563331636) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587159) (lf 1035945568885194836) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 124808529150032) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731791) (lf 139646903238734) (lf 1153049061244076102) (lf 2214731791)) (node (lf 105015642742935) (lf 981884780365381686) (lf 105015642742935) (lf 105015642742935)) (node (lf 794711) (lf 9298194960918998990938) (lf 794711) (lf 794711)) (node (lf 3162383) (lf 7305631307199385174030) (lf 3162383) (lf 3162383))) (node (node (lf 5973155865) (lf 139646903238768) (lf 5973155865) (lf 5973155865)) (node (lf 1613893) (lf 8043744288718243676218) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 124804099964942) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 1153035863748902932) (lf 3227975) (lf 3227975))) (node (node (lf 88255274414891845003001860) (lf 139646433132590) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132727140421) (lf 981896877006602316) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 1022413883576811558) (lf 7584211047) (lf 7584211047)) (node (lf 3473785) (lf 140750240301082) (lf 3473785) (lf 3473785)))) (node (node (node (lf 598057) (lf 1026922978548154426) (lf 1153040263674527792) (lf 598057)) (node (lf 3959840787) (lf 8265123228703135580212) (lf 3959840787) (lf 3959840787)) (node (lf 1108003719927611542) (lf 1144037459110920276) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 6493929530858903093260) (lf 2089211) (lf 2089211))) (node (node (lf 11879587985) (lf 9060679764) (lf 11879587985) (lf 11879587985)) (node (lf 94300641405253634983526424) (lf 981884781841825846) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510321697) (lf 1135030259722158176) (lf 6510321697) (lf 6510321697)) (node (lf 3227943) (lf 792711605917188110) (lf 3227943) (lf 3227943))) (node (node (lf 14698111123) (lf 100060793061422) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 1008908578629353530) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108541542600) (lf 1044959918052671508) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277145) (lf 855771900197208086) (lf 3277145) (lf 3277145))) (node (node (lf 819747502366670982) (lf 1035953265466703918) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1062963875027648652) (lf 112158240014412) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312604388730732592) (lf 936845486160740400) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3539327) (lf 1153022670414479392) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 8926461998) (lf 846773497975144484) (lf 155659)) (node (lf 15637749925) (lf 8486322028001467220020) (lf 15637749925) (lf 15637749925)) (node (lf 114912656949392) (lf 1008926169741606990) (lf 114912656949392) (lf 114912656949392)) (node (lf 1728691) (lf 124806918537272) (lf 1728691) (lf 1728691))) (node (node (lf 2885787659) (lf 1008918475777507404) (lf 972878680756518968) (lf 2885787659)) (node (lf 101716973625493) (lf 1144013269855305780) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866572952) (lf 1008923971792142422) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304358887615) (lf 5682263785514463297550) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801155093) (lf 1035951068658057312) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150619963546) (lf 1144014369366933558) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811075) (lf 1144052852273938544) (lf 811075) (lf 811075)) (node (lf 3408183) (lf 1153035863346249742) (lf 3408183) (lf 3408183))) (node (node (lf 2214813719) (lf 1144016568389681198) (lf 2214813719) (lf 2214813719)) (node (lf 7047094345) (lf 1008918473160114252) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 1022425977399590938) (lf 2056429) (lf 2056429)) (node (lf 3539301) (lf 972880883672088598) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 963869282075574279) (lf 7969822198936891752496) (lf 1335443)) (node (lf 1351106279309082636) (lf 918833285667848244) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 51132995624981) (lf 126451354222670) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 127558584090728) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 119855827861582) (lf 17181425756) (lf 918813498284261508)) (node (lf 11437512781245968695318) (lf 8265060179407863906358) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057749) (lf 8486511200076538052698) (lf 68725987057749) (lf 68725987057749)) (node (lf 3383707) (lf 6493947546356924235790) (lf 3383707) (lf 3383707))) (node (node (lf 963870386017198214) (lf 125353386246244) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 21475295264) (lf 102262098214970) (lf 21475295264) (lf 21475295264)) (node (lf 8707908163813707907236) (lf 1022405085873045518) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506497) (lf 855780696156143636) (lf 3506497) (lf 3506497))) (node (node (lf 123156108083344) (lf 7516831790) (lf 123156108083344) (lf 123156108083344)) (node (lf 6107553867) (lf 8043744298613848326220) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 124805307924512) (lf 7584194637) (lf 7584194637)) (node (lf 3482023) (lf 1153009475872096282) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 1035927976698888199) (lf 7969876242132420296752) (lf 581639)) (node (lf 7583703081) (lf 981883680853753908) (lf 7583703081) (lf 7583703081)) (node (lf 5839052823) (lf 1008926169741606996) (lf 5839052823) (lf 5839052823)) (node (lf 66528440295481) (lf 1044959922616074328) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3288473613) (lf 119855827861588) (lf 1044953867785830488) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 100063075008566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107619407) (lf 1135026961187274842) (lf 6107619407) (lf 6107619407)) (node (lf 3277077) (lf 1153009475066789902) (lf 3277077) (lf 3277077))) (node (node (lf 14563877015) (lf 1144052852877934716) (lf 14563877015) (lf 14563877015)) (node (lf 97926090784102505085681668) (lf 963872582355566650) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 1022399588717477908) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440973) (lf 5903651740395191353366) (lf 3440973) (lf 3440973))) (node (node (lf 810740302977712260) (lf 1008926169741606958) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100344827939109294114947140) (lf 1008918474234003532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 1022424878693253158) (lf 8523735143) (lf 8523735143)) (node (lf 3375485) (lf 1153049058291286042) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1384583) (lf 102263507845178) (lf 104466222612536) (lf 1384583)) (node (lf 12148170915) (lf 981883682867068980) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603545) (lf 1135032458745249876) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436586065756268) (lf 7674584201973245181964) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1204243) (lf 139647037456468) (lf 1204243) (lf 1204243)) (node (lf 101717040857256) (lf 1008906379606097974) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332555800657) (lf 1035953266674679908) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440941) (lf 7674674275065304383502) (lf 3440941) (lf 3440941))) (node (node (lf 981886983751221386) (lf 1026920777309929518) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 98531217821735768226848774) (lf 8486529196882861523002) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108541313192) (lf 1022413882503069718) (lf 128108541313192) (lf 128108541313192)) (node (lf 3473755) (lf 8560009908611962896406) (lf 3473755) (lf 3473755))) (node (node (lf 1384489) (lf 1144039658134208558) (lf 1384489) (lf 1384489)) (node (lf 5436465167) (lf 1144026463994839116) (lf 5436465167) (lf 5436465167)) (node (lf 974947) (lf 96763667775536) (lf 974947) (lf 974947)) (node (lf 100064618266670) (lf 140750106132512) (lf 100064618266670) (lf 100064618266670))))) (node (node (node (node (lf 548883) (lf 139646432821253) (lf 846777896021721124) (lf 548883)) (node (lf 1400875) (lf 837768491972378676) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 119854821228622) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 140752723574840) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403029131) (lf 1035940073541779532) (lf 1153049060304551992) (lf 10403029131)) (node (lf 134702859460757) (lf 837769591886659638) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584816600607743361050) (lf 8486529212276024311894) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061709118554302) (lf 5903633721598635327502) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12147925139) (lf 123154362990688) (lf 12147925139) (lf 12147925139)) (node (lf 139100906021045) (lf 7896125300132025040954) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 1022401787203895308) (lf 1859747) (lf 1859747)) (node (lf 3309881) (lf 5682272796012252938260) (lf 3309881) (lf 3309881))) (node (node (lf 270359) (lf 981896874993221678) (lf 270359) (lf 270359)) (node (lf 14564270279) (lf 112158239735884) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 1044959918455324698) (lf 2056431) (lf 2056431)) (node (lf 3457383) (lf 140750240268310) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106501) (lf 1026919680013271092) (lf 104466222546992) (lf 106501)) (node (lf 26941189316623) (lf 918833287546896436) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045637) (lf 138546787516494) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523800663) (lf 124807723843652) (lf 8523800663) (lf 8523800663))) (node (node (lf 5301985295) (lf 8926396494) (lf 1153040265016705092) (lf 5301985295)) (node (lf 105015777091735) (lf 9371864823832450269238) (lf 105015777091735) (lf 105015777091735)) (node (lf 12839492374438441861204) (lf 9371954915616207143002) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3260681) (lf 693632414114856974) (lf 3260681) (lf 3260681))) (node (node (lf 2214797335) (lf 1144039658738401380) (lf 2214797335) (lf 2214797335)) (node (lf 1597507) (lf 963872580610719802) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1022413881966198798) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 1153018271562596372) (lf 3178821) (lf 3178821))) (node (node (lf 11208532131) (lf 117653516222510) (lf 11208532131) (lf 11208532131)) (node (lf 14698520779) (lf 963882477960216652) (lf 14698520779) (lf 14698520779)) (node (lf 893029) (lf 1022418281489170468) (lf 893029) (lf 893029)) (node (lf 3391859) (lf 7674638252865355120666) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1630343) (lf 1144014369836744758) (lf 7969885249331675054128) (lf 1630343)) (node (lf 1450128) (lf 98964100251700) (lf 1450128) (lf 1450128)) (node (lf 135804250415255) (lf 119854821228628) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466033208) (lf 17181728860) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5436219409) (lf 125353251864660) (lf 5436219409) (lf 5436219409)) (node (lf 3825655861) (lf 8043744286519220420662) (lf 3825655861) (lf 3825655861)) (node (lf 1040475) (lf 1026943867859796064) (lf 1040475) (lf 1040475)) (node (lf 3211543) (lf 7305658328797149446158) (lf 3211543) (lf 3211543))) (node (node (lf 12416458905) (lf 98961684070446) (lf 12416458905) (lf 12416458905)) (node (lf 125907840311491) (lf 8412697184591615311930) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 1022408384810631188) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244369) (lf 7231817313704694988822) (lf 3244369) (lf 3244369))) (node (node (lf 1026919682362613892) (lf 119854821228590) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912724082829) (lf 8486529206778466173004) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 1044959919260631078) (lf 8523735087) (lf 8523735087)) (node (lf 3473789) (lf 7231916398394055458848) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1384581) (lf 1144016568860000314) (lf 140750106329144) (lf 1384581)) (node (lf 12282388627) (lf 1008905280094470196) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865689) (lf 1135033558256894036) (lf 66526426865689) (lf 66526426865689)) (node (lf 1711436585663037532) (lf 7674638245168773726220) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10134659219) (lf 1026938371845161046) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 8486529194683838267446) (lf 101716906541208) (lf 101716906541208)) (node (lf 12986944727638820388896) (lf 1144039658134306916) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408175) (lf 882808890587643918) (lf 3408175) (lf 3408175))) (node (node (lf 10403094669) (lf 1135007169977434158) (lf 10403094669) (lf 10403094669)) (node (lf 8486466154191170060422) (lf 9371972912422530613306) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007725) (lf 1022425977131155478) (lf 1007725) (lf 1007725)) (node (lf 3277149) (lf 855780696290361366) (lf 3277149) (lf 3277149))) (node (node (lf 7046766631) (lf 8053981230) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434573) (lf 123151745450062) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 140752723509296) (lf 679987) (lf 679987)) (node (lf 112155286683653) (lf 140750240350240) (lf 112155286683653) (lf 112155286683653))))) (node (node (node (node (lf 1204357) (lf 819754097153851444) (lf 846773498109362214) (lf 1204357)) (node (lf 3959808043) (lf 8264979113515059462196) (lf 3959808043) (lf 3959808043)) (node (lf 14698602707) (lf 123153356161102) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 124807858847814) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476787339) (lf 112158239719431) (lf 140750777450566) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 8412553067204515938358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126020317460381850) (lf 1035945570093285462) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304291885280) (lf 855766402102116366) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 5838921751) (lf 1144037459580928096) (lf 5838921751) (lf 5838921751)) (node (lf 140200551866551) (lf 8486421110491804434490) (lf 140200551866551) (lf 140200551866551)) (node (lf 107598678076773038304280612) (lf 1022431474018287628) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 855766402504769556) (lf 3473723) (lf 3473723))) (node (node (lf 221199) (lf 112157702848558) (lf 221199) (lf 221199)) (node (lf 15638012101) (lf 981896874993287244) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 1022413883174158368) (lf 1859755) (lf 1859755)) (node (lf 3457387) (lf 1153040261929697302) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1155205) (lf 1135006071070359604) (lf 972880885416919088) (lf 1155205)) (node (lf 11142328842871013457934) (lf 981883680853704756) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 102762974708232082422267924) (lf 1144052852273938510) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986667575) (lf 1022435875957178438) (lf 7986667575) (lf 7986667575))) (node (node (lf 9664848006) (lf 8053702663) (lf 8560226107782356140102) (lf 9664848006)) (node (lf 135802102669463) (lf 1026920777310126134) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523620443) (lf 9298185953719744233562) (lf 8523620443) (lf 8523620443)) (node (lf 3195149) (lf 6789122473134578204686) (lf 3195149) (lf 3195149))) (node (node (lf 3825410069) (lf 1144040758115811430) (lf 3825410069) (lf 3825410069)) (node (lf 13624713411) (lf 102262098264122) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 1022424877082640398) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293509) (lf 828743701471100948) (lf 3293509) (lf 3293509))) (node (node (lf 1351717) (lf 126450682986542) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8265123241897275113548) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 1022431475628900388) (lf 16980484325) (lf 16980484325)) (node (lf 3375481) (lf 846777895350632474) (lf 3375481) (lf 3375481)))) (node (node (node (lf 335889) (lf 102263507550266) (lf 8560226095687728234544) (lf 335889)) (node (lf 3691421747) (lf 963869283820683316) (lf 3691421747) (lf 3691421747)) (node (lf 972895731106496662) (lf 1035951066443415636) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1040507) (lf 7674485122781442850828) (lf 1040507) (lf 1040507))) (node (node (lf 14026940559) (lf 8926396500) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136281) (lf 9298122883533751631926) (lf 66524279136281) (lf 66524279136281)) (node (lf 1040463) (lf 1035951067114553440) (lf 1040463) (lf 1040463)) (node (lf 3227941) (lf 846773496498749454) (lf 3227941) (lf 3227941))) (node (node (lf 3959644179) (lf 98964099989550) (lf 3959644179) (lf 3959644179)) (node (lf 1026932878448541828) (lf 9298140900131284402234) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642313) (lf 1022425976996937748) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473749) (lf 1153006177068728342) (lf 3473749) (lf 3473749))) (node (node (lf 88858040197222780681601030) (lf 123152819290158) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 936861435992506508) (lf 9371972922318135263308) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129454063665) (lf 138001327194160) (lf 62129454063665) (lf 62129454063665)) (node (lf 3383707) (lf 846777895753285664) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646737) (lf 112159246368844) (lf 7969876246530466807864) (lf 1646737)) (node (lf 31339638464533) (lf 1026919678603984948) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297449857048) (lf 139646433362004) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9445872513900345131196) (lf 7674674273965792755724) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10403111059) (lf 1144031962157006934) (lf 10403111059) (lf 10403111059)) (node (lf 1414197357163397146) (lf 9371972910223507357750) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 141302345375905) (lf 126451891175526) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277107) (lf 140750240202766) (lf 3277107) (lf 3277107))) (node (node (lf 12684894357) (lf 963872580610506798) (lf 12684894357) (lf 12684894357)) (node (lf 4899528773) (lf 102262635364410) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 1044959918186889238) (lf 909387) (lf 909387)) (node (lf 3490145) (lf 792716003963699222) (lf 3490145) (lf 3490145))) (node (node (lf 7046832169) (lf 139646433427502) (lf 7046832169) (lf 7046832169)) (node (lf 62127843418129) (lf 8053751886) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007251) (lf 104465953480760) (lf 2007251) (lf 2007251)) (node (lf 8926167086) (lf 936836689597956128) (lf 8926167086) (lf 8926167086)))))) (node (node (node (node (node (lf 90119) (lf 126452763508782) (lf 1044923081460252704) (lf 90119)) (node (lf 15637749927) (lf 8043600170231632674868) (lf 15637749927) (lf 15637749927)) (node (lf 123709085556881) (lf 117655261069390) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 1022435875017654328) (lf 2056419) (lf 2056419))) (node (node (lf 1138699) (lf 1008918473160097797) (lf 7969930289725995352120) (lf 1138699)) (node (lf 101716973740197) (lf 1135006070466281524) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687640) (lf 981902374564741206) (lf 123159866687640) (lf 123159866687640)) (node (lf 1720444884832141422) (lf 1153035863212032012) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7748434236364146507923) (lf 1135026961925505114) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 1135007169977909302) (lf 105015911211163) (lf 105015911211163)) (node (lf 1153045214162190496) (lf 9372081023002843512934) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3473717) (lf 1153030365788028942) (lf 3473717) (lf 3473717))) (node (node (lf 103364831690892) (lf 102262098051118) (lf 103364831690892) (lf 103364831690892)) (node (lf 5973286981) (lf 112155823816780) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 1022418280818081818) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424613) (lf 828744800982728726) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 98961684070407) (lf 846777896827027504) (lf 1204363)) (node (lf 102266058326154) (lf 9297996781644673400884) (lf 102266058326154) (lf 102266058326154)) (node (lf 51133264076883) (lf 125352379449422) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980549813) (lf 17181925564) (lf 16980549813) (lf 16980549813))) (node (node (lf 1155085) (lf 8926167118) (lf 140753059151976) (lf 1155085)) (node (lf 31339772796967) (lf 918834385179476022) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 1135024762164019286) (lf 68725718605909) (lf 68725718605909)) (node (lf 3416479) (lf 8559964868217642598414) (lf 3416479) (lf 3416479))) (node (node (lf 819738705199775878) (lf 125353386180708) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 17047216310) (lf 1008908577555464250) (lf 17047216310) (lf 17047216310)) (node (lf 134705543946405) (lf 1022398488803180558) (lf 134705543946405) (lf 134705543946405)) (node (lf 3408193) (lf 855771900062990356) (lf 3408193) (lf 3408193))) (node (node (lf 794657) (lf 119852807864366) (lf 794657) (lf 794657)) (node (lf 5302231115) (lf 112158239785036) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1022425977802244128) (lf 1941613) (lf 1941613)) (node (lf 3408241) (lf 855771900465643546) (lf 3408241) (lf 3408241)))) (node (node (node (lf 122887) (lf 1008906381149601846) (lf 104465416552496) (lf 122887)) (node (lf 7583703087) (lf 98964100202548) (lf 7583703087) (lf 7583703087)) (node (lf 5973401671) (lf 117655261069396) (lf 5973401671) (lf 5973401671)) (node (lf 16577781943) (lf 1044959922079203408) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473615) (lf 139647037456462) (lf 972891874896052304) (lf 3288473615)) (node (lf 135802505322663) (lf 1008906378532257846) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523620431) (lf 119854821408858) (lf 8523620431) (lf 8523620431)) (node (lf 3178773) (lf 7674566188674247294990) (lf 3178773) (lf 3178773))) (node (node (lf 10268893333) (lf 139647037456496) (lf 10268893333) (lf 10268893333)) (node (lf 46734412128323) (lf 8265105217603160948794) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076843046387410583718) (lf 1044959917650018318) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293511) (lf 1153040261795479572) (lf 3293511) (lf 3293511))) (node (node (lf 125905424130211) (lf 1008923970718318638) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535388872717) (lf 9298140910026889052236) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 1022418281623388198) (lf 8523751535) (lf 8523751535)) (node (lf 3539321) (lf 1153035864151556122) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760605869320014184452) (lf 1035930175722176517) (lf 1044931877553274928) (lf 79791760605869320014184452)) (node (lf 92484965266054652776169490) (lf 8412697181293080428596) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777753) (lf 1035953265466703956) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 855766401967898636) (lf 2056411) (lf 2056411))) (node (node (lf 14027071633) (lf 138547391594580) (lf 14027071633) (lf 14027071633)) (node (lf 101717107974313) (lf 981884782378696758) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288977) (lf 1144037459111116896) (lf 6510288977) (lf 6510288977)) (node (lf 3309863) (lf 1153018271159943182) (lf 3309863) (lf 3309863))) (node (node (lf 12550627467) (lf 100061195714606) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 1008908579166224442) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541542568) (lf 140752723279892) (lf 128108541542568) (lf 128108541542568)) (node (lf 3342681) (lf 7231844335302459260950) (lf 3342681) (lf 3342681))) (node (node (lf 1035920284480454790) (lf 125351842578478) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523139655) (lf 1135019264605814860) (lf 44535523139655) (lf 44535523139655)) (node (lf 974965) (lf 1022431476434206768) (lf 974965) (lf 974965)) (node (lf 8926167047) (lf 936852087324147744) (lf 8926167047) (lf 8926167047))))) (node (node (node (node (lf 286731) (lf 9060679726) (lf 7674638258362913259556) (lf 286731)) (node (lf 12416589993) (lf 819754095744565300) (lf 12416589993) (lf 12416589993)) (node (lf 123159329734800) (lf 1026940568519524430) (lf 123159329734800) (lf 123159329734800)) (node (lf 9224480056518695862450) (lf 101163324899384) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5033271307) (lf 1026932871938015237) (lf 1153040264211398712) (lf 5033271307)) (node (lf 134702591025317) (lf 9372080995515052818484) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794139) (lf 1008923972329013334) (lf 1794139) (lf 1794139)) (node (lf 1153061709118619886) (lf 855765302590472206) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10182836929063844724740) (lf 123154228707424) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224218816401005428890) (lf 9372080996614564446262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876195) (lf 1144052852273938552) (lf 1876195) (lf 1876195)) (node (lf 3424567) (lf 1153040261392826382) (lf 3424567) (lf 3424567))) (node (node (lf 2214813711) (lf 112155421147182) (lf 2214813711) (lf 2214813711)) (node (lf 7047159881) (lf 1026932871938031692) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 1022431474957811738) (lf 1941707) (lf 1941707)) (node (lf 3359079) (lf 140750106050582) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 981883683739484212) (lf 828759094633889840) (lf 1597587)) (node (lf 1351139265060618276) (lf 7896125296833490157620) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 51133264076869) (lf 126451891093582) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 1022425980218163268) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 123154228576334) (lf 8560181070686570725444) (lf 1171471)) (node (lf 11437512780695877238806) (lf 8412634131997808754742) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 68725987057741) (lf 1008926170815397978) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178761) (lf 6789095451536813932558) (lf 3178761) (lf 3178761))) (node (node (lf 963870385950048390) (lf 1135032459349426276) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 21475229728) (lf 102262635085882) (lf 21475229728) (lf 21475229728)) (node (lf 9003056068993060733092) (lf 1022407284896333838) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522881) (lf 7231916391796985692180) (lf 3522881) (lf 3522881))) (node (node (lf 2617548835) (lf 8053702702) (lf 2617548835) (lf 2617548835)) (node (lf 5302214667) (lf 8265105227498765598796) (lf 5302214667) (lf 5302214667)) (node (lf 925805) (lf 1044959918857977888) (lf 925805) (lf 925805)) (node (lf 3506545) (lf 6789194537325686030362) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1171591) (lf 100064484524086) (lf 882802290162434096) (lf 1171591)) (node (lf 11879645328) (lf 1008905279020630068) (lf 11879645328) (lf 11879645328)) (node (lf 119311441748119) (lf 1026940568519524436) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 140751984681048) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5435957261) (lf 123154228576340) (lf 140751984623704) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 100063611879478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 745559) (lf 1144034160576233562) (lf 745559) (lf 745559)) (node (lf 3293461) (lf 6493992582353198022670) (lf 3293461) (lf 3293461))) (node (node (lf 10805780629) (lf 819754091852234798) (lf 10805780629) (lf 10805780629)) (node (lf 97926681079912863791333380) (lf 9298122885732774887482) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 1022401787740766228) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 6493947550754970746902) (lf 3457357) (lf 3457357))) (node (node (lf 1026913085091496068) (lf 1026940568519524398) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827885064449117683724) (lf 1008918474770874444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927759) (lf 1022431475763118118) (lf 7449927759) (lf 7449927759)) (node (lf 3391869) (lf 6789194540624220913696) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1646727) (lf 1135009369605242938) (lf 972880885953790008) (lf 1646727)) (node (lf 12148170899) (lf 9298140896832749518900) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 1144039658134208596) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436586065756252) (lf 7674593209172499939340) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1543675923) (lf 1008923973201428566) (lf 1543675923) (lf 1543675923)) (node (lf 101717040857240) (lf 1008906380142968886) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555800609) (lf 9298194966416557129828) (lf 53332555800609) (lf 53332555800609)) (node (lf 3457325) (lf 828740402936217614) (lf 3457325) (lf 3457325))) (node (node (lf 10805797013) (lf 1035927976698888238) (lf 10805797013) (lf 10805797013)) (node (lf 127008023060679) (lf 1026922977138868282) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108407095464) (lf 1022418280549646358) (lf 128108407095464) (lf 128108407095464)) (node (lf 3490139) (lf 1153009475603660822) (lf 3490139) (lf 3490139))) (node (node (lf 2751782949) (lf 126451354222638) (lf 2751782949) (lf 2751782949)) (node (lf 5302181903) (lf 9372081008709192351820) (lf 5302181903) (lf 5302181903)) (node (lf 974931) (lf 124806381666352) (lf 974931) (lf 974931)) (node (lf 102263507337262) (lf 882809991307231264) (lf 102263507337262) (lf 102263507337262))))) (node (node (node (node (lf 548899) (lf 139646903238702) (lf 1153022670682914852) (lf 548899)) (node (lf 385067) (lf 837768492375031860) (lf 385067) (lf 385067)) (node (lf 5839167571) (lf 1135026961187029070) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 140749837393976) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476770955) (lf 112159112429644) (lf 17181425852) (lf 11476770955)) (node (lf 134702322458773) (lf 7896044233139708969014) (lf 134702322458773) (lf 134702322458773)) (node (lf 137453652033738) (lf 1026938370301657174) (lf 137453652033738) (lf 137453652033738)) (node (lf 1148555360443678910) (lf 6493929531958414721038) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12147957909) (lf 1135030260326170720) (lf 12147957909) (lf 12147957909)) (node (lf 16980091067) (lf 8043699252721969889338) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 1022405085738827788) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 5903633724897170210836) (lf 3359035) (lf 3359035))) (node (node (lf 270351) (lf 1008918473160097838) (lf 270351) (lf 270351)) (node (lf 15638012103) (lf 1135019264605536332) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 1022407286104293408) (lf 1958091) (lf 1958091)) (node (lf 3309929) (lf 7674737329858134196246) (lf 3309929) (lf 3309929)))) (node (node (node (lf 172037) (lf 98964972896308) (lf 882808892869345328) (lf 172037)) (node (lf 11142049619144025096206) (lf 918833288083767348) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 51132995510293) (lf 139646433361998) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800631) (lf 1044959921273897028) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723237347941498886) (lf 9060614222) (lf 140750642446404) (lf 81605370723237347941498886)) (node (lf 135802505339063) (lf 100061195911222) (lf 135802505339063) (lf 135802505339063)) (node (lf 12839492374438441861196) (lf 8486529214475047567450) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3293449) (lf 8559982882616152113166) (lf 3293449) (lf 3293449))) (node (node (lf 3825410071) (lf 126452763590758) (lf 3825410071) (lf 3825410071)) (node (lf 4765294659) (lf 981886979388637242) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 1022418280012775438) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 855785094202720276) (lf 3195205) (lf 3195205))) (node (node (lf 11476967587) (lf 119852807913518) (lf 11476967587) (lf 11476967587)) (node (lf 13758980235) (lf 963882478497087564) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 124807187562532) (lf 8389501005) (lf 8389501005)) (node (lf 3424627) (lf 7969786158045244817434) (lf 3424627) (lf 3424627)))) (node (node (node (lf 204807) (lf 1144014369970962486) (lf 1153030368069730352) (lf 204807)) (node (lf 11879645328) (lf 1135006070466052148) (lf 11879645328) (lf 11879645328)) (node (lf 118211661586583) (lf 1135026961187029076) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543862660726840) (lf 140753059471464) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9731956877) (lf 125351037140999) (lf 9731956877) (lf 9731956877)) (node (lf 31339772813353) (lf 8265105215404137693238) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523538511) (lf 1026943868396666976) (lf 8523538511) (lf 8523538511)) (node (lf 3277079) (lf 7674593210272011567118) (lf 3277079) (lf 3277079))) (node (node (lf 14563942553) (lf 981883680853491758) (lf 14563942553) (lf 14563942553)) (node (lf 918844288368394372) (lf 8486484160886587736122) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227497) (lf 1022413882368851988) (lf 62129454227497) (lf 62129454227497)) (node (lf 3342673) (lf 7305604289999667413014) (lf 3342673) (lf 3342673))) (node (node (lf 1368103) (lf 1135026961187029038) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 1026932872743518284) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 103365904982064) (lf 7449731119) (lf 7449731119)) (node (lf 3506557) (lf 7969786161343779700768) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1646725) (lf 1144016568389681159) (lf 972881985465417784) (lf 1646725)) (node (lf 12550824099) (lf 1008905280631341108) (lf 12550824099) (lf 12550824099)) (node (lf 103971162662587912732344344) (lf 1144040757645852756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304224719037) (lf 7969786150348663422988) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10403094675) (lf 1035945571099918422) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1026920778115612726) (lf 1531963) (lf 1531963)) (node (lf 141302345441489) (lf 1135032458745413732) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440943) (lf 140750105985038) (lf 3440943) (lf 3440943))) (node (node (lf 12684845205) (lf 918836583665713198) (lf 12684845205) (lf 12684845205)) (node (lf 1035945575462789254) (lf 1035930176393625658) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893003) (lf 1022431474689376278) (lf 893003) (lf 893003)) (node (lf 3293533) (lf 7231916392896497319958) (lf 3293533) (lf 3293533))) (node (node (lf 3825541157) (lf 138546787516462) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192783) (lf 125351037141070) (lf 62128917192783) (lf 62128917192783)) (node (lf 111830139851395718072385586) (lf 140754334122032) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 112159112134702) (lf 7674737335355692335136) (lf 112159112134702) (lf 112159112134702))))) (node (node (node (node (lf 1335429) (lf 837768495663366196) (lf 1153018272770555942) (lf 1335429)) (node (lf 3154468875) (lf 8412553066105004310580) (lf 3154468875) (lf 3154468875)) (node (lf 14430134467) (lf 1135030259721961550) (lf 14430134467) (lf 14430134467)) (node (lf 8389566517) (lf 124809066807384) (lf 8389566517) (lf 8389566517))) (node (node (lf 13624270987) (lf 112159246712908) (lf 140751448539216) (lf 13624270987)) (node (lf 9002839869819446395028) (lf 8486340043499488362550) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555817045) (lf 9298194958719975735382) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304291885280) (lf 7231799294908138962958) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 84023517546404981246148614) (lf 1144037459110920199) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819316918) (lf 918836586081779770) (lf 12819316918) (lf 12819316918)) (node (lf 107598678076771388835266596) (lf 1022435872064864268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 5903651739295679725588) (lf 3506491) (lf 3506491))) (node (node (lf 188431) (lf 1135019264605519918) (lf 188431) (lf 188431)) (node (lf 14564335817) (lf 1008918473160163404) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 1022418281220735008) (lf 2056395) (lf 2056395)) (node (lf 3506539) (lf 140747555438614) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1220741) (lf 1144013270325116980) (lf 103365904924720) (lf 1220741)) (node (lf 11142328842871013425166) (lf 1008905279020580916) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 102762974726246480931749908) (lf 981902372551442516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 124807858061382) (lf 17114783975) (lf 17114783975))) (node (node (lf 9597698182) (lf 9060679758) (lf 1153035867104346182) (lf 9597698182)) (node (lf 105015642841255) (lf 100063074959414) (lf 105015642841255) (lf 105015642841255)) (node (lf 794715) (lf 9371972930014716657754) (lf 794715) (lf 794715)) (node (lf 3244301) (lf 846764700405596174) (lf 3244301) (lf 3244301))) (node (node (lf 5972893717) (lf 1144040758250029158) (lf 5972893717) (lf 5972893717)) (node (lf 14161584323) (lf 102262635135034) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 1022425976594284558) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 140750106034196) (lf 3342661) (lf 3342661))) (node (node (lf 3557105701) (lf 7516880942) (lf 3557105701) (lf 3557105701)) (node (lf 51132727140427) (lf 8412697194487219961932) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676941) (lf 1022435873675477028) (lf 15906676941) (lf 15906676941)) (node (lf 3408249) (lf 828747000005984282) (lf 3408249) (lf 3408249)))) (node (node (node (lf 598033) (lf 102263641767994) (lf 1153035865627951152) (lf 598033)) (node (lf 3959857203) (lf 963869284357554228) (lf 3959857203) (lf 3959857203)) (node (lf 1108004270019068054) (lf 123152819290196) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1007707) (lf 6493920523659648335884) (lf 1007707) (lf 1007707))) (node (node (lf 10805715085) (lf 9060614228) (lf 10805715085) (lf 10805715085)) (node (lf 8120639541) (lf 8265123229802647207990) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 9298194964217533874272) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 855780695753490446) (lf 3260709) (lf 3260709))) (node (node (lf 3959644171) (lf 1135006070465789998) (lf 3959644171) (lf 3959644171)) (node (lf 1026932878649892996) (lf 9371927876426256826426) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642281) (lf 1022431474555158548) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490133) (lf 6493974572352735019030) (lf 3490133) (lf 3490133))) (node (node (lf 88859811120682653817520134) (lf 123153356161070) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707800064226900869260) (lf 1035940071998275660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992464) (lf 124807321878576) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3408255) (lf 7674674284960909033504) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1384601) (lf 112159112200268) (lf 882806688208945208) (lf 1384601)) (node (lf 64324987297813) (lf 1026919679140855860) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 138546787582036) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153060609606975676) (lf 1153022669072302092) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12013723795) (lf 1008926172358901850) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 1035927977907241014) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752589619408) (lf 1135033558256975974) (lf 140752589619408) (lf 140752589619408)) (node (lf 3309875) (lf 1153029266276384782) (lf 3309875) (lf 3309875))) (node (node (lf 12684894349) (lf 981886979388424238) (lf 12684894349) (lf 12684894349)) (node (lf 5436416071) (lf 1135009369001164858) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 1022405086678351898) (lf 909355) (lf 909355)) (node (lf 3514795) (lf 1153018271696814102) (lf 3514795) (lf 3514795))) (node (node (lf 7046897705) (lf 1144052852273938478) (lf 7046897705) (lf 7046897705)) (node (lf 101553310987325458780586000) (lf 138546787287118) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 124807321944120) (lf 2007219) (lf 2007219)) (node (lf 9060384814) (lf 8560226086891635212320) (lf 9060384814) (lf 9060384814)))))) (node (node (node (node (node (lf 155655) (lf 8926396462) (lf 140748226527264) (lf 155655)) (node (lf 11879653541) (lf 8264961099116549947444) (lf 11879653541) (lf 11879653541)) (node (lf 123159329734856) (lf 117655797940302) (lf 123159329734856) (lf 123159329734856)) (node (lf 1859795) (lf 972878682836893752) (lf 1859795) (lf 1859795))) (node (node (lf 1006739467) (lf 1008918475643289676) (lf 936849883737489464) (lf 1006739467)) (node (lf 103916265447573) (lf 1144013269855240244) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311374549144) (lf 9298140915524447191126) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953199) (lf 140746884349964) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1220629) (lf 1026943869269082208) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1144014369366868022) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 138546787582064) (lf 827491) (lf 827491)) (node (lf 3522869) (lf 936826793993306126) (lf 3522869) (lf 3522869))) (node (node (lf 103364428988556) (lf 102262634922030) (lf 103364428988556) (lf 103364428988556)) (node (lf 7047028805) (lf 963882476215320652) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 124807187480602) (lf 1958125) (lf 1958125)) (node (lf 3457381) (lf 1153022669743390742) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 963869282075574277) (lf 855785096081768496) (lf 1335435)) (node (lf 2885984269) (lf 9371783757939645825076) (lf 2885984269) (lf 2885984269)) (node (lf 48933972369477) (lf 1135032458745249870) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443547829) (lf 124807724646468) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887797105876965343236) (lf 9060384846) (lf 140750643249220) (lf 9887797105876965343236)) (node (lf 31339772698647) (lf 7896125297933001785398) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605901) (lf 9372081014206750490710) (lf 68725718605901) (lf 68725718605901)) (node (lf 3514795) (lf 1153003977508569102) (lf 3514795) (lf 3514795))) (node (node (lf 963853893275631750) (lf 125353252028516) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825606689) (lf 1026922976333381690) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229124) (lf 1022399588314824718) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440961) (lf 6789194534027151147028) (lf 3440961) (lf 3440961))) (node (node (lf 15100813465) (lf 123151745400878) (lf 15100813465) (lf 15100813465)) (node (lf 6107537483) (lf 1135019264605585484) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 1022431475360464928) (lf 7584194661) (lf 7584194661)) (node (lf 3441009) (lf 7231844337501482516506) (lf 3441009) (lf 3441009)))) (node (node (node (lf 188423) (lf 1026920779524898870) (lf 140750240481328) (lf 188423)) (node (lf 62125695688721) (lf 1135006070466002996) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973401623) (lf 117655797940308) (lf 5973401623) (lf 5973401623)) (node (lf 16577650871) (lf 140752723771472) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957263) (lf 117656670355540) (lf 140751447752784) (lf 5435957263)) (node (lf 135801968320663) (lf 1026920777310175286) (lf 135801968320663) (lf 135801968320663)) (node (lf 794703) (lf 1135026961187209306) (lf 794703) (lf 794703)) (node (lf 3195157) (lf 720654011879129102) (lf 3195157) (lf 3195157))) (node (node (lf 10805780631) (lf 138547391594616) (lf 10805780631) (lf 10805780631)) (node (lf 55531042054213) (lf 8412679170193105797178) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 140752723230734) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342663) (lf 140747421220884) (lf 3342663) (lf 3342663))) (node (node (lf 125906229436579) (lf 117655261069358) (lf 125906229436579) (lf 125906229436579)) (node (lf 51132727140365) (lf 9371927886321861476428) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 124807187578918) (lf 7584211023) (lf 7584211023)) (node (lf 3187075) (lf 1153040262198132762) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1187975) (lf 1035930175722176519) (lf 140749300269104) (lf 1187975)) (node (lf 12282405043) (lf 8486484157588052852788) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 125351842578516) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 6493947545257412608012) (lf 2056379) (lf 2056379))) (node (node (lf 14027202705) (lf 138547525812308) (lf 14027202705) (lf 14027202705)) (node (lf 101717107974297) (lf 9298140897932261146678) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288929) (lf 9372081019704308629600) (lf 6510288929) (lf 6510288929)) (node (lf 3375405) (lf 846777894545326094) (lf 3375405) (lf 3375405))) (node (node (lf 14698111115) (lf 981884780365135918) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 9298167921729048674362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 1022405086409916438) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359067) (lf 7674566193072293806102) (lf 3359067) (lf 3359067))) (node (node (lf 8486322021408760414342) (lf 125352379449390) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465223) (lf 1144026463994773580) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 936845487771353136) (lf 958563) (lf 958563)) (node (lf 98964972404782) (lf 972880884343177248) (lf 98964972404782) (lf 98964972404782))))) (node (node (node (node (lf 548875) (lf 138547391594542) (lf 792723700545093668) (lf 548875)) (node (lf 15637815465) (lf 9297978767246163886132) (lf 15637815465) (lf 15637815465)) (node (lf 123159329702032) (lf 1035947767908483150) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007157) (lf 1044959920468590648) (lf 2007157) (lf 2007157))) (node (node (lf 1812062219) (lf 1026932874152804428) (lf 1044936275599786040) (lf 1812062219)) (node (lf 134702591025301) (lf 7527109351664846848054) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241869899) (lf 9298167937122211463254) (lf 6241869899) (lf 6241869899)) (node (lf 9445881521099734106302) (lf 1153002877996924942) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10182981044251920580612) (lf 123154362925152) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 918836583800078394) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892579) (lf 1022395190134030348) (lf 1892579) (lf 1892579)) (node (lf 3473719) (lf 140747018567694) (lf 3473719) (lf 3473719))) (node (node (lf 270363) (lf 112155823800366) (lf 270363) (lf 270363)) (node (lf 13490512069) (lf 1035940071326990412) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 1022435873004388378) (lf 1941675) (lf 1941675)) (node (lf 3408231) (lf 882809990636142614) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 1008905279020367877) (lf 8560118009296671146032) (lf 1597603)) (node (lf 1351139265060618252) (lf 8043699249423435006004) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 51133264076821) (lf 1135033558256894030) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147447) (lf 1022431477776384068) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154255887) (lf 123154362794062) (lf 1153035866970128452) (lf 3154255887)) (node (lf 105015777091763) (lf 8486421108292781178934) (lf 105015777091763) (lf 105015777091763)) (node (lf 68725718556749) (lf 1008926171352268890) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211529) (lf 855768601125404686) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 1135032459483644004) (lf 1253401) (lf 1253401)) (node (lf 175925618933792) (lf 1135009369000886330) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074083391570215076) (lf 1022408384407977998) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 7674638249566820237332) (lf 3547567) (lf 3547567))) (node (node (lf 3422855203) (lf 138546787237934) (lf 3422855203) (lf 3422855203)) (node (lf 6107521091) (lf 8412679180088710447180) (lf 6107521091) (lf 6107521091)) (node (lf 8389501029) (lf 140752723378208) (lf 8389501029) (lf 8389501029)) (node (lf 3539313) (lf 846773497304055834) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1237127) (lf 100064484589622) (lf 1153029268558086192) (lf 1237127)) (node (lf 1450152) (lf 1026919677798547508) (lf 1450152) (lf 1450152)) (node (lf 135804250415303) (lf 1035947767908483156) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 140752723837016) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288604689) (lf 123151745449991) (lf 140753058463836) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 1135007169977679926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523571279) (lf 9372081016405773746266) (lf 8523571279) (lf 8523571279)) (node (lf 3326229) (lf 7674584203072756809742) (lf 3326229) (lf 3326229))) (node (node (lf 12416393365) (lf 837768490630152238) (lf 12416393365) (lf 12416393365)) (node (lf 97926681115941660810297348) (lf 9371909862027747311674) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 1022405086275698708) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490125) (lf 6789095455934860443670) (lf 3490125) (lf 3490125))) (node (node (lf 8412526037914533249156) (lf 1035947767908483118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114947084) (lf 9298167931624653324364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 1022435873809694758) (lf 7449927727) (lf 7449927727)) (node (lf 3416479) (lf 846773497706709024) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187973) (lf 1135009369739460666) (lf 103366441795640) (lf 1187973)) (node (lf 12550856883) (lf 9371927873127721943092) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 126451354222676) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711436586065690716) (lf 846773496364531724) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1812111379) (lf 1008923973335646294) (lf 1812111379) (lf 1812111379)) (node (lf 833265998702641304) (lf 9298167919530025418806) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332555735073) (lf 9371981942711529554020) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522861) (lf 1153022669206519822) (lf 3522861) (lf 3522861))) (node (node (lf 10805797005) (lf 100063074762798) (lf 10805797005) (lf 10805797005)) (node (lf 963880284776317062) (lf 1026922977675739194) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909421) (lf 124807187447830) (lf 909421) (lf 909421)) (node (lf 3539291) (lf 6789194535126662774806) (lf 3539291) (lf 3539291))) (node (node (lf 3288670247) (lf 126451891093550) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 117653516222542) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 1044959919931719728) (lf 974899) (lf 974899)) (node (lf 102258474074119) (lf 936853186835775520) (lf 102258474074119) (lf 102258474074119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432821255) (lf 140750106165284) (lf 77978150488493595035746308)) (node (lf 483371) (lf 7896044232040197341236) (lf 483371) (lf 483371)) (node (lf 6107603027) (lf 1026943867054456910) (lf 6107603027) (lf 6107603027)) (node (lf 8121131061) (lf 15235268796) (lf 8121131061) (lf 8121131061))) (node (node (lf 13624254603) (lf 112159246647372) (lf 107764756742212) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 8043618185729653817398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 137453652033690) (lf 1026938370838528086) (lf 137453652033690) (lf 137453652033690)) (node (lf 141304359002337) (lf 6789077437138304417806) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 810731505810817156) (lf 1135030260460388448) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980091061) (lf 8265060181606887161914) (lf 16980091061) (lf 16980091061)) (node (lf 57731139018789) (lf 1022413881831981068) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 6493929535256949604372) (lf 3391803) (lf 3391803))) (node (node (lf 1812127759) (lf 1026932871938015278) (lf 1812127759) (lf 1812127759)) (node (lf 14027399365) (lf 1144026463994495052) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 1022408385615937568) (lf 1958059) (lf 1958059)) (node (lf 3359083) (lf 1153035863883120662) (lf 3359083) (lf 3359083)))) (node (node (node (lf 303109) (lf 98964972961844) (lf 891816092124102704) (lf 303109)) (node (lf 11142328842871013457958) (lf 9371864822732938641460) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 102762974726248130400632900) (lf 138546787582030) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798679) (lf 140752723673156) (lf 7986798679) (lf 7986798679))) (node (node (lf 79174434898054) (lf 8053702661) (lf 1153049061109858372) (lf 79174434898054)) (node (lf 101717107859607) (lf 963870381587415094) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510305367) (lf 1026940569324912730) (lf 6510305367) (lf 6510305367)) (node (lf 3326217) (lf 1153006176531857422) (lf 3326217) (lf 3326217))) (node (node (lf 5972893719) (lf 126452897808486) (lf 5972893719) (lf 5972893719)) (node (lf 97322144410151951708749891) (lf 1008908577555513402) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563847118798886) (lf 124807187382286) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 7231952420594004721684) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 123151745450030) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 9298122895628379537484) (lf 14698504387) (lf 14698504387)) (node (lf 1024109) (lf 1022424878559035428) (lf 1024109) (lf 1024109)) (node (lf 3539315) (lf 792718202986954778) (lf 3539315) (lf 3539315)))) (node (node (node (lf 598023) (lf 918836587491065914) (lf 7969930285327948841008) (lf 598023)) (node (lf 11879645328) (lf 1144013269855010868) (lf 11879645328) (lf 11879645328)) (node (lf 135804116066455) (lf 1144034160575987796) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496542763149099064) (lf 6493893502061884063756) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805715087) (lf 126452897726548) (lf 10805715087) (lf 10805715087)) (node (lf 66524279136309) (lf 963870383332311094) (lf 66524279136309) (lf 66524279136309)) (node (lf 712783) (lf 9298185957018279116896) (lf 712783) (lf 712783)) (node (lf 3326231) (lf 1153012773601722382) (lf 3326231) (lf 3326231))) (node (node (lf 14564139161) (lf 1008905279020367918) (lf 14564139161) (lf 14564139161)) (node (lf 8412634141899923931268) (lf 981886980865081402) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 124807187431444) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391829) (lf 7674539171474529533974) (lf 3391829) (lf 3391829))) (node (node (lf 56628003282983) (lf 1144034160575987758) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306155323533) (lf 1026932873280389196) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 124807187660848) (lf 17114718439) (lf 17114718439)) (node (lf 3539325) (lf 792721501521838112) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1253521) (lf 1144016568994218042) (lf 104465953423416) (lf 1253521)) (node (lf 12550824083) (lf 9298167918430513791028) (lf 12550824083) (lf 12550824083)) (node (lf 103972048106303450790821912) (lf 8053981268) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304224653501) (lf 792710506405560332) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013707411) (lf 117656804786262) (lf 12013707411) (lf 12013707411)) (node (lf 1414197357163462698) (lf 1026920778652483638) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 123709622460577) (lf 1144039658134372452) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457327) (lf 882809990099271694) (lf 3457327) (lf 3457327))) (node (node (lf 12684845197) (lf 102259816349742) (lf 12684845197) (lf 12684845197)) (node (lf 1035945575395639430) (lf 9298194943326812946490) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 892971) (lf 1022435872735952918) (lf 892971) (lf 892971)) (node (lf 3342685) (lf 7674638250666331865110) (lf 3342685) (lf 3342685))) (node (node (lf 7046766629) (lf 139646433361966) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434513) (lf 126450682986574) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023669) (lf 103366441852984) (lf 2023669) (lf 2023669)) (node (lf 8926117934) (lf 8560181050895361425440) (lf 8926117934) (lf 8926117934))))) (node (node (node (node (lf 1597573) (lf 918833288956182580) (lf 855785095410679846) (lf 1597573)) (node (lf 3959775267) (lf 8486340042399976734772) (lf 3959775267) (lf 3959775267)) (node (lf 14430134419) (lf 1144037459110920270) (lf 14430134419) (lf 14430134419)) (node (lf 7852564565) (lf 15235252316) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476885643) (lf 1135019265209892940) (lf 140751985410136) (lf 11476885643)) (node (lf 9002857884217955877012) (lf 837769593765707830) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332555817037) (lf 117655798153302) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249059040) (lf 7305586271203111387150) (lf 17249059040) (lf 17249059040))) (node (node (lf 118207768879251) (lf 1144037459715145824) (lf 118207768879251) (lf 118207768879251)) (node (lf 139650796044470) (lf 9298077849736501100602) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705812644037) (lf 124803965747212) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522875) (lf 6493947549655459119124) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 1144026463994478638) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 1026932871938080844) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 124807187529760) (lf 2056363) (lf 2056363)) (node (lf 3539307) (lf 1153049058022850582) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1351813) (lf 1144013270459334708) (lf 1044938479454978096) (lf 1351813)) (node (lf 1450033) (lf 1026919677798498356) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 1008923970718318676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783959) (lf 1044959921408114758) (lf 17114783959) (lf 17114783959))) (node (node (lf 1187857) (lf 138547391594574) (lf 8560262136579375169606) (lf 1187857)) (node (lf 105015642841239) (lf 100063611830326) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510272591) (lf 1035947768579670106) (lf 6510272591) (lf 6510272591)) (node (lf 3260685) (lf 855771899660337166) (lf 3260685) (lf 3260685))) (node (node (lf 3825475609) (lf 138547391594608) (lf 3825475609) (lf 3825475609)) (node (lf 13624729795) (lf 1135009369000935482) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 1022431474152505358) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 140750240251924) (lf 3162439) (lf 3162439))) (node (node (lf 6778331173) (lf 8053751854) (lf 6778331173) (lf 6778331173)) (node (lf 44535388921869) (lf 8486484170782192386124) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980484301) (lf 1044959919126413348) (lf 16980484301) (lf 16980484301)) (node (lf 3424633) (lf 1153022670011826202) (lf 3424633) (lf 3424633)))) (node (node (node (lf 335897) (lf 1008908580038639674) (lf 972874282710007856) (lf 335897)) (node (lf 3959873587) (lf 9298122882434240004148) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 123153356161108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 7231790286609372577804) (lf 1007675) (lf 1007675))) (node (node (lf 11879456909) (lf 8926462036) (lf 11879456909) (lf 11879456909)) (node (lf 8120639529) (lf 8412697182392592056374) (lf 8120639529) (lf 8120639529)) (node (lf 6510321753) (lf 123153356292192) (lf 6510321753) (lf 6510321753)) (node (lf 3309861) (lf 7305703364793423233038) (lf 3309861) (lf 3309861))) (node (node (lf 6107389979) (lf 1144013269854748718) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 8412724206189379584058) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 1022435872601735188) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178841) (lf 6789122477532624715798) (lf 3178841) (lf 3178841))) (node (node (lf 88859811120685952419553286) (lf 1135030259721961518) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062963875027697804) (lf 1035940072535146572) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510992432) (lf 1022424879364341808) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3441023) (lf 7969822190140798730272) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1646745) (lf 112159246417996) (lf 1153029269094957112) (lf 1646745)) (node (lf 11363716797751741530148) (lf 9371972909123995729972) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123709622509721) (lf 139646433427540) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153060609606910140) (lf 140750105968652) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14161207443) (lf 1035947770123173978) (lf 14161207443) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 9298194941127789690934) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709555343520) (lf 1144040757645934694) (lf 123709555343520) (lf 123709555343520)) (node (lf 3375413) (lf 7674737325460087685134) (lf 3375413) (lf 3375413))) (node (node (lf 12684796045) (lf 1008908577555300398) (lf 12684796045) (lf 12684796045)) (node (lf 5973286983) (lf 1144016568390123578) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 1022407285701640218) (lf 811083) (lf 811083)) (node (lf 3539297) (lf 846777895082197014) (lf 3539297) (lf 3539297))) (node (node (lf 11342766245) (lf 6863008549512073887796) (lf 11342766245) (lf 11342766245)) (node (lf 101553901350691461298454544) (lf 139646433132622) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 1022424879901212728) (lf 2023651) (lf 2023651)) (node (lf 123154228576302) (lf 1153035864554209312) (lf 123154228576302) (lf 123154228576302)))))) (node (node (node (node (node (lf 548871) (lf 9060614190) (lf 1153049058693939232) (lf 548871)) (node (lf 12416524453) (lf 8412535051706494795828) (lf 12416524453) (lf 12416524453)) (node (lf 1008921229187940496) (lf 1135024762163740750) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859763) (lf 101161714286648) (lf 1859763) (lf 1859763))) (node (node (lf 1812045835) (lf 1008918473160097799) (lf 1153035866164822072) (lf 1812045835)) (node (lf 134702859493557) (lf 1135006070466347060) (lf 134702859493557) (lf 134702859493557)) (node (lf 1008925627905540248) (lf 8412724221582542372950) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358953151) (lf 1153049057351761932) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 46732801122323) (lf 1026943869403299936) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224227824150620029082) (lf 1135007169977974838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 139646433427568) (lf 843875) (lf 843875)) (node (lf 3359031) (lf 8560226076996030562318) (lf 3359031) (lf 3359031))) (node (node (lf 103364831641740) (lf 1135009369000722478) (lf 103364831641740) (lf 103364831641740)) (node (lf 5973352521) (lf 981896874993238092) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 1022424877887946778) (lf 1941731) (lf 1941731)) (node (lf 3506533) (lf 104466222333974) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 963869285229969460) (lf 7231952435987167510576) (lf 1597579)) (node (lf 3288637453) (lf 918833285265195060) (lf 3288637453) (lf 3288637453)) (node (lf 48933972369429) (lf 1144039658134208590) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 124808529952848) (lf 8523817079) (lf 8523817079))) (node (node (lf 13758472331) (lf 117656804573262) (lf 140751985426520) (lf 13758472331)) (node (lf 11437512781245968695334) (lf 8043699250522946633782) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 53332555767885) (lf 8412724223781565628506) (lf 53332555767885) (lf 53332555767885)) (node (lf 3547567) (lf 5903651735997144842254) (lf 3547567) (lf 3547567))) (node (node (lf 7896026202252887867526) (lf 125352379449351) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 21475295280) (lf 1035930175722340410) (lf 21475295280) (lf 21475295280)) (node (lf 9003074085041039229092) (lf 1022401787338113038) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473729) (lf 846773496901402644) (lf 3473729) (lf 3473729))) (node (node (lf 15100813457) (lf 125351037091886) (lf 15100813457) (lf 15100813457)) (node (lf 5302214723) (lf 1144026463994544204) (lf 5302214723) (lf 5302214723)) (node (lf 8389533805) (lf 1022435873407041568) (lf 8389533805) (lf 8389533805)) (node (lf 3457393) (lf 720660608948895770) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 1035927976698888197) (lf 7674728336952530599984) (lf 319495)) (node (lf 925745) (lf 1144013269854961716) (lf 925745) (lf 925745)) (node (lf 48934106488855) (lf 1135024762163740756) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440295513) (lf 124809066020952) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214731789) (lf 117656804573268) (lf 1153049061915164752) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 1035927976699134006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1040481) (lf 1144034160576168026) (lf 1040481) (lf 1040481)) (node (lf 3227925) (lf 8560009904213916385294) (lf 3227925) (lf 3227925))) (node (node (lf 12416393367) (lf 1144052852743716988) (lf 12416393367) (lf 12416393367)) (node (lf 55531042086981) (lf 8486466146488078221370) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 140754333843470) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 1153049057888632852) (lf 3375437) (lf 3375437))) (node (node (lf 125906229469349) (lf 1135024762163740718) (lf 125906229469349) (lf 125906229469349)) (node (lf 51132458639373) (lf 8412724216084984234060) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 124807321796646) (lf 7584210991) (lf 7584210991)) (node (lf 3219847) (lf 140747823874074) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1253511) (lf 102263507779642) (lf 1153049059767681072) (lf 1253511)) (node (lf 12550840499) (lf 981883682330198068) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 125352379449428) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 8560009903114404757516) (lf 2072701) (lf 2072701))) (node (node (lf 7674638256168252850316) (lf 139646903238740) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 833265998702641304) (lf 8412724203990356328502) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510223393) (lf 1035953266137808996) (lf 6510223393) (lf 6510223393)) (node (lf 3391789) (lf 7305739393590442262542) (lf 3391789) (lf 3391789))) (node (node (lf 14698373275) (lf 1008906378532012078) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 9371954898024021098554) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 1022407285433204758) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391835) (lf 720658409925640214) (lf 3391835) (lf 3391835))) (node (node (lf 1035927981061849222) (lf 1135032458745249838) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523106831) (lf 1135019264605880396) (lf 44535523106831) (lf 44535523106831)) (node (lf 958515) (lf 1022435874480783408) (lf 958515) (lf 958515)) (node (lf 100064484048942) (lf 103364831182880) (lf 100064484048942) (lf 100064484048942))))) (node (node (node (node (lf 286739) (lf 138547525812270) (lf 1153018272636338212) (lf 286739)) (node (lf 15637881001) (lf 9371765743541136310324) (lf 15637881001) (lf 15637881001)) (node (lf 1008921229187940496) (lf 119854284357710) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389599349) (lf 140749837197368) (lf 8389599349) (lf 8389599349))) (node (node (lf 9597722763) (lf 1026932871938015239) (lf 140749837140024) (lf 9597722763)) (node (lf 134702859460773) (lf 837769591484006454) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869851) (lf 9371954913417183887446) (lf 6241869851) (lf 6241869851)) (node (lf 1153061709118619838) (lf 5682272792713718054926) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 83418980840614172431630340) (lf 123154228772960) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685107381) (lf 918836584202731578) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 1022399588180606988) (lf 1859779) (lf 1859779)) (node (lf 3277113) (lf 1153049057485979662) (lf 3277113) (lf 3277113))) (node (node (lf 2214780943) (lf 963882476215304238) (lf 2214780943) (lf 2214780943)) (node (lf 14027399367) (lf 112157702864972) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 124804905271322) (lf 1958115) (lf 1958115)) (node (lf 3424615) (lf 936853186164686870) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 1008905279020367879) (lf 1153022671488221232) (lf 7158066364012550996100)) (node (lf 1351139265060569100) (lf 8265060178308352278580) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 48933972254741) (lf 8053981262) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 1022435875822960708) (lf 8523800679) (lf 8523800679))) (node (node (lf 5301739535) (lf 126452897726542) (lf 8560262135479863541828) (lf 5301739535)) (node (lf 105015777091751) (lf 918834387058524214) (lf 105015777091751) (lf 105015777091751)) (node (lf 12839366271999406669900) (lf 9298167939321234718810) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3227913) (lf 7231817309306648477710) (lf 3227913) (lf 3227913))) (node (node (lf 1677910037) (lf 1144039658604183652) (lf 1677910037) (lf 1677910037)) (node (lf 175925618933792) (lf 1144016568389845050) (lf 175925618933792) (lf 175925618933792)) (node (lf 1892455) (lf 792711606386950158) (lf 1892455) (lf 1892455)) (node (lf 3359043) (lf 792714904452071444) (lf 3359043) (lf 3359043))) (node (node (lf 3422871587) (lf 139646433083438) (lf 3422871587) (lf 3422871587)) (node (lf 13758980291) (lf 8486466156383682871372) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 1022408385884373028) (lf 7315693645) (lf 7315693645)) (node (lf 3359091) (lf 855780696558796826) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1368199) (lf 1135007170581987382) (lf 7674737344151785357360) (lf 1368199)) (node (lf 11879645328) (lf 98963563380788) (lf 11879645328) (lf 11879645328)) (node (lf 119311441649815) (lf 119854284357716) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 127558583386204) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5436088337) (lf 123154362794068) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 1144014369366638646) (lf 1515577) (lf 1515577)) (node (lf 745551) (lf 8486529217773582450784) (lf 745551) (lf 745551)) (node (lf 3162391) (lf 1153011674090078222) (lf 3162391) (lf 3162391))) (node (node (lf 14563877013) (lf 98961281417262) (lf 14563877013) (lf 14563877013)) (node (lf 97926681115943860034904068) (lf 8265123232001670463546) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642341) (lf 1022407285298987028) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211601) (lf 855768601662275606) (lf 3211601) (lf 3211601))) (node (node (lf 1026919682161262724) (lf 119854284357678) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939107644646129676) (lf 9371954907919625748556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735119) (lf 124805710577702) (lf 8523735119) (lf 8523735119)) (node (lf 3441021) (lf 855780696961450016) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1253509) (lf 1144016568389681157) (lf 1044938479991849016) (lf 1253509)) (node (lf 12282388643) (lf 8412724202890844700724) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 126451891093588) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020088513050675347548) (lf 7231916387398939181068) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3422724115) (lf 1026938369496236039) (lf 3422724115) (lf 3422724115)) (node (lf 101717040758936) (lf 9371954895824997842998) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332287299617) (lf 1135032458745348196) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359023) (lf 104466222268430) (lf 3359023) (lf 3359023))) (node (node (lf 12684894363) (lf 100063611633710) (lf 12684894363) (lf 12684894363)) (node (lf 1035937878814244998) (lf 9298185936127558189114) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893027) (lf 1022424877619511318) (lf 893027) (lf 893027)) (node (lf 3195229) (lf 846773497035620374) (lf 3195229) (lf 3195229))) (node (node (lf 3825541159) (lf 1135033558256893998) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412365) (lf 119852807913550) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 140749300326448) (lf 811059) (lf 811059)) (node (lf 102263641554990) (lf 1044939577892864032) (lf 102263641554990) (lf 102263641554990))))) (node (node (node (node (lf 1138821) (lf 139647037456430) (lf 140750240383012) (lf 1138821)) (node (lf 3154468899) (lf 8043618184630142189620) (lf 3154468899) (lf 3154468899)) (node (lf 6107619411) (lf 123152819290190) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 124807724630084) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403045515) (lf 112159112495180) (lf 140750643232836) (lf 10403045515)) (node (lf 9002857885867424759972) (lf 8264979114614571089974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 137453651968154) (lf 1035945569556414550) (lf 137453651968154) (lf 137453651968154)) (node (lf 17249059068) (lf 846759202847375374) (lf 17249059068) (lf 17249059068))) (node (node (lf 1237015) (lf 1144037459110920197) (lf 1237015) (lf 1237015)) (node (lf 138551150198964) (lf 8412634134196832010298) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280644) (lf 1022424876948422668) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 6789077440436839301140) (lf 3440955) (lf 3440955))) (node (node (lf 221207) (lf 1035940071326973998) (lf 221207) (lf 221207)) (node (lf 14564270277) (lf 963882476215369804) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 792721501991600160) (lf 1859787) (lf 1859787)) (node (lf 3391851) (lf 8560262110191096102934) (lf 3391851) (lf 3391851)))) (node (node (node (lf 565253) (lf 98964099989511) (lf 936852088397889584) (lf 565253)) (node (lf 91277957880799342247591950) (lf 963869282075787316) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 102762974726248130400632852) (lf 139646433427534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 1022431477910601798) (lf 7986798647) (lf 7986798647))) (node (node (lf 79174434898054) (lf 8926462030) (lf 936857580318883910) (lf 79174434898054)) (node (lf 135802102669479) (lf 1008906378532208694) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510305359) (lf 1026940569861783642) (lf 6510305359) (lf 6510305359)) (node (lf 3178765) (lf 6493974567954688507918) (lf 3178765) (lf 3178765))) (node (node (lf 2214797333) (lf 126452897874022) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 1035930175722389562) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 124807321600014) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260741) (lf 7969822183543728963604) (lf 3260741) (lf 3260741))) (node (node (lf 8338730055520019054755) (lf 125351037141038) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698504331) (lf 9371909871923351961676) (lf 14698504331) (lf 14698504331)) (node (lf 893005) (lf 1022425978070679588) (lf 893005) (lf 893005)) (node (lf 3252619) (lf 1153018271965249562) (lf 3252619) (lf 3252619)))) (node (node (node (lf 204817) (lf 102263641718842) (lf 936845485690978352) (lf 204817)) (node (lf 1466419) (lf 8265105214304626065460) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068102) (lf 1026943867054456916) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1024123) (lf 855762003921321996) (lf 1024123) (lf 1024123))) (node (node (lf 11879456911) (lf 7516880901) (lf 11879456911) (lf 11879456911)) (node (lf 8120639543) (lf 963870383869182006) (lf 8120639543) (lf 8120639543)) (node (lf 1040471) (lf 9371972933313251541088) (lf 1040471) (lf 1040471)) (node (lf 3195173) (lf 6789194530728616263694) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 98963563118638) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 981886981401952314) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738601) (lf 1022424877485293588) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424597) (lf 693636812161368086) (lf 3424597) (lf 3424597))) (node (node (lf 56628540203047) (lf 1026943867054456878) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062963875027697860) (lf 9298185946023162839116) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 62129856913489) (lf 103365905178672) (lf 62129856913489) (lf 62129856913489)) (node (lf 3359103) (lf 1153018272367902752) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1384593) (lf 112159112151116) (lf 140750240546872) (lf 1384593)) (node (lf 1482805) (lf 9371954894725486215220) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584074776) (lf 138546787516500) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153060609606975724) (lf 1153018271025725452) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161191059) (lf 117656804851798) (lf 14161191059) (lf 14161191059)) (node (lf 1414197357163462682) (lf 9298185933928534933558) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 141302345441441) (lf 9372081021903331885156) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522863) (lf 936853185627815950) (lf 3522863) (lf 3522863))) (node (node (lf 10805747853) (lf 102260219002926) (lf 10805747853) (lf 10805747853)) (node (lf 1646665) (lf 9371981919621785370682) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 124804636835862) (lf 909411) (lf 909411)) (node (lf 3318163) (lf 7969786155846221561878) (lf 3318163) (lf 3318163))) (node (node (lf 3825606697) (lf 138546787581998) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192781) (lf 7516880974) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 124807187726392) (lf 2007267) (lf 2007267)) (node (lf 5234868231) (lf 7969930276531855818784) (lf 5234868231) (lf 5234868231))))) (node (node (node (node (lf 1138823) (lf 98964972617780) (lf 1153022670817132582) (lf 1138823)) (node (lf 12550758563) (lf 837768494254080052) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 1035953265466703950) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 127558584074344) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624369291) (lf 1135019265344110668) (lf 127555966140508) (lf 13624369291)) (node (lf 9002857885867424645268) (lf 9371783759039157452854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 68725987057755) (lf 1135024762163953750) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249042656) (lf 7674521152677973508110) (lf 17249042656) (lf 17249042656))) (node (node (lf 118209782161559) (lf 1035953267681312868) (lf 118209782161559) (lf 118209782161559)) (node (lf 139650796044470) (lf 9371864826031473524794) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705812644005) (lf 1044959917515800588) (lf 134705812644005) (lf 134705812644005)) (node (lf 3350935) (lf 6493974571253223391252) (lf 3350935) (lf 3350935))) (node (node (lf 270353) (lf 5637783598) (lf 270353) (lf 270353)) (node (lf 15638143177) (lf 1035940071327039564) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 124807321747488) (lf 1663147) (lf 1663147)) (node (lf 3285391) (lf 6493974574551758274586) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1613957) (lf 837769595174993974) (lf 140750106263600) (lf 1613957)) (node (lf 401455) (lf 1035926877187457076) (lf 401455) (lf 401455)) (node (lf 1761367) (lf 1026938369496236116) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 1022435876628267088) (lf 17114783927) (lf 17114783927))) (node (node (lf 1140973581) (lf 138547525812302) (lf 140750776664134) (lf 1140973581)) (node (lf 100617327796375) (lf 1135007169977630774) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523620439) (lf 1035947769116541018) (lf 8523620439) (lf 8523620439)) (node (lf 3326221) (lf 7231844330904412749838) (lf 3326221) (lf 3326221))) (node (node (lf 5972959257) (lf 138547525812336) (lf 5972959257) (lf 5972959257)) (node (lf 14161600707) (lf 1144016568389894202) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 1022435872199081998) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211591) (lf 1153029266679037972) (lf 3211591) (lf 3211591))) (node (node (lf 6778429477) (lf 138546787287086) (lf 6778429477) (lf 6778429477)) (node (lf 51132458688525) (lf 981896876469731404) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 140752723410980) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 140750106083354) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598041) (lf 1008908580172857402) (lf 8560262124484747264048) (lf 598041)) (node (lf 3959840803) (lf 9371909858729212428340) (lf 3959840803) (lf 3959840803)) (node (lf 1108004270018969750) (lf 1135030259721961556) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072827) (lf 7674512144379207122956) (lf 2072827) (lf 2072827))) (node (node (lf 14026940557) (lf 8053751815) (lf 14026940557) (lf 14026940557)) (node (lf 8120639513) (lf 8486484158687564480566) (lf 8120639513) (lf 8120639513)) (node (lf 6510321745) (lf 1135030259722092640) (lf 6510321745) (lf 6510321745)) (node (lf 3162407) (lf 7674638246268285353998) (lf 3162407) (lf 3162407))) (node (node (lf 12550627475) (lf 837769590141796398) (lf 12550627475) (lf 12550627475)) (node (lf 56630151028807) (lf 8486511182484352008250) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608659625) (lf 124804502618132) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211609) (lf 846764700942467094) (lf 3211609) (lf 3211609))) (node (node (lf 127005875298467) (lf 1144037459110920238) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062962225558880396) (lf 9371981929517390020684) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510795824) (lf 1022425978875985968) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3473791) (lf 828750298540867616) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1646761) (lf 963882479369502796) (lf 7674737348549831868472) (lf 1646761)) (node (lf 11363716797751741530132) (lf 9371981916323250487348) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123159866687688) (lf 1144052852273938516) (lf 123159866687688) (lf 123159866687688)) (node (lf 1139548161054703804) (lf 936853185493598220) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013756563) (lf 119855828041818) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 9371981917422762115126) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589619360) (lf 1135033558257041510) (lf 140752589619360) (lf 140752589619360)) (node (lf 3391797) (lf 891790797719519246) (lf 3391797) (lf 3391797))) (node (node (lf 87971266199692) (lf 1026922976333217838) (lf 87971266199692) (lf 87971266199692)) (node (lf 7047028807) (lf 1135009369001230394) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 792718203456716826) (lf 811051) (lf 811051)) (node (lf 3375461) (lf 7305739397988488773654) (lf 3375461) (lf 3375461))) (node (node (lf 11879653543) (lf 819754093462863924) (lf 11879653543) (lf 11879653543)) (node (lf 101553901350691461164236816) (lf 1008923970718318670) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 1022431476971077688) (lf 2023635) (lf 2023635)) (node (lf 125353251864622) (lf 972865486616985632) (lf 125353251864622) (lf 125353251864622)))))))
set_option maxRecDepth 524288 in
private def p30532 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ee2d881bf0455130e0288458897347ec26184b9182547ee60d84cd195d0b36026804f05993e9675f8f63032a3e927d3cfa71ece065476251f98a0e173431b91f88faf08643eb51f983ae14d23ebc5d10e27195c3eb46a98d521c4a8fbc6170b5a19a632b8668a3eb1c0c375c7a90dd547ce38587cea3e300ec01e918b9aaa36cc13c8df68ddf462c377501d83ae40728f7c219229119ae32b866aa1d70864875513b847e06fc80747d78cd244ec3eb51ed83460ca28f5c7d50e560c9a8e3c42f238d1ba60df86e8a3d3096c13e51e784ce0c3c14e51e584fa1e163c287a90e05478e10a91488dd3187c28285b1047e084c28c822b0f061efc37451d3847e474a8f0c25905a20a9a8efc6f50e3147761c391c4a1f743ec2f951db8fb21bba8ecc1eb1ba147168e28062a3af01b4038824aa3ab102c39051d3842608d28e8c7a90f09473e2e485328d5f1edc3578062a3670ff48d98062a39b185c2d68505053606e428c866923971e0c3df87ce8d9f1f1436751b982a246e23d8c7cd0f6217ca358c6b100c5471e8e3810d23931d7c362c7c70d89471e1c18478a38b1ae435651bf893e46fa8e1c44907d6229a8e0cc49095a2ee28dfc4a509462e6a8ded1bd237e2f342508c5ea37f126c24e8ba4a37b32bc5e184a718a51c2e3df870a8f671efc3d985f28dff1f3437f46c18f8a1b028ddc74f0d731f1c35c51b981c202028dbc0e3010146d61a084348d631ac4086879f0d9144ce03191330ec146ce35787b70ea11b663db86d8a36324bc4988080a1b7436c19351af82aa02028d6c21505f146ae07181a900fa103238ec71d0e5a1db28bac6610c7617543464a7b847e40fa3cac5630e8f03840d443cb879645ec51043cba2ea2a1c2de8a3307960e8c52143cba2ea2a1c10a85b914f614142de8a33150219742d18a430b8a0fc42c187950fb21dfc3a387a10bbe294430e83470a36089c1e551a98e5a1c723c8c7a90f2145d632e85a322ea1bbc10a89591486469e2e991a58162468e11f8238a337466c3e447d78fae1c4c341c6590d0617b417a51758fb245d28d0c40b0f91452632e9148a20b19740ae90df05ee1604882519f81ca103c8cec07f04a9466e3ec871321bd4666121824d2089465e18986650cf946562cb8605093145d63e49174a3270d84299519181ae02da8c7c5490bb946362b1820b05e1462e3ec8720a31308fc195516b8732020286bc66521a60c2c86b827304ea45aa8c3d13300c5434e332859f043e088486947118eee1c428c2c53b0acd1aa635486e48f331e642c15145a28a19ea8bad1750cd1460e31e868a8f9719943e58494a30319940b38497092a167c3e5c60906191a8e35187caa2ff0fc42ef47658fb21d92184c665061145f632b85b5047e19b419587798f961f3439146a58d4a1de2241c0f9025511fe23f807d0905094689d86ee849b094403b824ca2f745ec52dca5b09aa290a8bdd14d14d2117e33281672251116622f85ff08b145e632c86330d0545de32c862f0b921a0a8bac61914a119c630c8670a2e7080c0fe8526a2e3143428881e2a2df1aa43ca8582a2db160c3e487d90f291dae352876a8ecf1f343b3516b876e0ed4017516987660ebc0175167848e17728b2c5490a691e3e3c787dca2c7143c288802ea2c31f443a5c7a90e95457e2ee915d8f961f343d1515ba1b21e828acc6ef0fb21e828abc5c322ab19643415153848e177a8a8c50b0c4216e4293514f87da09042ef46f7a2761f5a353c6a70ded1e3e3df878ea27f084c89f42eb85d6160a8a6c4cf1485452e2c187690f521e628a4c25d05e90bf610c825d05f9451e0a48122a28b17e424945918b261644249514389b2290a8a0c219227f090c11a513d8eca44ee3ec87c88deb1ea437a51398dea1ea43ef5137817602e40118075024944d6078811483c3013c0f0470f80c61c3c899c79f0d6144c6138860b01fa0b22897c33706dd0a7e01e81fd0362073214ac2950bf60a7a896c04f03fe0782895c2b305dd44a620c849481eb03dc07a860aa24f099c1825125824619140925123871e1022890c03b029a020288fc53b0726444a88ec6250531446e0d881caa2330a6414a86250412159a868d0d106e6445e1c6838f07ad0006006800108660d22889c04f2225445602782010101444e0f2802d06e1444602883930101401e80385d91ff9443e0b5816f053944361ce85688daf1f1c36b510983fa4422885c1510351442602781b103c91cf63e2873ca20f100404051058be21242881c65f0b72188433c5101a1fa19bc87fc7c90d521c4c3d782f50afe17ca87ec56f0aea17cc17a90fb8f661efc38b479b80ea12023a6c74d0b061a943cd440b8fb21c4a202c40500f2102a873c5050c3e16c487350f985a20ca287bc26705391496285852486130c1c18485fb0b1a19fa87ac66307621262879c65f0b7a0ec433f85f909311cae353872aa1e30d4401750ef8c3616d433450ed8fb61c563e68714a1d7096c17a50e98a0a439e0df851a8f2f19642e882130d06160c3ed82eb8f9a1e5a174c2eb00f60ba2872c60f0b6619a2871c46b0c56438630a82db0ca1437e32d815d05f1437611f85d1064e1a0c86dc72121b31f643eb50d78932182418550d5894e10d2869c499083e108401750d1867a0dd2867c63f0d25158e03a807b04a915862b0807f0ac5) (ReplayFast.packedGroup 6 0xc3c94852a584ce482c89352a385ae1942950c6a70b054a7e905830aa53b1904305529b8b764a663128524a52f186c3354cf9811e00ba31bc6370c5a33e294ac5d113d54a4e0a18122a523099c18350d18ba64342947c5470a814a3605885d304714a2e307861918e94a2637c87c8a50f01fc03d8488a50b097417b5283829204a290ec0db07b5480638285f2a35b151c2934aafa4022abc90e869523594a060a9848924ff01e40d450fd847e0c9a564c15105dd103e03a840e9577099c14c4aaf960643f455d85f9092a055c5649265155e12b430c85b30cde1f2420581670f262a7287ecac916062aec8d690fd095a2abc1d8849702ae059c54e927da4e61f2492ac40b0f2543f630c866b0f92102c87e8663083244a431e849302ae164c2cb86930c16095c1809254a4f7051409152798ae619ba93bc3110cfd49d60b390d6a4e7186492d527182ce43d2937c7750e2d49b62098434a4d7099c30552698b5a185c3375267813202ea932c3b10925498e19d8352a4c318ec92fc5d50d15497618f90a6a4b716d433452598e5a1d4292bd1d10a2d495617b8a9ca4a702c477c51738a7e150c2c2917324a6078237bc6f70cd11d6e3ad87d2a4a706c42935251866e0db2927c66923420bda926c5af08ca187420984a7068e10d41e4874b0eb1492e2ea863b07220e7c29f52498baa18ec2a2853f040615aa923c123004602ea922c0f922492aee55d84cf15c1487690e8ae8a4870d2439d8062a4830c4c18f523f8f6a193491ec7410f7148ee1678296a45316e49145201a40246b68d68b04a403480487e52398d461eea900d201230548de0aa8488a46b18442a5864ea4670c3c1855231812e02ea917c54b220316bc88050d5868e1194209861d21a948b6189831aa457046c36786aaa45318842925227812e4642912c097016d488e2c58676a443145c3c3c4350eb61e1a90fc5b30cdd48762628abaa437036405c52198b7a19da900c5931576133c89b8ae0a39f18842dc8676a39b437478551b98056048a8d6c4d91575464e07c8122a28b184c236864ca27f116422b841d024544de20c8492a2030d1c28b50fd95aa135455d50eb88d6193286ec0d70171434610987828fb30cdc1b847cd8a9619323e3c0150d551f16233864c8f7f195c8e647bd8cae440205ac04b016915c62b890fc8f6f196486e47b58c6a464a3d7c66322891ea602890d08f4f141c900479f8cba43aa3cec507239d1e6610591b88f2719748d6478b8b8e44fa3c0c04d226d0be632e82f88a2f141428b410b8066042a299c5070a65070601a81c0869700dc1a54349806e0d221a6c0370699029601880a48237011408d410f8066043a059c0430165076e02381da83b3011c0ec434f806e0d3a0eec04703b90436019810c86cb01241b2436780920d9a1b1c04906c50da602483688a6b141c29a46e78f9a1b9a3aac7cd0ea91dee3e687808df31f6437c43358fb20cd23a0c7d90f151c1e3ec87068e6f1e7c39b46db8f3e1b6a35ec79f0d791cd63db87348dc31edc37046c78f6e1b1a396c7b70e811c1639687048ddb1cb4376475b8ef61d6a3c1c7a90f311dde3d487a68eeb1efc3de47018f7e1c023abc7bf0ead1dbe3df87828e3f1c7c3ba473b8e3e1cea3b1c71f0ec51d4e38f87528e8b1c7c3a246b58eee1ad2399c7770f251b8e3bb86e28dbb1ddc36e472f8f8e1dba37dc7c70e6500563e280148dbf1f1436f45f38f6a17ca37cc7af0be5160e3ce8582866b1cbc19a42638df2098a35ac6fb04c5018e35a80628d671acc03146ad8d5a018a355c6ab00c545962e0850722c90bd632e82f485ef197417b42fb8cba0bea337c6570cdd19b632b866ca1cb195c87244918cb6124228cc5050a31146e282851a867b014419e5147809a451a8c8c04b2321460e3309182a24b0134892521783fa07828b9c50b22e544d601d9134a25f01448974483809a120a894c6632251449e3329126a23707f488d511f8406447a886c20f2219078e02781e283cb013c0f241e7809e079a1b8c05106e10dd6028837486df01441b7436d80a20db21b9c05106e51a3e330868e8d1b198434646918cc21a42345c6610d151a4e3308692a19f198486741cb807a072a24bc663092d12563318494861b199418644938cc6124a24cc663093119ee32f867a836f14440db40bb809602ea2a2c50d0a8904960268124824f0134093412b809a04aa094c04d025102e602580b8816f012c05b40a9807202a208ac03b0229048e02681228a4f142c293452b8a1614aa2a1c50d0a85150628685408a7f143429f41c9807a07220e8c03d03a1073601e81cc839f00f40e74355807e0d521a9c03f06a50d6601f835886af00fc1ab435b807e0d6a182c66506090c1e33283068617199418550ef8cae43ba294c50b0a5114b6285852c8cff197c33f467d8cbe19f233cc65f0cf119de32f8676a3ff012c8ff51fd8cae47f28cac663232945c602791708d43068c7eb40158d42005205ac0b50132026c2d0521580c6042c36286aca4274184325902ea423091c11f89f2a41f27dc1218d04a41b0dc4287833f0c15482e2cc8221043e182c904c41b083a00ba8e3c13b006e471a903d01920460a947b752059fd241c4192903ea407061c0c08091015148062e48534a3ff03648ff433d867a0dba8ffc09b016d47f632d865d16b1)) (q (ReplayFast.packedGroup 6 0x3bec4938f0f223f080c8c249278c9614544935113866e0d5a1b5c0491e0620dc2278f0b087e011c76a836b07260e3c1c691091e1e3c2477d8ecf09c614546a3842b1e19351e003805300aa11cc1a688d38e6e1d8241bc0471daa0124781911f1e1e351c785883700fa01fc1c681271df603c4746842f11be192c1778eec906f351c78580491e06011c76a911f1e1e04ac0da802b01e23a34291862506ae3bec21788df11a6192c28a8eed05163b3a291c1b5008e3b549b58eed0c96237c41b842f04f23bec767852306ad351e0248f0302920cfa0dac0491e0606d422ac14908a7113c19fc39109090afe29e81e4836b06d47648145008e3b540248f031a8e351415f833f0a7a4dc4091433f808e3b540248f031a8e351493d802b005203ec0f2845300fe0dc215fc1b51d9205140238ed500923c0c6a38d4505820b1415f82b52262114c09241b5808e3b540248f031a8e35140da8453067e11541608ef888ab01247818d45036a351c0238ed50a7a4dc4095845388a6115430541b5808e3b5488982bf036a4ccc9798eeca6670c948968ee2a22707fc10088ef9dc60c9477647d98d8a042a19fcf0b008e3b540248f031a8e35143ec8efb067e442488f8ecf0a563c3c28a88d311de119c493433f867e0b0416282b52262049219fc07d00f60dc4889833f058a4cca9edc20103c944d60a19134860b06c40e4427384e6087c18253838c224e0a90ec0e324394f6606a9224a7af0ec424b53d58632433a9e9c20703a11ed628387b4a7a30514092513da27a12429e7d25b279b45748b353cb8cde48e4326523f8b8a141c2a6923ea79348e432853c78e821f229e2c41908ad4f0e3518668a783153c32653bfa3521f848aa53858b620b6c0df9384a77b15242e09166a777081412553b9a7021932072c0e504954ede8aa857b05e94ed638087750f6609fc2138650a767459c9d8c64f275f1dd43d253ad848e08aa9d5c2db23d14ea61368304a2cf16ac8b350e9868e43a21dfc3bf04594e9e3258434a4034c6412c9200a74b498c1a9833708ad4e8e8e88768a74308240e8539f87320d6a9cec2590df14e6e2e19320a7330fb42f0539785ae478c9cad1d5064d4e4e330863f27230994305538f848e0c9a9c6c21505e94e2e321860aa7131f7c3ee91d10eea1464327923b837248ea9bbd3770fbd1dee3bd87a2a61b4c343ee53878a9e4e1628c93810c9d4e0e2a78516a7031dec3dd5257a4ae1f029bfc15326fb038c0d4537b8dda1eb29bcc26b02220a629bbc7770bb94dd60b3841921e94a9633292a48ce312a43385373857a451a9b8c0fd01f6182a9b7c0c5014a1aec39683e706c54cd60a4933487c310bc075810e87b30f842c583d8a6db09cc10f830aa69f0de4199810d269e0d229b5c14704020ad417653698062032c35553678a6e11341b853658b1a167c1ee5363873e15a29b0c6250a591b563a286d4a6bf10bc9aec33306914d6e0828279085e0a6c52653598baa1a4a9aad3550ad14d5e03f92e8a6ab01ec240534b82a606a293fc15324fe4d2a9a9c5850b260f729a8c07d03514d3e39d86cca697054c24347c78a9232623cac40b0e420ca2350c24709b61e543e3934b20c20e6c20680e30d411e569a781a30f2a3ff426f90048f2b136c3ca534fa0b6137c832515f8b4e457a9a6c37f0d5d4d2e26d84e523563f5a3e3c0e5233a103211dc5a70437186c33442178712176411a823b042e086c06287c6a6931ddc39353478c4619fa1eac3d107aa168295cc20f25714d1609d80eb088e046a388c1ab00ae016437187110dba076c170854b03814d0e138826b05d94c5e0699316a68303fc305533f81b202da99ec0eb02194cee104802901ea0a4c99cc51f03994cde290856aa66b113c0925333857e182a998c37709114cbe2908356a65b03b4086532b8d8a0432365c6dd0d954b4e96980a4801709e408586c90d7a1b6c052800b038102ce04280b2a65314741ab5327811e034c05b4683a1b2102c34153258e461c8438a90d90d054c8e30385fd05954c8632e85e90f061c643ef86828bd317a42f7931fa2aa4c7687682f4a2bf457c337531b840e072a98cc25905a209f28b5c03f22d500468c380630da61d1408d801106c54c5e04780a8a62b4c5462c849f18994c5625484a319514c4e20c845aa62310d4987c7550f754c363ba864ea61715b48aa53098c5a18ac56c53078df21ee23dec25d0f794b7696e8326a60b472c28b53038bda0bd2980c14d050a0bc297fc3871c854bf671c8dcd0a62392297dc42d02194be61588128a5ef01dc03a82f0a5eb0ac4979c14705dd4bc630c8668a5df482422d479d8c5e45dc3c7879ca5db086411c52eb811e02da974c07d05dd1f661c687d8a5cf1bd411c52e5828a04a2971c0d501714b860ca8ebca5bf188c18882670cf2163418552dd8dce1c8a96dc3ef17614b661368319257a1a3296bc26d06320c1a96ac5af25594b4e35e86c8a5a3096c17b52cf874a0f3a966ca71037e3342965c1190c724b0a964d20b06094b1e0e9823aa58b03e409252c385a24b0612c82a8a57f084c946468d8c7e0c6434652bd8b2a0c3295dc21921bd43de31190f6a5730e7c2b552b7837e187c28c52b584b21eca959c5750cdd4ac6312860aa55f06fc13e52ad868e146a955c32325214aa61879126a54f28c41f78a40a523) (ReplayFast.packedGroup 6 0x3dbc0f48029039a147c30581011f5a0ae40a892f383123f3215cc1e905e1043e0f48dd51bb2043c9799023056a0ae480c81f103d640f499c9008a5e7043ca2f8dd51bb207bc0f981fb2032402481e82c528d5043e0f4810f2046051c9795443804200641ca91b6821f03c4793805d03d203a4014802b03de07cc0fd9019201240f40f2853b206a4cbc819810f00fa05240a290391f9a10bc9a783b92885043e0fd903d03d200a40f7901903ca14ec81a802b03e640246ea8dd90a724dc414f932f20660ccc13b852f01e23c9c030805d01d251a481c842f021e1b0c39e8367087e04a2a34c02b03e640240fd903d265e40cc1cf9469090951ae14f9370a8d307a421f946920464bce97982eca8d303c4793806100ba07a407480291baa37640f781f303f64064804903d03ca14ec29c852f206a4dc4199829f06ce09dca33c7d90e7d517e979902303de40641609030a38f06a426d91c6a5e74bcc81e945f03d237546ec9467056a190c80c933903d64022a33c14703d20bba979c1e903e207ec80c9023056a4bcaa2fc1e90052517c81e81f103f640649fd9022a8bf09dc0788f2700c201740f480e91baa3764a2f93710c4a159c1c9839d073e0e6481a9037207240cc217810f0d921cdc9af9465878240eaa31d45928c302dc76c545f81e203ec0f485f50532051c15c82eea67303f4014937105064ce2a2ec1e52031510e09d802b28ae03a408686cd0ec60184a2e847308f210fc16e902306da40d42238f6f01f2051ca218faca8bb136c2779037080e0364a2dced928b3063c0c58f6f01f23eb2a2bc42f28ab0d4c81952b184ca4ac2198c02b0662049421f8362a8a70cdc1c68352811b02140468e6d28a305b47d6544d81960f0c052400989d211cc3af86b90d8a51347939415021a3eb4004816d1cda032ca27c3c5014951360bb816b1cda3eb4a25c0cb078a50de04380a48e5b1d443a7872d0d7250dc1bd8362a893083c040544783363b62a22d3710249510e0c48f6f25f240c2a20c0f102490ace15982ad0c1550fe101903ca87b18fc347543b89ee40faa1cc20f05e1121e1cd84f5090d50de00680a4a86b07bc0f59023051240229a6c04926990a2e00c802101010a0e14582830c1550ce1bd83e507f550c61e380a4a85f01d403c8488a85b01241999242812b083c2b34093812602542d0532f87324cba182c1fd06091ac601986b0a85700cc09d83870d6150a6199853106c9509e0a492c4a84b00e406d8080a8471af405251c18c1e19a2341c2150d0546fe19d8358a37b46fc8de91c1095212ac5cc51bfa37e46f2a10c0ed283f10cc9a7541d885e1b0c08643d181be0f4404a80a8845f03b413c810a845308a42ba822ea66f0e6499b429f8a3e0a7aa0dc1ab008e1acc371823f03b1506637181daa82f01e403b8357005a0732a0ac0ed027610b48e4c10d239211caa09c0f9228d1e6e03c879aa82307ac0d581c0a81f083c1038526a4a30e349284d59806e0e0c8c34d519aa214c46ac540d888e35e2a05cdd5064a37daa04c09722c5501e0608d3ca80b17646d254039a9a04ec6d34c638a9a318aa00c06b00ce12229ffc15527eb0e6c24453e98a1a4fd49f4834717c22f762a48bdca7eb153c2a58bdb068e31b29f9d3f31c660e0472151d9a7ea47646de53fd827e04dc6ae53fb856a07929fcc14f09114fde06880c31a791f1e285850d193a1f1c64a53f583ea07c46d753f387120e1471653f1818e033c68c4c41988231129f7d3af0bb937066e08ded03da37426e0c1f903e237029f6cd59088e352264cc07d00fe0bc264bc50b0a1a324464c854f192d4fae1f2844317d94fa6285850d18ea4f9e633854918dd4f965d18b9f0a962e729f1c2d7140920de2858511106d4f869f08ccf0a9e33629f0c54b0a9a334237ec40b0df9360e6c18d7d04f2352a9efc5151b414f7639b86d29883142c2868c410a9630fa9b5c5fd0c0a1434287836f08b948862198a4c9c23394c726864b1c2146168c284ef09da391a8c2ce4109d638fa899c5af068e488288fc50b0a1e0d5a77dc2cf064d3b561528d648a4700ec2914ecf9b7a358413c8e0c9d1b1c5417b4d478a16143403580690ac9249e6d885151bf9237e26c8bfe906f081c0e648239b36364c13c8d4c8fc707fc0f1452381e602448b1436b8c4219fa149c16502c200ba0dac5c30c4e455202ac393223d001602280051d49014e8998472800b011c76a80491e0606d400282b51dda014c31284551e160a4c1c9838d1e1e015477d42938c4a011c76a80491e06444c77d911f1e1e0156325892711be3b3c21782931d19014e0248f0300a611547854053a26a3a340238ed5000a0ad477681b500923c0c02a842f1df60e340294055808e3b5441182791d9e0a7c28f8f0f0c96237a029d1351d1a06d40248f03066e014c8894005836a01247818837089e3c2c1b591851d1a001477d833722261894029c51d0a463c3a002d1851d1a0dac0248f03106e113c785843f008e3b5421787e3000a208c0298d470a260a7c767827926d63bb2029c04d09ca138c7648f09028a038c040911503fa3bb413c8ece800b10bc21f8007000a014c02a8277021e1b2436687370ec60d2423983b909b613942718ec91e124cce0718406a30b0dac0248f03106e113c78581b5008e3b5489a8293051a18947678eed2226))) (q (q (ReplayFast.packedGroup 6 0xee400880e900ba1ac41bb802b207251541bb802b1baa37641bc8381206a40dc9b381dd26e23f3407fc1911edd03d600880e900ba1ac41bb810d0d921af4011802b1baa3764052800d010e02147d68ed901f2040407f8f6f0c1603d481c9367206a0dec99f903681eb03a402e86b106ee0434019802b01ea40d429b836e80173c9c005903900c310b481d4011808a10747b7400b9e4e00ac1cf903b086640cc994835706a6144c1dc839f00c24024793805d01d237546ec86d51ede04bc008815302aa3f3481180c7001500467938dd91baa0e7c36a8f6f025e0ee403090090046008400c80290516121424480bd2412100c81b80110c1603fc9a18fad2046021c969822e802310fc7938f6f025e0114030803300ba00a4300844d0c82191414e903503ca51c41bd920707ca004236ac14926e20b4e228848485870e7c8e340f586fa0b4a057c3e728c10186793806100564cbc29c903280c33c9c0308f6f0daa10741618fcd028a02bc02e80e90042006407a86b1206602f40409111073a40d481b9465269d1b566ea8dd9027604e481c9023267214ee228946a883b00a40158049008e107481a901902420e4c29d83708a3f0124358441d8092011c81a814d20310f86067813700ba03a4011842f0d62010ca3042c380c23dbc15cc0f9051b06347d640af80c23dbc0158377057240d407a9033070640e4227836c80c3018481a839301ea40cc0578383070240e4141d037051a07760a980e3051502be030903507263c9c0978033005200ac057936703ba01d414181c9039609ac88e42838046008400c80291baa3764161946b0542482414182ec83bb006423a9110815f00a481c80af0391073603a942501c639b41e19036815f02bc28f85131e4e018481a80f5206610bc097804500660174011801904ee09ac1f082990d921cdc8c3834f017a0ee488880a902a239b40638fcc815f018481a80f520660e4c793812f008a045c019805d0052073413b826b07c21b0c36486df230e02f40579119053214bc29d85f92032481c08181dd015a51d2057c029039a0e4c0158dd51bb2159c29b8283083a0db2030cf2700560ae40309039015e51ca1a6c0cb206d02be223812f008a00cc02e802300520ccc21782d307c209dc0e68513069a1cc437d873d015e1ab2169c447008a017401186c30d921cf48c380af86c602f4057946080c30ae40308f27073e03d481986d50542045c0108019005202f416980808dab0ccc150812f008a045c019805d00521aac39e86d50e76079417792068e770e7c2978367087e121236ac2a1022e0b4e0aa81e1240d0ae61bc80f520650186793812f008a00cc02e806120720e7c07a903306660b4c031873b0572144c1a68539886640ea169c0230042006405e808102a63f34060946085870e7c022805d01d20554145946b017a10fc91542b98052072a087c11b0daa0d9a07ac02b265d0186014802b28e64d1436886c5025e4cac1f0851304ee073202ec02903d201840878f6f01ea408c0f981fb201240f402e8393073e0e6481a903920660b0c79382b904ee0b4c0e6851326550b0e07a902303f640f40f9900903de40640f480291baa3764161405d81ea408c0fd903d03e640240f7901903d200a46ea8dd900ba0b0e99d853903ca0b0c818532b885e0ccc9a293dd0699017602e80f5204607cc804802903d207228e3c1532849017601580f5204607cc80481fb207a4cbc8198f2703de40640878f6f00c20174074827704d64464297853b206a0ccc15c9039238e10fca338366a38f121423ac153051b06447e64271805207840f1827127150a2623a932b0ebd03d6144810f1ede07a401580f5206a51bc13b826b238e0a347939439053a4cbc819943505730ccc030805d05720f8421785130d921cdc1a65439851a3c9c8e3946f04ee03d481a8289021e3dbc0f4802b0c4a0adc81982b9286b50e481c428da38e51bc135828903d200a46ea8dd901ee0a34a1a860b203214e40f242b9888e018402e83e1085e1b0c36486cd0e7a1cdc3b182b908e5471e0148289238d234e4698472a8e30554176546f85120ba28e3c1e9207a07c40f090188a7b471c7e642bf832a3b620a6c53b03c903d6144810f1ede07a40148dd51bb251bc81c947101ea3c9c56482e905de3f3413b826b053a01f40a6903d03e240640f2853d0c1604040c48fac829b043c7b7806100ba00ac9979033085e0f843668763029a068c239414d805610fc1b640f5851207a40148dd51bb2053407a82ed286a0afc80c547989de51de81b838f06d951c6144947105d151d69128ed8a8e317e42fa8dd51bb20a0c312900903d607d480c8055207951be14481e92873055417742b980c207a4199836306ce0d2429783ef0ace0e7481b4289851240240f5946e856f0e641ab42898542043c7b7805d01d200ac15c8643056e191480c81f1207a51ac81c9471206a111c08d86d10d8a1beca1c827705123c9c1f09473a65e40caa1cc06103d200a40e685130a4240cc199834d085e3c9c0a69438a8e30e4c1b842b9857240f40f8946fa03251b61579030a8d3035405b42b9a8d20ae2a35c15528d551a66ea8dd926763c9c150802b04ee0a0c172841d265e40cca34903928d70e7c2425469821e3dbc02e802b07c21b0c3679345206a517e1c9836c857337546ec8271021e) (ReplayFast.packedGroup 6 0x4602a8fcd206e004409a9039001201fc03d943b091101762dd852680230044005cf2701e63eb40048077001500460d08033008a002402e80e90022023410081fd0406408c804903d04f20e2490a401180221b4a046c033008a045c004805d01d2046c04692070d76083c357838920790046019805d0022461c0579032811b01547e6800900ee008c05b8ed9032a02347d6816d1cda513c81d40af801201fc015838906f640f481a836f0abe0ada02ac00900ee008ca314011806e0e048c34009801203cc0788fad1ede4bcc004814b00220a2c0798fad01e23dbc06a82be802300240788f6f00f203cc7d6800b80460654a30400980ba03a401080191e4e002c81e801100aa40e41c580af0012034c0a280f5206e038ca21808120660e3c217851f206903d679380552072018405780d3028a0024005903d00aa40e41c580111e4e0174074802100321ac408680490086001c36490351db21cdc06a8081071a40cca32834881a702bc15c8fcc8013015481c8f2700c202f405780210032002404081451f9a0304063814c8013034c81a800b00aa40e400880f50886002207ac07d01a640d405e80af001640f402a90390716004479380e9004600a41ca90330666507439e80f506ce14c40e69019016e0ad476c90230182192c29e40f580aa40e406984432069002681e9039071640dc0678fcd001240ea069c0bd015e015481c8f270046018407a811d05160e3c81b80b701a503d60088f2701d2043405e80af001640f402a903907160044010801900561b343b180f520660e340408147028a408c7e6864b28f211e207ac0bd001640f402a903907163c9c01580f51f9a0f84a3b40f5815e02f40a281dd051502be005903d00aa40e41c580111e4e0174074802b1ede01140579033085e1ac407a843f088e40d41b681dd871e40dc0d0c0cb018a053673693271db103d608686cd0ec61b0c367838b0512046c239864b054206848118ac91f9902be7b78045001640f402a903907160044793803300ba07740a68fcd00c203d405741dd805610fc2239035071a0db20a6c00b207a015481c838b00223c9c074802103ba40d41c6814d1cda509481d8151085a408c3258288829b077481a838d1ede0114005903d00aa40e41c580111e4e00cc02e80e900560b0c8118151051602f406a86ad0d623b6435c814c85870e2c074864b0507018414441dd9ede015481c80111e4e03a40ee93450da21b14030810c83bb3c9c005903d0022015481c8f6f008a0e2c019805d00520a840e681dd1cda4c9c76c8283206e0f9c06283690e8a018a141c02b072a0f4c1a941dd80520a840f082a11ede0114005903d00aa40e41c580111e4e00cc02e80e9240e0d34a2182e7206e09dc0659214839b14bc298945c829b515c04280ff8772029207ac0cf09de014a069c0c51db102be81b802328b24cfc76c405580aa3f3407f805501f2060202ac0f5206a01547b78045001640f406990370712054c008805d08920f94057839720660ccc1b1873d26d239b40cb9450815f008400c80ae81eb01547b78153004200641c880af81020354a23405582a6008400c8055206a0e442278081034e120202ac0f91f5a002c81e80d3206e054c0088f27006601740108019005601548198397284a020473680bd010e4d3435d80a507720d4a02fc08701964714a26405581f23eb4a32942120750046793812d00be04dc097813b02723f347b79039204603e47d680111cda021c057903308a640d41998055206e034e1cd81dc815f00ac6ea8dd9072e0b4c9b88357090a189409082ec80ab0f0ca2686bb0e6a0152008cf27025e3dbc09c9023027640e409b8fcd00be04b4005903d0046008401480db284a0e441cb839b206a40cc81b8333015e5194008873f0df6015629c834880230ccca148365203214bc9fd400b9e4e00840058011026e04ec7e682c32071004600580210032004481c839f05863f3402a808101a6516a02ac02105863f340a480fe8023002c0088f2700ba03a400c8061021a1b0c36486df0e6e053414183b901ea40cc1c18d5926be0d3c1a490350a26004c1c9911100aa159c80c852f03b607341a6c14502a2481a141c00b1e4e0044030814d004602a20e6cfcd01824bac76c414d80ba03a405e80df285640da07ac0e900c2043436687630022017401083d3207640dca15838709d202f4067847322d63f3421f81451ede111c928903480173c9c0088e6d001603d40e6903902760d34074805d00560a0c0a6841d0d620df4226c36d20690d3602e80e906ee0e741a686b0829b10fc736800b01d23c9c07a81cd207204ec08686c30d9e17ec2fc85f505060a2c08e8f6f0206046c22e82a1005248940a68ed9240e51640a88fcc850703a409d810d0d92004402e80bd1ab240cc28e856a839b004402e80e900420064015839f265240cc0e68f6f025e11d404080bd0d620e0414141cd873e004402e80e9004200640a48081017a0734358837908aa40d20e6c0f91f5a021c00c839f00420524040805f026e04e47e6902303ba073406a946b206e3b6421f844f206a0ccc9b740f59e4e37546ec80f5025e04ec09c8f6f2072408c29d937081eb39b407a80bd083b02fc76c8023016d03d6736800b01d23c9c008805d00561ac41bb80f5077210741c19454883b3c9c736800b01ea)) (q (ReplayFast.packedGroup 6 0x128484a49d5848e452c4ea8ccb17d20d1c250904aa1af099c1ac91bf06b600b4229807d00fe072c895829693ab452c28282470a9e275432d93a320c64e7c825834721ad27562a78bc5068e1ed43b787a522ce171c4ea53a38a0a196c9d1514b848e32ec5ec865b13d2171c109914aa747128486bc99d27062e526ebc2d726ce0c9c39587c2907b20f45428cf11a0e0b6c0df935520464f4c804483d848e16ac6eb8dd3107a435c2a78ccb186e4e0c4fc50d7848e40f49d09009037e29b42678a46907b091c6e98dd70b5632ec4f49383184d0ab69d1849083bb0c4c0ee82ac861310ac81442ad86264db40e782ad150a33c40df935520110ab618482471f5a40ec80482ad107620f486b848f14d90ab61238fad037e33d416d9023064e0ba415682b10e4e0c2c7b786f513d208440ca82be83bb099c31181dd061551c62e385dca89b51341458696a297105425083a51bd2452a878c5bb0a4a43c4293546f838a00ba793c42d1e4d365e37a85ab0b8e084c3c182bf0326365a353c1990b061a9c11c54678cb635fc8a5546586720d4aa31cfcf02d63ca2a30c0630ea60fea794d0431e523f3c21684f7208151768218f29085a4102a2dc62b08ce1942a2cc22b0a8e06e429354578dfe1c8aa2ad44115120b445845451829e0452a27c54f20f5452e8a58490a7bb15349ee544d86261a5a9dec5a50a924ef43bd92b68e831d043d05443829204929aac247047e27d2840d35509253e067c08449210141ee2a68cec9e73422479c842f20f5510616d82d7141d50fe20a8490a61f4c3c32647cb8f96167c24b53a986260a2a867d3a90b2a433aa1dc467211150e631485c10a9a14d491e864ea86b16ac116542d878a0472a15d167275e40d2a14c7bb0cb610543d84a0d85b62832a0ec5dd27f74ebc32653b3957e30d431693b2839b184c0e653b3957e30c461a8c2d05ae184c2e0854d276543c60e290f0988b189c3188c44a7bb459c9dfd16f0f414eee2a785a523a21bac3bb87b5045a0f0c2f053b1841e0e4c2b5470d854e08d437a870ca757151c2ee538b84864d0a04cd2310176026418553858c2e4ddc9d79366a707174c11f8213268d4dde2a782d28c6718cc86c840b22aa15ec8a45373a3ee1f2420590d90c2e16b492782f90bda15ec8aa536f8b5a185c28c53678a9e40d2985c6270c1e1c8c39086a321b24c2c33442d38b8e0b4a9b1c3b50526125424b8421076e00ba9afc1df036d0ed620f83b5092540d63169034a6b300f4038803b00de0bbc14a53558c0a16829a6c19d09f9441e2019106a6734ce4334534787524a84946530d8a9e4c340da5345841e15aa9a1c5c30b4a06d42a793768dfb06fc97c86fd20314d062d293370d524be299fc23f042647ea99ec68d0b2a13ba99dc21923ee4ce68d09148a3f3152c8fc5337837e08549d6532f8cd21f242058633229215ec37b518f8486463a995c61f0a9e4bca3d7c41924c919f633e858b0f5d4ca69d885dca5f716c430f854f25e64e0495b46f78dee455210dc21b23421e7a97cc25b2719318e2a78c62a5e70b54316864ea53f199494f52c98cca4b2222ac38308a90476065811c851304ec14452d386f250b2958c61f2709482e332920aa41b0144906512d8c6644b21a7c619069d0bb62d382ec85a7169c1694271a2e209c294cc20f26c517a61cf93548aef15dc2f451798b8645e204fc38b013d11d60268474845f04e4117526d8a164ac291ac62924690cd62848334a4d70e5c24240dd81ba4eea91fc315268d0a0e1888282890f054c24352178286510290ac209266d1ed62d293828b97172c3da51c981f64dca059c0bf0165471e10281ca8f4f051c97c462f8c5e1e9a17ec65d05f900160218004a2270e3488951b7872e447a8d7c63b26b145ae0d89216a25f0e34897511b807a446a896d3bf2291449e12188d2a23b090c8f5823a89df0c649d4426b84d613ba88cc5ab18b5444638d876b092140d616b864ea03318549d54e6d8dea4a326ecc13b2391234e9ca879e8adb15b42ba931e8e7f0e7c244473b841646ba398c355004e02a2396c20503911b7e3d88709054d1b56157912c8c6b0d4c02e83568c030e6c242453d8b7a19fa29dc045026a1aba29cc1c92532072a29bc04f005e077c091451f81da04ec97d409f8282192c23c4007806e1cd435780070691027604f809d0b4113be134802e88eb05148db445591a60d22229c66524d5113616d91f7247248d220ec16302be458a1f0c1df0a810dae06b80b4869f12b4936434d87460f22176c24705cf496c8ae85de85a7090c2ee42c3871e0dba15fc5c704710ae628385c122dd0a2e2dc836a8507449c31181dd8b1a19fa0e6c63508ce48fa0d0c1bf20110536097933c823b50cc1f2872c821b051c15881228203461c3b0847681eb1ae4a1b40d38c9609e4528406180560db2005c515187d00260058f6f01f23eb40048077004602dc0cc8ed88017002c004807f087e01ec030848520710236080934080c3002c21f800900fe00ac223844c80ab0f14008c0850119002e0059023002201547e6800900ee442c27c903e8017002c16780d3207204d408b800901d2018408686c30d9e046c07a92070c9650fa07ac2cf01a640e409a8117001203a408d9207040640f41c5828281a701547e6801109ea0024057c07b00ee06a2046c0bf0149) (ReplayFast.packedGroup 6 0x184c1a3936705fb4e043da408b83ba0bf434a921107c2022c5bf89f70ee24f5c4078be68ee31a545bf89f7138e33221f0c69507c21c46662848d899e30c21f0d129193e1354618408b8d2a09dc1f0848d27ae022c259c9d3099e26b2045c5c704320ee434a921109b64e5c4e386ef0b56171c10c865d1afe1e4c7da8719081612cc37586f50eee1e0c39087730ee250d4115878b22ce022c19387112845271e10c86952422057495d92b50e320cac37a876c891b0f8434a848d1336085449f89d32252271c26a89ac927f10540ae84a1074a444486f448d87c21a54908848d2252203c5c984d51769203e2e38219101d24b60e98540891b171c10c8695242212345e1880f901e1bbe0cc818d0dde08e2436c28d065606649738726901f16a42e382190cba35fc17c87190dd61ddc3c19435077b0ef42ef448d8b8e16ac246476d83260afa246c15d1afe086432e8fb5091a4ecc2c143e187c24f5c34a8b590d2a51ea1f0c695130e171c2d5821310da21ac90894730c4a0f841da849726c6162c0e286a7a6c224b429343e18d2a2c744c391fd16b2105425083a528ce0e942508de90d4d0bf60ee81570d2a0bf45bf89f7241e08643c987190dea4a3461a42fd82ae1a54309876d02c205941da921105fa1ebc93285f9127e27cc4c3880f101a271c9cb87930c56119c38b87750c9a151c87883e0927f48440ab893f16f608643c987190dea4a34618493fa4ca17e43d783b902ca05840ab82770b8e24fc10c85c724220be438c840b0dd61bd43bb872122ce0c9c0fd9462927f4844309886b10da2d2c2d5862b08ce24fc8788547283924fe5b78d970a9e4fea17ec69524221db41da816502ae0bf44f98987101e20344cd85ab0f260854135871908161bac9dd87210456279c19381b90c4a2f8a17ec3b502ca055c34a82fd0c4a2f5c5bd893f127a0a4c1358793038a102c390832717c70b3c14b817305352f5e31283b502ae171c5f1821905f21c6420586eb0eee1c84195819d0b5608ac0dc8bd697c7171c31283b502ca21ac4368b1d052609ac2db8213038a443c5eb87a123b64a345964bd7a2ce177c2a383ed0a5618d41cb84fc85fb0ed434a835905fa33bc5f18347209640cc0b981751e5639bc21683c5209213cc82342fd8c26055c2e38bd728e60bf416b83e10bba1e8c38a8792a8e751cc58e548188020d5a496c39906a50bf65eb8219048624b417e4bd78b5216945eb492d84861c6420586f50e420afc0c9832c85fb08642e3815705f60bf42f6932907c3151c2a7854d125a24ac57b8ceb052618fc2ea83e0a8e748045b7476d82ae1a5413b92110eda0ee4a398b59198a274c3c982150b56171c38c86eb0dea1ddc115946303ea459aa39d21102ae4ad419382dd077209dca3d8793042a1c6437586f50eee133ca39547b899e2cb2a39cc31135a518e3c585ab286a171c15f822b002217740d586bb0a9e1b640e052b58e461c5426787931659365e5b78b7b289a261a3b6c6952422055c3b68b5913a608643c987190dea4a34609476d8d2a055c90891fd28c612841d293d3256a1da43b6872323520cac0ce879316f6365c4c35463899e2e4aa26c5c72873153c8b353b3a3524aea95ac7670e2a4f4c3c98b1ca4030d1c98c4f638c5a4ad27afcdf52401333666684cf18710ae62db87828497082c12541dd8572077275fcebf03363d8a75dcebb03363d7a83cc0f902193d9e79c842d086641e2762cec503363d9a74bc19103263a5a79bce9527653cd679a842b1e6d4ece7ae819b1d7147860e991e09d2b06440c98e94a2ff3e840cb8f5c9e5300248bf42b98d2a484415c4a0d85d2283481242b98572057c79482ff063209348bf824d1e4d45fe0c881931ede3b64091807524493d6e2e2917e9d6f3d6c0cd8eb69d2706440c98e929ee306447bc4f298572058c126947328c53b6e16b8d2f83ae50e2583cedb031e3dc215cc6951e520c64a26947d05710bbe03b807505dd0ae634a8f2906325134344824d0cca2c1c133830b042216342cc82b9051a4ecc0d380b528f60b5c6648d0513ee34bc61a547b960625c45728abf1a5f16ac2e280b10cb634bc9a353b383023e7c0888113032e048c7ad42b98d2a2c1c3448687049a51eca40832d0e4e1c8437a948315920804107854127664a344f989d313de196c1d485ab0571520e0c08f9f0222065c0868f5aa90306740c08111021a06340c88f4aa8f73eaca3d81991f963b5c0d380b4a8ff15342ee544d849a0c3c1748a0d1f562c1c8948495084204ac0cb8f6c960f283419387270dea0ba41268fab205606642478cc5289a274a506ca0d150e0b445834a0d85ae28327d7cfab091e40aa794c24d1f5e4a440cb818d1ee244d47944f27a0763f3427b816b1e4e40e2a3ec495092e18242cf830aa8f706347d5547985b6408aa3bcd0528eb33bc2a58cfa99ff153c67f54738176515e0c98edaa89b084c15f53d3882a4f4a9c3c5a5270d4f4e1d28490a74740ac814842d1e494c662d2854f26321ed2156c4a105594c663bd85dc83bb077434b514b821a048c08982988ddf1bbc195512b8b0a164c1eb49d585a24c64a2b832686730ce41ac41dda89a09340ee483d84160bba156c61d0b4a153c20a8347074a0ab428b41dd83ba055c1898167107a0a0c311853d0cfe161c2d190d713aa33c46638be5068e)))) (q (q (q (ReplayFast.packedGroup 6 0x945be923f150a0b6c9aa865e9023086417c47c583120aa208ac1dd011600945be83bb0f0a045454282db0cbf234c4fa4115a72e2c141328be50c46197c18a828b0cfe33c42c38347049a33c481991bf273e182c81e864302291e1604586968e0b0c84818451b8b6e184c0df834720321e1428d45438c261c043ba8a6b04fe19442168e0688df106430541158a9633f2083c4a1259d009608a802513aa022c1dd81070e0900b6309802c820f1a5c2de82a10c2609342a182db04b6449c40b8811102a16ac54f89e90c42160c0dc85270a8e1f14237810720551f163d291670b8a26ba2c1c215045647d480c45438b7a184c4ae85c70b56160c53683b10f5e297c3158467150629f431085430ddb4fec8b345438a8e1534293852514fe0c1432192510a85160e2e382190b06459c3d187152575160e2d5865d0a8e153c53e86210a4e06e411586e50dda102c52382f5075217bc2c147058776045401289d501161a5c382878985b62912382c95d146a171c9008a7d0b72188451a85a90b8e086438285dd0f461e843d6871523b61cac3c982bf0e5b062c19547058a8e1534293852514fe0c14a2986430a851b4e309945a88df184c36942fd8c2611bc13f842d08660bf432a446f8c2611ba381c5c514191b4e380877504fe10b432a446f8e061c148e887c30f6a10ac32a4439868e1ed21ddc08b26a90c260ab9128822b022c34b810902290a061ab83d881bb4d841a080dc822b022c4ea8025048e1a5c18a81148393055c24b411584ca188c08a8297037219fc2d1828b0cba184c126903b042a374c11586e50dda1eb40dd89e917b2171c2ef83bb22dd06ee2a78788822b188c33f85850516093481d8115207a4e7c95c9033085640e208ac547289e190ca368540821316f491f40dd8c26149c14d8547020a10e2016c62b0f8900964ea82a101161a5c30981dd10e621bc43a8247144619cc33a8b7f144a0b6c54f8b71004a00b406e810799324bdc8c6940f22423cbc1788109020e06940a381551faa3de482e846708de10bc08d904b0da604548c3855b0376418c290900c822b033c063905707a639d2016c02d01bb0934815402d90ea326497b918d281e448479782f1028e055482e8467085e2d34825864528a6498c22e4025811607743098b7f144a288c16d8a9f16e21a5c33a8673048e21d443889d51b2e00b40e485630502081406e872d220e0954012802907ba069c08a83b102d205fa140c613153e2dc42d58b2e8393184c5128a9f16e216ac0e48b2f03720c141409215205a15345bb86430a8226242df935304260fb4115937b0bbd0a061ec902709e60c220e4c17527ae3ebc5ad402d93aa022c0ee824714462dfc51282db0c262a7c5b88d970d2e19d433985ab10ea326497b918d281e448417881a5028e055472d80a302fe2cbc0e4802d004a00a40b487af05022d341b6842d20a211247bb4b2f8c26149c2a38b2f0f4a1c043ba86550c9e10b42f6827e9cb7375c739842d1cb5375e0ba8dd7085a3c7c78a81891e39375e7bb8fd303123eca6cbc1dd01161a5c33a86730cbe2c7c2508b5b1b2e09346eb8de982f205cc89a8fcb1f5606247b64dd79e4a4e8c2199027076a29726cbcb1f10ea326497b918d281e448417881a5028e05546cb81c9005a00941a980a91bae0f1c7e881911ee5375e737842b1ce5365e285852d24c60acca2e4b2f8bba17145974d7f80f615aa3c4c5ab0a321e243b786ed0f4a08ac2bdc57b0bb93416375822c96ff022c34b8315144510e698784389507153c32687c123a21ddc3da85e106820fb41eb4a238116077434b86131506289416d8a23153f16ac0df854f270e14642f691e49507022c0ee86970c4614f458f828b16e21dec59742818c260ec43d78b4d082618ac23386510f821eec3bb87550dfe10e4140834103720f5c2968b2f07da2dc42e285a50a9e176a506c3f10bb51dee2e2854f0b4a0d1c1f887b50ef6176a4eac08b03ba275454f8247141a51045078a45a72a4be2506c697062a091c506853d0516188c57c944105d2283c0df854f20de4e848084a0d842a2ac42d5828b15f2153c1a387b50f121dbc37687a5286a17841e2909f273e42524eac08b0d2e2a0c52286730cea203c309808b03ba289412389d503722832522ca8301161a5c0ee8a450c42203c51292fb16e12a0e045869703ba188c18a8a44941b0b5c6eb832716e21c94293877514192916407853d163e0f84511c28b16e128362a3903492b7171c37a87770f16256c8b349f78b4a153c9f7932a930f1bd43bb82350bba256e0e9928e90db0864121939505e91db62ea863b0a81022e0ee808b0d2a21b45bf8d05150e085412392f90e32102c37a872106561db44fb486d92b621b497c82db0d2a102c3909211064d21b634a8317141a055c34a8b7b048e09344c385c7042621b2506c95b05b61a545bd8247062e09347d690312046283479392f705624894749495b8d2a288c4ad815702ba29124adc6951506091c10a87930e32102c37a872112b60caa5f3c0f30229256e541876d12b529ae30993b494bb0e5c1a94a4594d644a452e84d514892f8e4d6824318612f5e0cc8eea96df12849e94a0d86362832045c24d01152d2e7b38f351e712c761d48490938f3b1c0cd8f68927f0644194480f848e4e5a3b9c24706551dc610a893e87c3) (ReplayFast.packedGroup 6 0x4ac93982e901761f543958e9506511fb611f89568fd308fc4e746f986322abc16b92730faa1cac193823f0ddf273c36bc4cf1351142620a8b1c859318b416442c78e560b1a1e6c5b3074a0f32164c25914d5004e0128013059218644c2824324b6084c3e886f5251a2caa11bc243046d0b261649181059214242d3831925e21f4437a86d712de091c109928d15791b5e2d392f10fa20b4436b880910161e2c4ac46d78eee169c12185c70bbe059c36b947d07e20c3c52146d782ce4f5ca3e830f14650b2628486d724e61f243b286f90dde2744251841505911be637782d1048e1be23c2c15709211be61268959061e40c2377d2730fa21bd4121824d2086128c95f8c108daf186418c824d0dae2b8c4b7824724b6084c25185c70fa245f437a8a5e8daf0b4430c86d712b2091c92d830f0faa1cac195828d9e520a3236bc2d10c32090c2e386d714d20c3c92d82130faa1bbc3958fad1e52462236bc5c70486169c30c84a3082a19bc3e887c90faa1bd43b2872b13aa12442c08239032646222bed1bb07f50b264b78a4702ae2c744d542c7846e2dba0a1c18d16dd004e0128619002615f416782db05ae0b740a182c90dae169c37587910eee21243d792650bf218242ff86f90f0a46bc34982c70b0a074c29a898104864ddc169821328b22da23c2c7770c321a243f4897924b61f3c3ba802d0f0a151c2a7898112fe14fc2dd92510a491fa63bb86f50dd60ee4121821328c51be630c8a9324b61f3c3ba802d0a8e153c2a68a99153616ec292925122e50b2630c82c90daf1f4492d42c982861ad416d82d7059114d62e0854d0c5214d2164c7770f0a1be43bb87850fda46bc5328adf061e433a0a1c2df05ba0b5c16d82cf0cc20b2493987d10faa47443bb872b10de1b5c3c28247130218ec195895f12e609343f5894d0fde12b421c826512fe18949369363083210847b881c5024a050c14d46d78eee169c12185c726ee0b4c2ef85590a9a1fa436b91af16320fc459346d78c7e1ddc2d382430b8e177c37a86eb0d12256c12185a71632219443186d690df0b2416b92730fa2212654a863f0eee1e145a9897b108f17544ad47e9951a0fc454742c985ae0b6c93987d110de0b248c083190fd2252c3f3878b861e49d2164c86f0eee1bd437582df05ba0b5c16d82cf0b4e090c2e3937705a6177c2ac854d108e46bc3c5863f04da0b249ea8a470b2644dca138872908f1ddc2d385c70486177c37a86eb0d0e1a2418c895b0f17090c2d3884710922ab436bc3f904261e2c356822b0dae5042437c2d710dd21ce12182d3049a192c820486f8eee169c3c286f90eee090c2e385df0fda46bc5de83f118191fb634386890632256c56f47858b82289239bc63d27891be64e685d527aa259235ac16727ad192651185de8afb0094284c619075b21bc92d426382ce51f20eec1dd0f9d06be23390728027009426d8785077221d41d6826300260b7c16e8619094610542d3866f0f9e1d5c5bf87d50e561f243b287d10eee1bac3f68247035e275424841af848e16042bc83a9286a0bb48b380cb0ab25182009c2df05ba0b6c30c84a3082a169c33787cf0eae2dfc1dc87c90eca1f443bb86f50cae4ddc16982430b8e06bc2a385590a9a192c32485df092210d421b834101da004c5b4929b14390eb643a87850772009430c85a7094619bc3ea872b09b6098c16d8509075a055c523824d1296091c195830f05190eb630c85a7094619bc3e487650f9e1d5c3e887770dd6105424885810af20eb41d48247286a0bb48b380cb0a9e156432583fb0e6e10d2284c2df05ba0b6c30c84a3082a169c33787cf0eae2dfc1dc87c90eca1f443bb86f50cae4ddc16982430b8e151c2ac854d0c9619242ef8435086e0d040d7849102ae03b4523801314124a6c57841af8b8e105425185810afa0eb41d481ae84c721cc012421781da042a009c63b0a8e17542a081d30b8e098c02180c5042e1acc28480130d6a1be25bfc033006e10ea39bc7510e6a0d2a131c5d50c764b1c2a04237831a0cb20d7c2db0c32169c33787cf0eae1f443bb86f50f92195c9bb82d30486156432586490bbe10d421b86f9069603bc37d873704c61d3c0d783fb018a08da541c7d50e561f4437a8a82969b1534314864e90eb21d40124b2f8b7614a2541c32d14bf064c11c4a2387da4d323c2c02514461e12523c26d06324af49ea4a239446009251ac2db064d1e1630c85a7094619bc3e487650fa21ddc20a8b6f092215e41d4878515422c3418c91af171a28962a69166944718642d384a30cde091c3ea872b13ab0634195487585ae21ce30c85a7094619bc437c7d50e564e3a40ac319219d1e163ea872b05ae4e3a2ebc2db22390eee0c6832883bb09642a1408b8b8e08542d5871908161bac37a87770e4208aca1a92ed0bbe1774193832b03e602fc0088389027a4712012c1dd011600945c085d71a0e0eec6858785042a16ac54485bd25f24d0438c8cf50dd61ddc310822b0372149c2a3886f0bb90eee0ee808b004a2e042eb8be9077620544fc486f8b8a30da40aca890b52171c3cf87190eee177c1f88c368f0b090c4fc470587e20d322ebc3bb03ba022c3c283150bad197e32e825d23c618e487d45d7849a1c1208ac3470c3a14141d284a10b5247443a587832202175c1e44025822a1e142de81dd0116)) (q (ReplayFast.packedGroup 6 0x1952570c5a50a9e11b43098a8d0f821ddc172c8871321044e132811305ca0a6229fc5d50a7d2a6e2a78a81955a221e121947091072ee44c982431106221c045c08b25751df6009877d15012a4e1cb835a95030ab454984bb094e11b434f8661139e2a6c31f8ae10a1618842dc8a8114ce0c54936824d0fd240e4818847f285e1a2422580b5288e3dba570c9cf196a068c5708a67062a2c4c2868cbd0ac209343f4854b1bd91d363a6834c96270d1c2d7863f094e11b43098ae114ce188c1329393082210d43ac91d122024ab42a3854b037232f414b91af0baa0abc2a04ae185b61e543cf4a9b8c262b8454687bb0e2a478a549c2ad0ee232aa540c2db0f3e2a4c38b477d9502091c23684a707ee068c278832b0e561df2540c013055a2a6c54089c88ddb17042a686290dd92a062d48a8107463022556c7a30f421eb438a91db0e561cb2540c5c7101e2b6c31f82150cba2a0465485d512b61c64393897325421cb254dc0130ee20ab2540c5070b824f723d5c2db224d0ab615687ab162a12ec58947ab855a2a6c3d584bb16a91eae54d846d055a2a042d483f71a0a091c6cb87ab0d4a2ab26cbc5df0b8e25ea682c4bb15370ab454d8b4e97c31dd45a68b5e855b1a7c1898815055928ce11f85c70bbd0b1e01f803d0a590ab634f8313055a0b1c1458a32972b068c1964a339466297e25d8bbe9467184c25d8aa71776153ca1585c713210b1e189861317922aa4163828b178d1da62858b948d4f51bc35342c78a9e50ac2e38992855b1a7c18982ad05160b1a3aac1a31fa50b1e253846d0626184c25d82c715c232d431682d70b6e0d1c32887c10f7647443aa92ad087a06e40df810521ee299a163c3f70ed20b5c16347698b522b7412384390a9e1dbc3d285e0858f0fdc2d4846d0c2618b41f086510f82091c3bb85df0b8e272a156c76914be28cc34f83130c26196c20a82c708ce0ab45748cd1191218b416b834717c20ba49668f5f14e12f8631e890b121a0c4c3118267254a4a7c0af8163049a27648b1823f21ae40ca156c4670cb6184c15682e9163a2f84643cae7153e28125f0cdf507c229bc12382c90f0f1c9419342c7882a184c1638ae90f0e33425cac45304ce106c94f86a702c607149044769a7521a7a156c26726b2188c3b482d7055a2b9a3b4c6130c46099c9ac82ad15ce241c643863d25924a7c344815713ae2dbc697876912b6333a156c3e1055a210c56981570c7a4a7a3c3c62d05ae0d1c9888650858f10543c38ae70c5a091c16b86130ca21eec3e18767058d1e1e30983470f0e10e25bfc6550ca2153c3168a9896d31f0c39591ec963b0b6c9f14b018b523d6c5914aad834613c254dc4cf16452a4e30987570eea195432885470bd646d42924a8d8c5a4a8a541cc99246d2a0654084a709422d3a540cb1509362c4a4fbc2430b8e27da52fc4a7094228ce6538adb07c232aa512c94b0f8a19aa4cec99d172a288e10c91a6943b0ec41ee4a098a8e00b24f8c5b524b608fc1098d050fa127568808347274d2736322920a930b133c5ca497987ba52041ef45718cae097431c857121fe19a24b9c57f0bde0bd2324c64906551ade00a86b692df1bec3a7434b8a2a0d2a4afc039007605fa4acc4a3287d21be13392328d5f0e243574581868e0d32284c2132759050e3ea872b0f921d940a18328804b0e2420a8b7f0922160411c8235018a07c40128193065a050409c8436804b105424885090b020fec11c875100861aba009c0250cce004c34b419f87da0bb2009c025002621bc0cf861912b219ac3e887c908160a3466189f10cae086440882f502ae17bc9eb8be10b66125c1d087830ba630ba4acc619095a128c5f08cc327ae055c3c9894da342496a0cfc61910ea067c4e7925b0f92102c3c981572252271426a89a88d971b2c085419f8c32067c33587c908162044370c18d22f9067e256821910ea2534150865724e61f443e487d50dd61bd4205872b10220bd40ab85ef04be067c9eb84970b6a0e848688b8e833f08643f485b52312056c193822d033e08ce0c582dd014a4bb411986bb0b9a1b840ed494d8c32253433587c5155d2536557894b92961f142ba91c09297186416b862d04ba45243e2871723821dd42b884230ca121d630c87bd89461ef433548738ba61e0a387c5a70cd21f5439587c9081621cc3e842e18e1e0b82439c6f50e59109632684250f6921be00980250c32169c33487c908161f54395824713aa1e4a432c04f00a21512396c2430b8e204439692ec90c71704a3f484982ae1e4a3e2c7d50e561f2420587cf0e160b5c316825d250a1f1419447bd8f920a36205876509464412095c62d0f79004e012801302562de41468319185e133c424428d8c32496c3ea872b051921268c08cc2851b2c044f8824d047e462419382d115020c3c146412b80260094095861924b61f4437a8983047e084c9468b288daf1f3c335412b8026009409591810dad202e11f92be8df30b6c16b8a0a8daf04ac37c86d68fdf0b6c36946d7a4e61f54395824d0fde128c36b82db0fda410a36bc327047e1b5a3f7ca670fd228d237cd2730f921d943e7877525524a4418782110b2a055c37c84a3082a12442bc90cf0d262abc31e82d70da6271411f8a828df309343f4903082570c6437c8aaf05ae059c24a947d2252125c210830f076e) (ReplayFast.packedGroup 6 0x128c8af854d24c22d7a6cbc30f267935fe23389c28c8f37a43238681011637d48e78d971afd37d653a8cdf0f5627726f6c6130cd6470425185a71955191e0848de90c8d2a763098a9d24b537a630987bd1956302492d89c90fa2090c10c8e6c9baf188c90c4d97899e365a6e9ccaf232e2d3a323c647195d365e51d86fd182935fe53086fd194d341640892d112a913be16d84ee99531e9c7cc482d93860864416825124b512463098b4308ce1242643cef303363e2a5f0c2db082618ac36987bb16ff1c5432e825b162725cc3d84a9f85b61e7c36989c2953b1f1456d4a958c26496c3ea872b152a0b6c87e86ff8dfe272254acb7f14c12a3e4be8a19047e28d2383c70715b51fbe5a187ef143129966468a1b89aa306a4fbc23f251a2ada441c16706324a42417c15727ad20b64e1823f251a2ffa3c3c23f251a3022386c7750eae184c21b865105be042a383c4cf156d1bfe26789a48df32aa416b90fd1325191e2678c1a8b074e0c60d449196ca2a5c335923915190bf62828cd4855b10543b386a316de124493c8bcc84ff2a343e1872b0651087e942926f1519022e009869f055a16f491f808b013a0a2c189821f04fe0b6c25d8b5509de273a10fca7116c20b6c27789d8813b16f491f809d043e0bec13f84bb05f913be11f88d285fb191c5aa42fb8626205210fc09d0b7a48fc5388cd1043e1bf45b0421fa59a0c4c277821f13b209340e7823f201102762de923f013a11b413f82fd05f6160c323c6fd1969160e23682e90c26105424d89f7155d0bf62de923f0df20ba4189824d20da408c24d87e885f7184c5b58a9d16aa141432d84150ef909fe53384b71481027637c8613195629c46688ae90cb61054282862d04b21df451684670f72322481a92350c7a151c66c85d50a82074c36f408b8d3e16f491f861305fa188414583130c8e022c236809d0b56091c10a870705b6096c2c181b90a4e151c32a87c10f761f0c37587150dfe1caca1a82fb04fe0cbc0518157020a06740bf470788da184c37682470c7e12ec53289530baa256c39381a30655027623686130e0e0b6c12386ed049a0274814902b09362d4c925848902a6068c7e5409da81e2a0c17881510ea9022e34f85bd247e0bf4145831301160b6c522869f0b7a48fc17e862105160c4c04582db0c8e18fc04e84630d3e0a2c18982470c4209344be870d1bd24e8a386d40f2602091c309832728ba1c9c392868912b62f8204ec24701160b6c32386130dda2d7c2ea850b0cc2093404e90292496122403a815302923f2c7b680b5031e3b5a04ec5d50c7e142c330940f15060272045ca6114320ee44aa8247105e20b4045409d85e24c0482e814702a2375c0bf808d811a02740b4464785d2191c38682db148a0b6c23686130f0e2a545b48a8c8f0f0b6c23686130cb6105424d84b71c0e2a3c3bec77d15191c3638384bb101e280a383ca17096e2842323c2e9163a191c3838adb101e2d3a383ca450cb62a5c3168259048e150c3c346479432203c50242fd8d3e16f491f86471106286c17e84bb14c60b6c89389ca85fb1a7c3238883143611b42de923f0a9e12ec38682db04b60bf4383470d8b7a48fc309854f0e1a254c3d287a304321dd438a93030c99286e23685bd247e2a7c50d8c8709362c4c5a84c8785b616f491f8c87062625fc126824320ba2a0c8154c87849a091c81d4a1b94c6286c24d8319049a091c8214a9f8c26297c23685bd247e2a7c24d8a17062613bc18c859f049a254c12385c703464c647e79041068248749a54a9f8a9e0934123905d0dd2418a441c69f0b7a48fc4418ca7153e2982441c6470d3e16f491f8965110629bc16d912713ad29161238a4491071a7c32389650c26297c44147078e0e326454193452191220e32d85bd247e220a5bfc4cf1475220e2d2854f0a0a255444182190486171c3d193190dce0bac1a083a107be028ca1a49658b7a48fc4b28a9f16ba2c4e1898319049a091c8184a9f8c26297e16d8a9e92cb196c50c8a6f062613bc28285a512aa084412185c7268e28ea323c69f0b7a48fc174864712ca11b425d880f15ba280c2a7825b05b60bf4383c707211127de16b8e0705c925964078b1d0c26321a323c69f0c26191c23684bb0b7a48fc4fb8add12ca280c2a785a505b619549d7888693ef0b5c54687c10f861ddc395870d25f6272c1218b948e1b298ca2689528e0f4234374c73f073e35fa323c5bd247e15bc6538a6115b627dc4e4456f8b7a48fc309865b082a1c1c32383130cfe17d42b746478c2628645ae8a9726560964282862d285115be323856f140a2b9c37489668adf40d43e087b90eee220c2b78a2c8c8f2c742a3854f0a9a191c57389d714de333c12c82430b8e17542a081d30dbe15fc3864707963a297c189867f0bea1c1a52fca1916ba2a5c5bf85050efb28b43dc4707963a1c1c32a87c10f721ddc441856f145a2b9c3be8966945b18b49ce456f8a0a15bc44389d691072554537877d8b4a221a383c5470a9e15345738a6f199e18b454685d50f72150438391e0855b004c3be82ad14be2f22172c65d04ba18b49838a8c855b0ab434f888309760b945168ae1862a0a2a172c2ad0d3e220c25d8bbb15c22a9c1728a2d945a0b6c893899085cb2eec2d2854f08da184c311831504ca2c4c3d282e496271dbc3ba85192476))) (q (q (ReplayFast.packedGroup 6 0x1c745b34771979e0a2c8368cd719320d1c1ad90948e3b32c40128771179d150e045854316c2009458a85a9169e0e9432d897d048e09342e382131bde0bac3d18b008a8715b42a1808b004a0c543c3815d0e3a341451789930e32473c375933f178d1e1e18a89c914c208643cf87190dea1e1a2b6c08b097215b238ec15d16de1c74682456d849a40fa2a1c69f004a46f412690650973091c11f89d8851b1a6485042379e8a432c21790b2804b0a3448587ef0fae08dc58e82e9097219643138919004a286412c85430fba45542e8897c804b12e448c86270fae08dc58e82e9004a184c12e86330ada1ee45468423063e41d2502c5f9092526961919068923308dc3eb8a0507762a5a25cc23713490a3654e84b9051a1f5c11b82e9163a009434c89190c2641c483b82ff21ea10645bf4a9d89720a343eb823705d22c74012869912324dd464746d794c2133451d44b98fae1b5c54e86d7004a12e431387d7046e0ba458e80250d32383c709861324b6175c3e785cf059228ea54eca9d15b51b5e3eb823705d22c7401286991c1e384c3098a7715de3394658862d04b2128c20a87b30dad246621f846708fe422a11bc919046d2f8625190a08be7173c8aa456d8cb217ca11bc7d7004a042434c8237087e119c23f925c846f04245f087d70c2608dc2b687af168515b631387af15a6323412e856d265d2a762668ab6846f00945f0823709a204243eb8a9d195d2f860128b67004a1f5c5778613021228946724b138b56454a535c65d0e2a2c4a516c5d122a924763e490d903691f5e3eb8be114d6135c3138a5713860b6c3db47d797c22474535802514ee0b6c51680250fad2f86084891d804a29ac146891d15d2184c26b8b7f8c4e32342eb85cf17fd2ba634c847f191e29dc23382db214e422c84e92f722160ac417f90011f3206247e2491d851a2466535882f004a247448c878b191e132c65848df94ae0eec5a147d78c26323c5b38be114ed0a3614680250d3229ac23f86130642429c2338c8d1686270c2da87d6905f135c46f42f9a4b63232146c02519ca2d9c012861324b608543e4840b051a0be44178cb091db17444764a6b8f5e242a516ca7706260a2c66b89df267e08fc96e4a09848e4d0a4d2c02512cb2d9c53b84ef13bd0eee3138659077515fe38b857e8be715dc2f987b3235215fe3ee93b687770b6c12d83bb14d615de2bf857687770b6c38b872507764b42485c0251216243626c84d11811242e65884cf183923b62e789a491d73bcc0c98fe88baf16d437b456f8732447a25cc4b919c908de5a784d116cd088e1cb8488839b116c22c841b06dd06ce802908f064a419204ec1991de500962eb809d0366073411b856f08fe2c7417480250c26088c20984671c0a380438387ef8626059c879470794321df454b45d7813a06cc0e6823708fe175c31ac65d163a0ba4309841308ce18ac3698e010f760b943d8825b140915be23f8b1d05d21a7c7098e0f2116119c52b8ad312ca32320d9c09d046e00941d8856f226e06cc8e792190bf212640ab863508fe088c2338247049a418231ac47f0c2619742eb841308ce18ac6828e4b0e2e1dd43d9802d04b6153c53741b3836600941d8809d046e15bc89b847f0446119c38383190fde1f0c3958a8e84472d0c47588ed0d6906ce01283b1013a08dc2b791370bae119c179847f0b7a198438386890926125c1da90810bf2055c0b2867f02ea0f7c1ee8d0504460e5438b81b30c6a1dd45044707848e093482045d794ae1eac4e1456f8d3e44dc2b785d702ce4b622ebca1916ca175c4be456f9bea169c8e087d10f9e1f243ea86f50eea102c3958a9f0e5a255211bc09d14e20b6c0e68c89046e1eec3694237804a02740e6847f1912119c11b890d121615bc5b086b5862649d22b7c1cd191218ac209809d14e2184c5bf423794e20b6c34f89d9182e422c05892f701723c2a0e6c7af00490276084869f004a15bc11b809d0f5e073435a847f16862a5c23382d7023232a484541cda2ea07340b39290839b2d0c59181cd16bd1bfe2a6824322bd08de012856f046e1bfc1d88883226e2d0c4be8b2308fe119c12180b1239a418237fc90b121a1e2c5b046df8c7a1a3a323c079233915be01283b1226e08dc6eb809d08fe091c126906520c2119c2168c8d13863cc42d38aad207e0a149098886846f042434f409d804a0ec408491370d3e11fc6448467049a276411f9060804b1a040458647077208dc38380250dfe105432d8b1d05d2184c04e8e0f0ade29d44ee8aed1a5e18b412c8a2d0dbe336c3dc81d30baa40d431d928e8adf473c2b7476594ea3d8c5764025963a0ba4340808b1c1e1d9458e82e91c1e009432b8b1d15b629844b2c62d04b208ec53587ce8ecb195c58e8a7115d20b243e78dec8e0f1a040458647046e2a5437f809d0e0e2d944ee831923311c1e8e789648dff32bc2de8dd2813b1a040458cdf239e02722c1c319215108de340808b021208dc6578cdf0cb62774121824d0b5637bc2c142379cb637a41dc86131d2a009630985a7094619bc3ea872b0f921d943e787750eae1f443bb86f50e0e1bfc16b90350486171c519823700493a5656d83ad85ae0eb272dc6470d02022c6558b610946099c18789d9182e02640588f0c9bd3042432386810116365c5a78b6516c225f42e382430c26) (ReplayFast.packedGroup 6 0x465419c860b05220c8479e90a908664292049c28d0126059c1198313061e087c166847f163a0ba401286130df20d0c0ee841308ce42247028e01095a1df453a41dd8c5a184c64682f914ae195c0ee434388fe2b4c2cf943a85fb00fc01d8b4a859b44a4146421f81260a340b3826d063218fc166830d02ce1bcc869409384660a343098093043e0ba458e82fd08fe0d0c5a1841308ce381470087068687024c10f828d04660bf423f86350da50bf618b91370b2648b421e421f812608cc18a82fd043e124217ec09304660c5431e831b0fa5087e0128613043e0d4a172c6c3086a0d0c00a421f8c26104c38e8467051a00941da821f02ae125424b85f90842162c1db86a705ca167c4a582fd0cbd167e2cf8aa88d4f0b1c353471d922a15c44214491804a2c545b284ad0921167e2568aec86a708545d58c8d15a616dc99c42e5804a184c1a9859f0a0a0d1c172843515da1d5c3e7921e843f0094309821f0f262aa457691a9095a1f5490f459f99aa04ac5734353979a04ac55440dd8b6e2d748748a1881270a3411980dd062e167c23f80250da612e4126846720c219d425c824d20ba0ed433190410d1212e41268de7080a20b482a83c5078239cc8248093015201e41a946f380da01bc0d4895e8da72d0c52b8c8905b62912292c71512e60baa06ec233062a167c31f87c50e3a18ac233828d0c7e099401286130de61d5c3ba802d0da6151c167882d0fae10442fc890501ba0b1c29281c524c601ac9b149058b0a1a7c345482d89aa2e2238ec6130e391f161198315051a198c012861324da124c1d087c50e3a1bcc23387570faf1f5c1a3834f14351f5e26a8c148fa71a7c34746f38de61f3c92d8b6513ba288c60d459f8c7e08cc14686630832167c18b84930b26165c21e91830ce6182c13782bd08b61184028839126c601bc244459f84660a3418a84370832198c31f926d04ca0094309912902ca124c1da83a10b3e165c3e2860b051e1f4c3eb882d28020a4a3e9c913095a1f4a416c59f26be06dc160846107220cf23ebc4190c7e1cdc22d805102420b040db802e8f8b2c545e6899317122f1c32e821524b616d43e247d3910a244c42e87fd115624142db8657243e08543e2c5d30a0a45b2119c23304c60a323c3c41909311be65e6925b0ef21be23b2c16706160a562cf849884671d941198295004a2c542db862705162d74591850507461e5c4be4765852a085411987d70b6e13bc1dd8a3b052a08cc2f8c6811215146e01e803b053913be2e783a326410ace2eb85cf17110a56159831b05290ace11982b316ce13bc4858a7689df00945e7851b0516335a159c0250be20a54277897d047e0acc23f8b4308ce093481c42b392fa08fc1468663083209345b08dd50b8e1d949008a1916ba0b6c31082b3204513be2db84ef08fe1e1c11f824d2072119c6448aad1eb62ffa3c3c47f1386119c12689d9048e40e2277c28d083209343c3823f1baa1d942778a710b8e48041458a6e8f0f09344ec82471baa1d943c489548ecb188c9c9429589720a522f8cb1513260a2c5e385b115362f2214ac24d206108ce14a82330be2184c5b2897d152e12b490f82d70daf1de487e45f18be21b5c57686e1847e4e5a36bc2190c2612b490f87d10f921bd4205914913ed17c630989dd12ce12b43e2921e887b18f434944378d3e1b7a14ac233051a184c21b8295087a195c25685b3243e1f443e787c90faa1dd4205872b151e34142f88a9f0dc225522f8c41912e634140ab84990742085497c878312aa174c51d443d9bea2d9221bc6990642424a14ac2650dae10f423f82951686119c34f909c852b184c14a925b14360be214ac2150cba1f443e787c90faa1dd4205872b12e61e4c17a81570be20a543698327047e270a14ac7570dd616dc14682cf052a10dc2fc86250eca126221bc613052e0a640dc8105045610dc11f8d7e887b18fc1468663083249b434f824d24c240fc2b08247214633442a58cd8852b0b3c1a386130ede1d5c95691010372192c14a810508791dc64b991d10cba0a3420c8613042a1e4c17a81570be212644ea87658742275c8688c148e3b32344168b428daf0a3401284ad14ca277431f8663083244dc9368c1b076e335419c80b101760d1c7784233804a184c58a8bcd042a496c3e887c90faa1bd4205872b23c6264c4f8823f1022462417a8087064e031c12f8232855b189c1564543960e3f3a156ca2f05b61edc4c9428d921a050e2a1828d06261c740a18cb109420a342a18699061e29dc16d908f25ee277c125823f20c9050e146854306261c7414686d7004a46f415682e9163a381c7058771082a2c74309814324b61d944ee872521f9050e58e81428ee3184c6578a6115b6487c2b6c2c90f9d0ab638e828d0dae15b401291bd0c261dc40ab8b6f055a1dac37887d324b6306c40589dc8ee3291c2a1456d952a32ba146c71d051a1e1c2b68cb114ee0b6c25080250ee11e1e3c3828d1217188c3f7c69d0cf51e1e1468623011619ea146c025237a0a3401291bd0116428238ec0251772133c5c446d7861e150e36b8b4f09a2150a36bc54307761b5c3c383150e391e1e2a1871d09a21e1c8818ca7141232aa3ebc0250f0e440c5e38a0917911e1e340869c8e3b150c30986270e3a134465785b30dee173c604471d804a13445dc45438a86)) (q (ReplayFast.packedGroup 6 0x2d7c37c8a74952f13145934a95964e13645bb498193022d1c26a8b269303260458c87af14eb29d45a94a8f87220dc24c0cb3703ba1f443bb8b2716e62604121867a81c3038412a4a8da2ba28ca53bc39d289129d62678b2694e30b6c30a864e94df091c33d4a6b84860caa532c3472169295e1cb803f0096035c39d4a45a46a152c92b4a258f76286e351925a8d33004c34c4a09897600924fbc1b913bf151c8a849dd81d61ac2370c42702561b844e042c9859245424ecc2cd17f925364a691e293af0e943c149d5a2a20c142a049c98c1e2a343dd85758e2a1a8c8a485750cd110a6285842886970e141a5465f8cc6197a30ec61d25a9077630c81dc9387187488049938b624ada37cc6950df1259e167935a92cb18449c44959806a506a4aac0770ad51be64aa86770df217d42c9868a92ab16142c5868b129717fc24944078736101a29fc63b0a7d24fe1f683dc925b0c6c347490580fa241248dc54d0a9629e242ec31510b9246634a91ce867b0cf489b45f38be649a248bc5b9058d242e1a3890a922710ac79f490d8d520bd22f9c54b0be51d361d1874c92170fbc1a647c58a9e1f5c9d787c4920b01d420448438b4e493a3e2c5c507e6176a2f9d2392289105693493c723f104ae2f98613084e004c095862d04ba105438a8a6b250a10443db427d8e2a050e10c82f48257050c16b8427002604ac13e8613144a33143099261198234bc4e9467b8b523d6a095c27d0d2e109c095880f1a1109f613e85f38cf6009213ec613084e0974009827d0efe1f1420a442388b20e3c0e6427d828609f220ac2d70845050e21384bb0916050c009841505ae184c316825d14d6108e39187bb06522a340ce884282570b5c309825d0542252c09585f3211e42843dd842305d119ee16b8b6911d909f6213801305420b5c33d91cf062a203c65a827d14cd19ee33d862305d241c2383c4190e0e19fa476c46d0c262a3246fc3f30bbd21ce1fb85a90bbd0aae02380450555217e32e85d104321e0a42ec6230cf509f6308825d05aa06fc97c827d0e2d210e23184fe905f1854979482d8cba08542d587828faf18449e047d387e60fdc5c547b387ee289a390c2d7055118ce1f88bfa8b9715342e544278c66097431682d70afe1c2c1548721127d108e3098a8d0846109c3d982851e891f160ab8e8c8f6f055c24a47b588da00923d9c61305ae2a34211908e8eff125424b85f924451dae2e8876a8efb1dc40aa84fe8ee313fc30085008ed7173c4d6471d81e6514238dc0a707660f721a8c5bb22d20d44017470d8c82116a1a8c35107ad1a9e31286a6802b00549b444258eea184c28284250f65197e286865e8e0f17d422d46f9940a19da379c505057115b630983470ad91b4e2ea863b125909f6380827c8cf3141494492688cbf106494e4635842a44b22f9c7150d464acc17a459f84320b92212c6130a9e10922b9c21524e6468417a456d8a9e4ee43da42638626098a15cc3a30571149e309922e89df075c29a44918a9a14ca214c50d0ac2394a1a9c5d104324c7a1a1c40b0efd0be631183150cf105960b2843c85cb174c1d1916e8567057425190df0e3646a43b587d505650b361d48872856719bc2b98958855b436420593b6851b153c66742338d3e45d20adc15b145d0776256921e835f460c0b2c593226d056e53883f11475056631e860a81bb0c6c36f40938d061b92012c23302b20c5418980930c2600941748b1d02b6196406e8173063e3ccc83a8df903ba10b4214870681bb0c7c58e82e9059a11fc0d788de804b08cc0ac8315051a0c4c0ad82b302ca05841568627051a198c0128613083219140ee885f10ba2c5450c8b2322c60b6c2e791550fbe1f748e887010eea037432786210b72151c305852704ae0b260dc827c83bb00940ee42b382b608cc0ac831506260b34156c4d711bd07761dd8215145e16dc2778a3a82b708cc0ac83150626024c4b2415981261a640ac815b05d22c747078e1303ba2bb453a8ce50c5a0b243ee85f318350776049815902b60ba434c8b1d1c26383c1468233062e059c7de81dd0c4e2c74309930b0652062492d85d70f9e173c3858a3b25822ada0eecb1d0c262bbc92d856d14ed056e119830f0126009417c809302b208cc187831f0d32009430981dd0c4e056c85441dd8b6a2d9c5778215267105660498233004a07740ac8317055a0d0c2d9861315d2189c17286f682b712b4159415983ba024c0ac8c8d09ae33920acc09303ba184c0ad925b0f9e1f2486c840b02b2189c8aa82e58ba2135c4e141598eae024c119830f04ee0094309815882b70094256882f179d05665b3891b179e245c64782150f260bd40ac841308ce18ac0ad825f05ca1c320eec093004a184c0ee82ad068612b490f85b30fa21bd41a9862711da1bda1a9cc1d1016277a1a1ca7519ca277419cc2db0c4e1eda156c2ad179d0776322828d0832024c1198663004a184c187826524da124c2cb860b050e07740ab816f06860ce41a9434386860d4e67284d918350d0e01283430b6e1a64309925b0f924364205849116ce0d4c3c9818d1fc1124631388ed22a90d4e3e4840b0f9e1d5c3e8877116cd0d0e5e784d917110ce692d84ad0f92495458a42f9979a2d946728c1b043f08542db84ee83bb0a3420c86630c8a49b41328233061e024c34c8025092e) (ReplayFast.packedGroup 6 0x175c2e884d91345175e00a860d0c4e175a3adc4a324d10d3e1a381dd0eb60d3a21cc4390eaf472c0ee474d8a9e2832319c63309a219e626c8bee8c6718cc26c88a511461e2c59046338c660a1c2fc87b726e519c626884d7187518ce31184d917f518c616b86ca8bf718cc5d2446996361ebc5a4429582ce0a54437443b8bf217d422b44358c462e4a209d28d17f50cd62d68670859b084c175428f89b22caa128c4d118a1091626884d9182106b610c82cc820f12ec2658c8a81130d1c2d784a7011103be66484cf1869026603c935081130fbc3a640158132094400a828f0eca304200ac5f924ca02642638765050e041c2d680990c1a005421f80890bf62e443e887cf0f920d1c8e887770eae436428b85530aa212b445c88b50b8645542f58435087604ec4d58101048a0fe42ef40898eca30ba00ac765185e1d943de8c05050e041c0ee87d123a2187401a89c30aa2154c3e487cf0eae0d1c25680990b861d942d686590a0a18342fc863108260d3c33c843b08d2110c0d680ef09261d2c1d0878307920f3c19a88b9011200523dec09909ae2eca3b2c4d90131041e04c8623020d17ee143862323ee30d21a6c505105a1f448fb428f89a20262128c4d917f1041e26c8c3481330a1c2fc85f5051e041c1a685ad01322fe461792651822128c93487d10eee26ac2e3918f108e30aa04cc0990f7a094404c8b790bf6041a04cc251020e17e404c9265099e2d5a2fdc5f924e10266083834d0eca0a1c2d686570a0a17e404c92652706314204cc623020e1d9436b8243016217ec1878099049a3b8a128c1070bf2094493287bd899e330a128c34d050e17143de80b10473086412191f704a208e23dec1070ecb17e4267926513a10d36311834c8e9317e4932472d8cb64e0a083c623020e0d361478c3518f6133c66484c519c2135400981af1945041e083834c8e0b2a3490f434d98ea2e8c3068bf905db1714172c3f105d9041e1128107051e0b94256859117810b9614782e5020e0a1c2d6870518222f041f88347069a1d243b789c30a92498465f47058b220a3a172c107051e330c2c882258c461b5a083c28f020e04562678c2e820f128c14392690fa2474426784bb05ca041c0098bca820f1f443a591d10b5a195c1a381150c3a089408342e5a4c22e44615854913850a3e63e86231a160b945c0828f1996128c34b830f21410a3e1728b810bf249c463e828717d20d1c3118d0b095a341c2d281dd0fa21d2c14742e58c46342c683828723ee1f443e487d50dea102c395872d13f10a3e3828c36850f0a1c31289e50c4a0a1c14787c908160b9465b92bb0f7a2db2172c625050e084c4f3828f0f92102c4948cf50eca2bd42fc888316da20444b981570cae43d45ea85b305ca308a498c60d24b524a6312828709b2308a3b2c2870c4a1d943dec9251252308c267878b196d1d96312828716da0a3c3e4840b23de279236bc0130d3d1b2e36b925a850f0a1c31289b713ce18345f9925b042608fc73687d08b0720448d091c0850f0a3c3e490d9050e189c31291550b9e28b44d3428f8c1a496c4f342878b060a1c1478393804a0b76009926085230e4c104856a851f18944f384a9034613148be89a6850f189414386230d32279c190830f126224bc93a8be119750a1e31286230d320a1c5b8830f21250a1e311869913ce09dc8498287051e0a4483b90171e7a0b7416f857304be098436581c08b07279c2c186270f7a18342e885d68b07160c31289e712fe1ef431186990bf21d9419090a88ecb12b42518bd9197643d41908765184d25fe2c18625126224bc3c58cbb1003133c6134765a462494a335c5950d25160e34085830026009433587bc8dff17ec2fc830f0ec919ae4f384a9034645f22c1c9e70f7a18943068aad12fe18944f387bd10022ab42c184ad0c4a17e42b0866b0486153412690668cd72f4c9328cb48b0717344f386250c1a1bfc335858316d519ae4f386250c1a086433587d10b22302c37a91a4955b307c2678591196520064f387bd0c4a17ec4008af1183e04ac0588a750b220c3c659809909463c32400c5f513ce1ef4312860d0d1624b42c98561100225fe25186ff099e308237fc5cd0dfd2006312860d0bf220045798ab915ba1534058849912d348c4787480185ae34bc49189210f1632d23dec625155a009455b89e900261894400896913ce18346cb897f0b221ef44e545918bf217d42c8868a900318944d388010ffe04ac4bf878b099e272a55bc62509b2269a556c625098a269a554c6290b4e15349e549e78c4a188c6798c6913ce00942628c2493cf18943118cf318d22aa467b8013184a279c058926119d61584677854d04863c3c86e90669553189431184d918491f5e2d2854f0fad26be2e285c7135d1f5e2ee93190f4a10ac3ba87d694371a040098a1a953f319463a854b18d92a7663193e6950331dc63d854f18d1286e3128a1b1502319463a854b235e31b2540c62514362a0463391af18c52a0650d854f0a9246bc6374a1b8c4618345408bfb17ee267c1698a1b0f452a6e3e8877705a52a0654d85f504221a4c2ca92a9099e313c4d98b330b4e2a02108c6250c4631dc6298c690b8a196c28285a5137e090c9a3821104324aa459e4a9b8bf217d424985930d252a5e3408012952b15342a48cf294eb26045ba8a95152e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18341a684370466153c176c5c5279d08ce1768015042208cc0128437099e08441e48013004e16444e742ed886e133c29f8015069a084411980250792004c21b8287004e0bb418c86250bea1bfc2aa92610b0a164c2b08469197a02c42a5835b1e1e2efc90d871b017511a62d6878702ae160c23489810a960d6a37fc53f002a084411980250792004c0138591190114fe21b85d3002a0d34143860d0a9e4f3a21bc015042208cc01282ed004e0c641a68211004e0f2430685f90bea15542c9843713522ca410c82b30926303a21bc5f50792009c10885550b7e005414385ad0bf2153c21c84370876221c2ab87a28877268c932898a886f153c9e6875a869b10dc01382ed063200541088233004a0f2431185f5002610ec267834d24be326a1a6c2110792004c0138015050e188c9308cfb0a9e0d3221dcc2d0baa155221bc015042208cc01283c9050e1894311852f0c52152c0098437099e26b42e685611862090c3eb90cc886f00541088233004a0f2400982870a9614bc01382ed0632188c2fc8345069a32149328bb50ef6327a1a6c0270bea08441e48013050e189431185f90aaa15842c9834d0826499466289d316b2169412188870432456494644139786266c05889690f0d0d36108828707720d1c21d90b4868b084414386250c4617e46038c1324ca10ec2b08a6517250bb600a8211046600941e480130bea1a3c013423389b60bb41a280150422009c1438623082617cc119834c8827188c2628c06869b13146004345804e136c311843685db0bb42628287002a08442f984db004e188c34f92610d4230a2176c4c50c460bb43508c3085db12ec17686230bf2304c9328b9285db136c31180270d12068c00a8211050e189430685f90bea0d1c2f585470a9630b4603853f0a82444c160845b285e4a0405c8ebe8423104c108860d0bf21bfc1a683451666499458782ed16710d161a6801508260a1c2d691c1068a313c00a8413050e16b48e087c9068a1bfc28285f924ca2e8401689ba868b1f443bb834d002a104c37f82870b5a17e49bb8345136649944c6434d84220a1c00a84130dfe0d344bb85ad0cae14149c1434d8b5a195c28291c10fa206b44dd83a90b8a0d3237fcbf7050e104c2d6801523821f443bb9377133d104e31189bf04222cf410c82870c4a31dc54085a50486221c3d091db082518ce12185c72651187618190d284231bfc0138015050e183410887570c3a0c64319461d8c3a009c50d874c8eaf0a1c10885ad0cae14144dd8c4f27062fda3a6c30f0e9a093453d474d804e365c1088015050e18344dd86338c66496a108c2870c4631dc2d286251502009c4df80150c1a221c3d2877526ce2b3418c821117f518ce2a787d10f9e1ddc3ba82d326ce258a30ec6230c1a109462989b31892068c2cfd25b0ef24622238c0150c1a18c2212c4bb07cf133c5f840278792009c2388b3f084a167c1f38c548b3f0a1c1e48623004e31fc8cd91f687cf009c1e482870c4631fc2388b3f23ee1f2420583e7174e17e442490f488e318341e480270c4631fc21283e7174e0a1c2fc927118aa27042d686570a0a496c4ec87d0884b084c4e043e7850e0f24311802718fe16b432b8505084a0f9c3e844258792188c013893118fd0f3e31590ea868b17143a641eb8b9a14ca016c65d0b3d009e1e481eb0c4633341a282870c460f240f58d090b4a009c00a87af194a30e401685c50f821ddc2ee824113f50d161438623079207ac684801517d61dec61c41eb83d624c2151c2430fad07ae01380150f9e1dd401681eb05460d1401393cc868b0f244d742a3879232843d7843483d70a1c2d680270c1a1f448e88517068a4dbc3e787750eee1e441ad8657079200545f283cf17be18a42e09165246a193421285dd0bb60a8c0f5847101a225622f9c629095217ca21dc62522262a4c21d45eb938647443e0846d094e45142f591328baf1eec2abc6a323ed0d6e3ab89c2804f0054143854f07920d6c2ab8be518f2009c61943e797fa0e8c1f34581866a48e44764557850e00542a783c90e9210d666384cf18650f9e86889c086b7188c14380150792153c68440278c4a0a1c2d684ad24d21f443a5858107720d1c1e486230d3242cc889835906b642fc013807907ce02dc78643cf87920e4c00a83cf163e0a1c3118beb0b5a47043e886f513390e4e1e480150aae0e4c14384350b5a00545d0854f23821f443bb82d31319155e00a8435050e16b41e785f9097613145c384c5161a262c3db8582886b0f2400a8623174a0b7401284c517250f3e1e486230bea0f3c5f58ba50baa15543118015079e1bfc5d2802509762f0a1e7c3c9079e1bfc5e283c913090f3e21a83cf0baa0f2400a85f514121556009868a886b0a1c00a91af06321bfc4c88aa7270a2efa1e7c0150c1a46bc18c898d0c622a8a1e4c015086a0a1c2d68633098e1364313860d0eca0e842eb8347095a077421c87d10f9e1f248e8874b0eea43644e1861d079e0f2451685550aae00d43fb80cb236611c416f86508baf175c3b283a1002a10d414385ad0bf2499426c86270a0a262c51687df10be1bfc5864765940a175a21ac765050e10d42d785d70bf2005426c86270a0a188c596876b135a45543ef885f0742124a21ac5d70bf2499426c84348ecb1bfc2ebc4d10c46175c26c8c128baf) (ReplayFast.packedGroup 6 0x2aa2246c63d08321082240c06b00ce1202238c6290f9911be0df82db202510ee2ea863b10c910e6033806b090910de2d3891d23810b362da82cc882b39ac73f8e79055e08040f044138426468a1a2c3450826105422f843704c6135c64f44379a12250c4a086b4882b104c22f8414884301340288460883f22cc458802e882b0d14209841509ae1364601441582ce25044a190d318f24f5c4378be5150a12b494b87d10dea27d49aa8213251a30ca209c34516fa0f2626c8b2884df1914137860a868b0d141e48b61098a2ca21e4c3450d022ca426a8b49079206ba1a2c413068a105426284d508be327c37c8c88882b104c22f834509aa0c6455789c5022a183c318434586322abc4d488b3116218740b3826310de30c4520861b0689104e8c084131692135459444138c7a2ca420984c516c1104e340868f0793004c59c439381e24a4a08acc2f098a045219ac79f0d524cfa08ac009066a045466141078b9a041a13ac2150ba209d21b5c4a5243d0cd619a8d0709b230ba19ac681066a30bc0d784d519390cd60098c74860f45dc3c7862e853b1c042bf4211871e0dc2004c00904223382004c29d195a00241838a7280130dac19a8bcb00122d8c97c87190dd61ddc66e8393266e334a1c9c00916c6085414e8cad076216f412393ad045a06e4051915107ba151c9cc436b8b56337219ac00916c64be438c8777066a337211cc3f10e09084660c89db0422055c1b587190dea08e21b5c00910222d8a11cc00914462d8a108cc5d042229cc0048b6304b615ca108c21119a600245b18c1913b602c42e9823919b908461b5829d195a244424b841f0842162c108436b853a125465640a7814e0f7a1a7c5050b5a45b48fb434d8a1a142c2b34307860e1c643bb8cdd02122f2c19aca6f18310c1e0048b630f26055c91f858b092d0bbe18a87ee85bb085413ac71304ea179c98e4275a2aa178c38941238b4e19a2083d1ef03ae477c11a4009869a0d3c0918107059e2bac1688a73002a0a5c8b58abb13b608fc12680092526481a083c34f066a048c185822113b608fc083834d04ea0bbc12580b700120b747e642758cca0cd41a68107069e276c11f8123061616342ca859904ea29cc00a830720463f649bc836b22963a5a13ac27705d23ee48118fd906d6062c7724123866a0d3c4ed823f020e0d34575827504ce29cc17482d11f72408c7ec85630312048c7be434f93b60c3c539831319c2186c1a68aeb068b0b443654295831a3ef2083c34d15d60cd4488890f033a041c67192ab14e60d141a78ce0820f0d34575829519c20c4c0838a7305d20b4412684b92045041e48789110d6a32b41898335002a099c96f92910d0e4a7c0834295833a276c14a859e869f43e43bc90ee869b0cd4488890f069a0c4c35a92d7195a1344671434d866a09b4488890f19c20d345398015061e21bc4e692d71916135c671434d93b608fc10990ef0fa21bd49468c18868b1ad42688cac866b0a740b38cac853b133c60c4207802a0a7414c820715910b7674b81230ac6064c76c42a39f16063c77942958c323172148c675235a1772143c091005d08ce331846e844b005401e803b053507160e2802684230edc1d886a6804f446c2a282910a81005611284cb04660a543a4801504220894233862b050e188c3068027054616b41a78b8d0a9619349e187ba854730b45c9854b2772149a013c01504220894233862b004e0a1c31183930ada0d3c6184295804e0a5400a8211044a0f2416e84c100490a561198623181a304c00a82250c5618341088467050e152c512864c8467135411240898a0a0222112c027046608441e486230bea089436b892c844b0a8c112828724d21f443bb8027066a08cc10883c9002a188c2fc86d726ee498455784151852133c14a8cbc844b009c19a8233002a0a1c31286230c1a08949308345155e33eca3a9035247a47e21a2c623002a08cc013843724c210ec31285610bea1a2c2c9833504220a1c30685f90a9e10e41a2877b0826499457282d7069910e61a682d7099e2afa112c21107920892151c027046608441e48015050e188c2fa82a308721b5c34592610b7e123421d92110fad10ee314862d15f910e61518027086e0cd4119821107920054311860d0dae49840d78cc1198a3b6c57242a384220f2431186d70422128c0138437066a08cc00a82870bea1a2c93081af0b7e10ec21c82a3155d10ee314862d15bd10e62388334886f08cc1088015087610e421b8ad4887712cc21cc287002a084421d8439066a171c2a782330c1a17e49c28243154a457c251926515a112ce2fc8295180611a62678c808877188c00a823326122b6419a82870c1a0b5c1a68c9e86b73bb47c2818f1fc10d362d2854f0c650cd619a834d06b510de0958b4886b7009c1088015050e188c2fc89f3135249844f5854b06b6133c4cc9265139d0cd610883c9002610dc119843b004e0a1c1088015004a0cd43e8874b095217cc2d685f908d225ac4b0890b24ca0e4a234c287042200542c080248877084400a8025098a12ec4d14437869a188c4f943e1960604ac5bd434d869a188c259862304220d341198015050e17e44b883e124ca266a1a6c60d002a0a1c2a7821108720d3417685f908750d3614382110eb61f3c3ba80150a9e183481a8233099e2582119c015050e)) (q (ReplayFast.packedGroup 6 0x142c2888227263636d22e6c90d107a17346d0483d907a34e471288d3031635bc83c8d86921b20f469c8e1702ea361c0bd818b1b4123b63db8e30907b035c12546038a1614440e545cd9c2e345c10085990d7205bc6c38e310f6e50da2ccc5cd1c5908062cc820122e1159e1bb85fd0c0e180c28685f71c5e0df49b585668b3316646b781970322361c6d086d182de385a2ccc599107a37722ccc599017a032406187048b3337240f68e250da2372402380330a1614342cc86ad06ee23b22ccc599027638bca09831b10de0ba241ec147107a1b46368890b85623892476c853012a38ca368c2a10da235bc09780eb023610fc286850f088a11247178a8f1c55234e0cd90dd1a710ad602380451b920ad46b7485386ee20dc1bf88518ed638aa424ce2f09ee38d2389cd5702f2385a382cd3925d6345a30ec17b1c2d17360658d170b9a031469c45cd8b2e161c1eb93168acf483471545578182033469845498a96152408a4235846a0c760c4818b1a4907f62ee915d0245075e0fe850b03ae2be42ab8b0b063a151c30b850d15fe1c4c5824557863a075c0fe85570a8e143457f850b15f22c2431492b10acd155e0fe81d710a2214c34d831f1c290c760fe850d03ae2bfc2858af9063a152c584431d83fa075c2858af91c52155c5858e1f063a36f40df8567862a283a18ec50b0a22073c188831c8aaf07f40eb850b15f216b430b8e1f23ee1f448e8936f0a2e06e42ab81fd0a162be42b386070bee3b3c3df8a0e8aaf0d040fe85970b0e05f47278d1f07be0f1c558430b8a1a14440ff81e4847b0c2c6cd42359aca065469440f380761444287809701e600ba0ebc1d7046a155c187850b13d2159c28881cf047a25722abc1d70aae27ec28589e90c2e25344c44557846a0c542b385571bf608d40fe92408aaf07f4a2a441d8a1a144410181e4846b38542b38df7083a155c11a91f10d3508d60fe8567046a37dc20e883b0d3508d63038df70a1a17dc11a455783fa0c7a20ec04d009e23b2185ced51b2908d614b829922120e4c47641d783fa08d418e8e150a1a14440fe81e7046a0c746e381d70ace37ec1688a7f06160c54681430b8a1a07f428881e7046a0c746e3850b03ae33b499d88d2846b187420e8633046a075c286850b19da181c2cc830b0ace0c3c53f823d85a206fc6d842358c0e166420e830b0c3a08f4286851103fa079c2b3850b1b860b44189830f14fe29f454582130b9a08d42ab86f0883b143428881fd03ce21240fe850d0e0a075c49c841c8c3b159c0fe890b121a0c8c30e8ddb27b208c469b490d83fa166430383230619242e286851103fa079c42448ed9ada0a946e248d394ea075c4c448cb9aa2358245ac8b51c6d220e4418da28acf159c0fe9357223d22e645c838b071238fa45cd2ff1c9122d672185311b95220e6ca85311b55217e1dc835890930c8c6e34837870a0e2c717482d8a1a14449ed48178a1a143c1b747f79c5614546db47d79b7610bc6a747cd967e2b3c3708c7c8e0b214c49d81d7102d159e288850b26361c142c385f70cfe1a5c2b347058ace1a5c0fe831505d1159e2b3850b1ca638d46df85150e0a33c23a6c74d1bcd1a6e2cc86070d35159e28681fd041e142c97485668687264c1a192f8869b0e7c39f807b06991f061cf820d841a0d323dec5870bee19da3dbcd17078a38b23cfc2db11a51aa6354911e8f1f344c6cc82271b251136314844c8f0f0e7c1a6477b83fe45c23bcc4f526fd1dae286850f089e0dc23b2cdaf0a2a37223adc2271a2d1d5e1ca911e8e9347ac8fb469b883a0c2a312c50d0a221f8c9914573a7be364a053c5970b0e029a149c5110a1e0a4a0fec7490c4a142c34d801318d61d5c31287490d36004c2b981fd059e14342d28611048e31cc2e0862926511d5e31287490d36004c63e47498d3a1d223a6cd53085e37723a5c5870bee05ec33f47498a1614342b087490c4907f6285850d0ac207f2389c5c1279d07f631281fd0d3710a42b9c50d0e2507f634e80130b0e18940fe869b0bee19fc285850d062a15ca149c29323291d262868e530e271c142a785491a011c16285850d0e091a6e285850d0d2e394c6df869b1c6a1454382d07b19e91a6e88f839500f201fc72282550ccb17646f841fd8a22142c0e7850b0a22471c28585110396181c2fb866526f2044c2fe807f00ee07f4165869b2816367234dc50d0a1e06a4092836f1c4217f430284f708ad199631287050c66091c6f846338a1614448e346319b5650146cc46258c6218cc5be86250d3609dc2858cf10a22073c0df83131b651896285850d0ac21892319c6310c6609dc2858cf10b2e181428881cf037e36c46d987131b2605bc24c86651af91c4e10a825b064a24348fd4631950a18c437f8625062a1a6a382c3150d2d18962858cf10a1a189467e46ff8a1614342b0469b8d361b2e0098c788d53165c28585870a1e0e54353c3dd06b119960ae8cc68c67142c678850d19fa18c42b081150a96142c6788633106e2a140df8dbc8c670c5434b84288c63142c678850d19fa04542a585611c3d18be07c94088c4b04542a58e528c470e7c2b2461d9bf6376c1928d9e8be750bc1cd840c8b7f191418c868e8b030094004457f8b6a47022b9ca5518e631e49de8c6a8adb0094465453f847e091c40245279e120fac85d44b38c1e) (ReplayFast.packedGroup 6 0x3924a068e3c810b020c055808481e713e434f40d78f8e325c2a6854b1925021606b80f3010a020c6a080ff1a4617f4302847909f213dc69e83711a7e115c15a8d3a81ff1d5c2b740d7810a020c285850f1a520adc3ab8dab0732364c0fa8035009600fc6d283890b3246dc6d380d71b3218c406880ff0a7635940789163011e1e3a07fc0d10ea236a48db8da70a16143c274885f07fd035e6d280d70196344c047919081af0e643bd80d70b32042c07f92eb1a2503fe6ca80471af636ac6d283891b2607d401a850b0a1e021c14286ad0d7203fc1ac4285a36e369c0a081351b36359489a82851b3916666d58da5071235349938d13019616642e681390276366c52b8da68b9b0e646c9877b1b2a011c6d581f5006a142c28786ad0d72489c6bd885f286d1666993878f073336ac1cc8d9b0eae46dc6d3864b0c6618c408a43998a16144498d40f3810a020c6a280aba64e1aa2042c0830a1a0214897911f072a0242042c0830a16021405591131b4502ae041875701060dc4079816d03323622042c083010a0e643ab80ab0adf05dc07940ab8ade1d5c721837f06ba389c6ad86070a1a14442fb80ab0fc622d42cc8dff0c6636e414d8279147d166628688af1ab600fc3cc83971c7e18745fa40ab9c86010c0558de327ee07e42e691b71c7e04ec30e85990d6235cc074810c8c3b10b472045cda36e37fc721850b0a1a38fc3258c2b0a92308a2ccc12f13b9159e0a281a887331d5c6d24085810a36a404283990105159672384471aed0e661f6839901e511e604c911e873305ec70e408587da0dec06280430106161c0cc808501e605b40bb8d4b08ee1c6c88f8355807e142c288850f00d601fc1cc8397005e072c6c88d8d01d235f409d842d03ea1ac2079c5970a16161c28786a6810b35ec07980c507da165c28585870a1e0f746898355010a0f1405283970d7e369c3a984e907f503ce079819b1ac911de285850f06b10dde72986651c890dc62859112856b10b49f54287850e110c2228d70850f38e42248d74824f051496240f3809a03e4105409187d20fac71b40838122355c0798d87010605ac6d0408381060dc2079c083033234e2041c0831ade012c0488d5701e60a1a041c3771c5a012c0488d57056a38c409384db007603c48b18083011e345c3db80cb014a1afc3a994331c5610761c8876a86ef0ad409384f31c690a1e6c382870312368215ac2871b420ddc6c382b50316486c69c4377850e36840488d5702160dc60c98d38856b0a1c27e8126850f024438942118bfa1814026805108b9046e2cb85870bee046a100d31519b631c424d8cc0829b0534004411b82ee05e41ef811a839f012c67c414d8a1614349f0414781e2458a093ce31024e361c24785970c0a124c0488d570a16161c28885f7028e48fc33f81cf02f236d46d084e10299051e2cb8587028e0f7c7188605092646f20a6cca7037e29820a3c0911aae05f470b41278122355c09381711a2d049e0488d570b2e18142498e310b0e17dc05183df02e6046e33f91bc8217012c07941058a1a143c10840e588e61ed423b4091812203946fe81f703e637743198db4812304140728dfd027202446b780eb024e042c2cc811a824f03946fe850b0a2209dc100411b81d6011471680e51bfa04e4019850d0a1e1b0c36486cf230e0ddc9f9837b1c560dc421f811b05420a9420e8dc88123041471680e51bfa04e4019804d024e051c364814d056a34e402186ad0d7202446da8279045e042c6c380e908f2082e288850f00720a1a048c1051c5a0534019812701ca37f409c82b51a72010c35686b9028e1b2402685110a1e00f41058277021603a4076802f1b0e024423ccd1711da004215ac1470d9201340728dfd0272142c28882b51b6a00f43178d8701da042c13b81ce856b051c36482b51bba01340728dfd045e361c31780390eb50ad60728dfd0c6636d411792271b0d053605e80c501961c120a3c1050b320414716812701ca37f409c8033230e011c6e4814700fe45c20a3c033020a38b409380e51bfa04e48c38049102e38aa093c377070e0dec4288e2e820b03946fe8139020a00cc30385f7024e05346c380ed028e09dc14d810b0c661b246ee82b51a72010c0619187064a368471a80e309f206a40a981450acd0ad607281050c0e17dc0a3829b0c6637746fe850b0a2203641928da11c6a13e40d4807b0395051e0728dfd056a051c6d042b5849a082c6da8ddd0c3a1d6a105c50b0a22073a100c279039e36d20a6ce17105a03946fe8147864a09346ee41278a1614340f481fb1c660e742b240e5824e03946ee820b1b42033409b82b50b9a00cc285850d221a38cc0fc814d1ade214c8c38761028e38bc718842d09d6316462b854b08f1051e2e6814d1ade051c9fa414d8b9a0804362814d1c6210b49ff8e2e824f38d426d80e51bba082c6d080cd026e0ad42e680330a1a44342798e331c5e38c40fc8837085a277402986b11ade10fc07481471216049a105c6d1041520b60b78da081cb03942e6420b905a345c2e6883d1bba039610580e4905b187442442b5808e0ad44168dc8909336846c3932711a517362e68ddd1092368441e8e171a2e165c2c383d702ea4c5c6c388d3831634e2424c5cd1bba080436285970b0e20f468b816d1b0e1d2c71883d7232a147c42491bc907b))) (q (q (ReplayFast.packedGroup 6 0x1364453400f89a21364454400b8106003c0058d6502f635b2005c00f0016020c0bb817d1b39002e00780f3001e020c30286070206030408786050c0e040c005800f0072015c05e859702f61d2c24c8059018a030c04784f507360324106831d02c206546c74161806a0d042868201237a0ee4053916300a2232c028803501d610cc9a78e18819306546c040598182065c693400b801e0324079816102f634d40078059019203cc0b0817b0c0a165c24c874b018a023c0058e1a811f06546c5400b8a22003c28591c7006a028c0d58105041a023c6af8d4f27da3584215800a811f38640758447011d0586041810f846a35ea079c08302da05d46ce40c9801e02f430286070182489408140598c0a17dc00780a30106181c2c380591b32369c6a680c301a203ac6948da5050a03040d58da30206058422381750cfe023a02cc00f0b2e1814303816d0e96126408180c100b2032469f844701e5032621f80c50186378c6f38105088e377a02cc05b019203cc06280c31bc606ac02c40f39a6234ec0ed93f68193181400780a300b617f41ae845d00b2030c69180eb1a7e034404740c18072144428781ce811f015c02d80350a1610bc9a78c3f1bb20a246238c3b093a16bc308866f22c20f3202cc0350682379c6a9874d1bd603ac6ec8c47093e30ea007c0c10192023c14381ab020a003c6ef8d691bce111c01a83410b2e161c1ef82b51bd5003e143808f035604140ff8083017a00d41a0850b0a1a0834079800f05420c2c8858d651b4e36ac4418da3088e32443198572801f1dec0798287041a023c0d5810503fe020c02b805b00b202f401a823d2216369c6ca88831b460ccc2238367021e1d0c0079418847b03cc0ff8083017a442c6b240f3850e083404781ab020a07fc0418625061608f4079834b1b3503ce312830b041a17dc0d581050b0e18cc1aa82b71c2203cc0bc867e856f142c2868af515f62b5c15b80fe869714346d38dab1106192c57d423d8c4a0c2c11e834b0e8d06ae2fe8605035611721a5c6250616083403e814b26d618cc082835506e200d4303850b0bee35d46bc8d491ace35ac1a5896686e30dc41cc83db1ba20a9470643db823231021ccc0350a161f5c21787b51ac24fb428a8c9486e3380c1528dcc86ab00d4285850d07321f5c1b892fd06aa39221ccc6070bee0a6c285850d158a2b1c50082b71d9d0dc601a842f0f6a4fb456b4287811e07fc06080c90196020c05e80350c0e17dc6d28d731bc638fc3bd8dcb221637fc31282a50352052c6ad8633053610bc6dc82791401023e14380c10196020c6d2815303fe023a1aac51515e10d2e01a83410a2a1d9449382a51acd0a1e1cd81ff017a10320ffc0c10192032c04180350682165c2c3850d03fe0d2c14384f5020a35946cc8da31b5208343bd8449078e220c1ef8bae850f032c041828686970a1c2fe8605050a1182143cda509ee39120ffc5fd0c0a116c06080c9006a07fc1a5837107320d5414382b51aed0e6601a850d1bce08343bd82871c8e4bf41e38bae86e300d41a083638b2e161c1ef435589b60324041805700b600d4285850d06aa36646d1820d0ef60ccc223888306ce2ebc648873d068e1d742394355806a13e414382b51ca10d2e0ff80c1019600d41a085970b0e0f6c6b98e371c7e111c71f80351c820ad61e3842b172d07fe286850f06e9076e08281ab871e4daa060cd0f017a065c0cd8d11244a3432047c0bd0351020e04180c70182343490d93f08107020c15a80bd25d5020e28880830a1a1f8c060808f03560a1469d8035010608346a185110a16471c6958515017a34b4298824b1a7e350c285850d1a66192c67441ab8182023c1428d3b006a020c1068d430a22142c8e38d2b0a2a00e405e850d073606ac692831d1a5a14c448f873b0c4a34cc1528af083570e6c01a80c1011e0a1469d8333010608346a185110a16471c6958515007202f402681490e76020469981ff1a5a14c40d5873906960ee420441ab8356016c02c86e30dba1ccc0ed941105aa157218ec04f06161cec31242b7806a0d043fb85310ec9023e047919101050a16286850f058508361ce820c81570ccc1b140838aae4c9c0554035810646dc01a420b8a1614446e091c723b103d607a86ac81d310b46ec941501d2082c6c841f58a1614342a7854d123d051e0268146806b020c285850f056e020c3ab8034815703340638d14810b111c0294035810a067427e8035059e02148c280ab001104062b28e3a81a72a5c34b40ab8a1614342c0911918b2315c3088a44806b020c0698603015600d2069c07f223d00d60698085056a0d5445c9185010607d46a18d3f1a6634ac0fd864b006a0a140808d3502e6349a142c04906e234ea080c101087e485c18e41f581a6020c2cb850b0b0e143c0fa82851b0a05f4353428581a6020c2cb850b0b0e143c1424355827e04f4701428582e21a9a0fac18b0109034e04282b51172020c2cb850b0b0e144423b93fd07ba1c6c88f806b00fe072c069804303160e640fa8d8f06aa352a0fac1f50b0e020c23b871b007e458c074859707ba021415a8175050a1f646aa4399a31605d46c140d38c0e17dc14d8d431a7e35046998d231a5610b406942b5819e501a142c50d0a221ab48ec87e3281507d601980351a9d02ae0558082821700240128a4a81ff) (ReplayFast.packedGroup 6 0xe411f8019003a005c02c88610e920b3c1128265107e0b5c43440598072084c11f80190b6a00ec8e091f7124900ee00b87c90faa102c39582f5064e095c1678224807300e401e803f002e0054295854706e2084c11f80190b6a007432b886710aa171c16393cf0f46179435186e7059a0efc3364039802e08fc00c85b5007200ec4a6866910961f54132872b1df6089201dd28b003100e601e803f002e00542958547047e00642e382c7279e1e8c2f3827c803b0c2c00b4019802e005401d803d23ce016400c89450356238a00cc01704ca08941678059101a005411f893d0b8e00641639349064d006602c880d04860164495808f00da01c403989450ad6094c0b086d711c5005e02c806d002e00f4038810f016e00e4129806f0a8e0064406893d117a227422e8243034224aa00cc06f0a8e00e40ed810f011e00f401f80190fe6224c43b823b0b4e1f443bb8a3307e6221400e888d0a5614a443d85f50b0a155200ec0390032224c037854f112d0066037854708ba006440287ff0a9e202200cc10f0032171c30d819e803301bc2a3845d00da01c41298017016e043c00c801b003a00f420f89210a7e06860df80b11d9501be036807104a6043c02c808f00de078c29f82f10341078e0f1806d00e2094c0878059011e01bc121823505e2251447182db0dae40ba11aca9b0475078e0878059101a20143fa861b05d900e601c81e30fea22c42e38059117a16cc087808f0476090c3e887770bbe0fdc4558013114500e60368039007e01c411a823904a60d2a11cc1e31162090c3fa423583c622c43fa824300da01c4129806d00e60ee4204905a83c7078c40285c5021e0164406861b05c908361f5904e83c7043c02c81e307e224f487787d50e56045416d853f064d078e0368071049e01cc1dc8409002e02dc0878039046a078c113820d1cb108d62db821300da01c412785d3074601cc1dc8409021e016401d803d1bca3cb48058de104f60bac15c87a30fa2177c334893c841b00ec01c801b007a397c7348e7104f208c420a41e380da01cc1dc8409002e02dc01e80b11d99076e047894100b2251c2d388130b8e00e401f81e30fa21ddc47381db095a22848a783d883b7023c4a088c1021e01644a385a70c36204c0ed82391141078e047894100b2251c11d810e83b7023c087881300b2251c4a0823b0fa21ddc16985470dd601bc036807100e6117499f91b08343045416d902f0dae2362087c8330fca090c036807104a6005c03980b7103e02c426784d51056209c3d7881d08120fc476f40c98332160a060c08f1026151c2a5876d1005016606080c900b200f4036807104a614fc0878925034220d2087c0c900e201cc060856b00da094c02c853f207a01bc17894790569032618a80c9046a0c4c1e6810f00de01cc24481db041a078c19e873683c70f34038806f05e2006c0f182b70c7e043c0608019024a0b2c12b8609092a055c17b87170eea0aec3ff87fd05fa202215dc10f01820aec2b682fd10621eac49042fd8c220ec423b83cf0bd6231215dc925066a20d2106c06d0626043c0378019002e06a410640c9846a0c4c1e680c1003a01cc17e867324920db4087806f00e612240ed83cd00e203042b5876d0baa032432f82bb087903261e6846f0a5a023c045882111b20324893452d811e022c3fc451b85b6424223bc3cf10fd11be0878009098a22da17ed2610799041e10c8106846b01c4189806f05e2043c039848903b608d417e87f911ba20843d588d887b7187c95743cd811e0304497846f07b606fc1e6446f811e03044978813062a0c4c41d833510e10f6e0478813047e475c01e9008879b016441d43b18a9e152c49941618a9e419a087c08f021e1a5400988e6821f0304037803d00e22174178810f0ffe202423787e4821f475c038806f10ba0bc4060810f124a20c416d823f205d043e8eb885d018201c4039810f106a08fc2b582b520cd043e8eb803d2275023e28d83cd011e043c23b852c821f023c1e6851b07620ce429d8832811f0f3428d80c107620f6c9c5808f02c20ce429d8830811f0ec41e6938b0a3603041ed84270f56043c04788308a770c4402c452d8c4e0ec443384791065146e1ed893d0762090c1ed89450c4e0f6c49e83b10ba24e2c19c8a2d125620e43ef80150eee0b1e01e803f058e14ac2d193aa89330f14823447984b60d4a23bc31500b1076e038806f05e200ec01f88691036076c42c445d807a00fc59743db87b6170c22e8477033f00e401f819f07b111de30686190c2e0dc4468445d87b6169c2e1847708f2117446e447988f211dc1ed85a70b86117444b447987b607743e490d9036a0f3223bc60f0c32237222ec6270ded111e351812287b723641d892730f9243645168627079b136445b43b189b21fd21ccc24721b645e21b8c03d007e16ec29643558b8617721a5d04d078639da18ec5c322cd0c2e1878058856f16f401c803f07620f7a15ac8310a9e20ca144c04524550a1e16b8326847b065c748405980b24d6211ac235106a0b44426423585ae0b6c40c420d82d2257a0ffcfa325c23d820edc2db1695073e31e93128357213c095886a82c32184060886a821f2114060884e81e7199c34f40c9859e0b6c41082650449030e322801504ca08ca060c621122d023e18a8059802a099428d405789ae)) (q (ReplayFast.packedGroup 6 0x16f41ee40b988fe136c27984f7087201fc3a1825507ae053c040833f073e485c05c817302e2489437b8e970cd2176408e40b9a42e095405c853e87af11fc03f84390e860f5c0a48081072e1a5427b84f3284e04940948a47004603f43a680a903020a6414d83168e9b0f5ca13847f09ee05fa1ebc74307ae489423f874300fe095427b8749848e1bda2e6c19303223a8a1ebc47f09ee05fc993874300fe09541eb946b0b9919460c88f528b9b194411e43d788fe13dc993874300fe0954279853e87670ecc050420d841a3b7a14cc5870b2e0f5a081c6070c0a040a135c26b0531011602285cc8e730e5ca32407f80fe1ce23a1c07900ea121239dc39f0ad21ce603d84848e6714dc7ab46558c8e158c242453f8a7e08f2329cedf03363dd208ece671ff6400c08e8ff48267153c2a68bd0816702cc099437387220dca2f1c2d1157902ee32985e30ca9026e04d80ba8d4f3ec43538ede85530aa400447219f56066476b471b9d860fac7f9471783263bda389ca9519fe33aa385c049008e010c768411d9ed20f1408e46dd806600dc0188e5c8c07063c77b45cd8092180a099c5cd1e2604cc79046cf82b60fcc3d9411d8892047229fc5af0a7e1b742ec86ce8e0b3fbc2ec8fec8def3a4c75b403f86f600fa334c6691d85040e08182cc8dbb064c75946cf831a1b3a369ceaf031e3d42368c1931d1d1b3e0c88f548d8b0fac83f46518ca214fa360c18d1e9919461928f36816704dc328406d80da1b0405946c381aa159a35ace551cc2065473246afa58a3eda356cfd71dc6063c7bd46a99fae06247bd464b9df23fc40c78f90851b192c14680088b9b04e409b812f1eb907fe0ff85cc86ff1aa4863837f21751aa61c4837b21811a9e0ca8f748d370a6c496466f891e12ba336cfa91d9206547b5462f8b5e18ba334c19b1ec91996784818f1f29194609e81311e2d14fe2d7853e851b1534146464b8552153c3e945e58bca3a2a0fec5a70c1e07f22cdcfb7032e3dea2c4c5890b360f7230bd1f70c2e4c12319cfc31ffa06247ca4631a10e0c947fe462f9d123c6c0c78f108c5715a421d80808c4b01441c680808c3b0c5434f460380863a72042c045010917ae7ce818f1e1d17960c78f1881eb14442c386070a7203d22f0c3c12841017e1c0805e821f44d400a810e8bbb407c0f6902e87ab0f5405442d983f61aba154c11507ee0fcc5c8413585b20aa409a86508b9b3d3c7d1818f1d5907fe0ff818b03123a62087c44b021d16be0c6823d8b5e066411e45af9d4e066c7a4456d8ada16bc74283c11d0116be1e183c521651666513898b161a449c5c7456f9dc63edc0ca8f7a8adb42b474183c7218915961f483e51e0515760f981f7201d000e1c08002844f089c81f439985ae0e620a8c0150a1a190c9c8407189fe13ec0a880e300e1155e2da827480030f041c080cb07f61d443a787350d720004a184555802a49da29fcea91f3e063c7a5453b8482254229bc1171f4e06240c78eb0811317140444203809e080c04042cb88960b2a296cfb71f8617647e4401d94aa007459f42d382ce0b4c186452b8f2a4b42294c3192879146634a885c823304643d8870925851426308876f0eea1464327849983720b3c14b42d585aa18b4328440f8b520fdc2f043bd8b860854123868301264c843d083bc80fb01f4207447790ca24da23ac5c90b864a52237c33b06ad1176065943688a7091c11f8998887b099414b4093842a170c123809328690dae1d2836b094a44f220fc2190b8e090c2d389870e321f4420ac1430bce048a15bc5d3056d0fc632d89d6828f241427e4017802e051a1e7c0170d350a4e00b8292879b005c35a4351802e0d421dfc0170ed10ec600b878a86e3005c883434f802e4d8a1a5c01708e90cf600b853684d7005c135430b802e4a7a17ec01725dd0bde00b92c885e3005c90442ed802e480a172c0170f310b4e00b90d2859b005c8b142c7802e4452017c017005d020600b8080810b04d404242bb85760b1c82b83c320950b1e1e38498857739d473883c11cdd0ae611f898e844f39f4113901482b319840ac408b8d02022a060c15101810ade32b834e856b18b439041ad8cb606b2137c51104dd006630880188567005488740ab86f202aa089c01502250a9e00a8aba853f0054229429b802a4e4a14bc015052d0a6600a829884fb00544b2427b8c320aca0ddc6110375093e00a87be8477185452f42398b564eb200cc6272619003601b92d2800f4fa401a40038786001c35d80a50006003400c4235802a0a7a112cff103263be20f1c1a3003507860c58ea083b7076c24f849b11c9076e46484a91205067e263819e83570c4414541a1827e04f4328419f8b02233a0b0c06700ca06a2087c2bd0c1503d600a829a81834bdc0d440b7802a023e15882e880e70e0c215800680e3005c53b406f806203d2036c031017e1aaa02cc0c7286d00fe1c08389215500f62d2862b08d61f1201dc7750e1618b416a882f054e151c36940398b56142200ecc6b066a270200dd2f905b61e5200cc03707860e0492140178072005c3ff803b1011005e01c88090032185c01c80170fce01c400d81e1003a1fac06085750f7640d200bc0190072005c1328225059e202401d87ff0a7e1d2201dc019003a00e43f58017007a00fc9b085a30a7e085401d91c08073) (ReplayFast.packedGroup 6 0x1b8c10c821d02560762016c40b12e600b2220c5710aea110438482b489df1d04431403b84b200ea243c4ef0e82121a2b4c2d12239158e2a681fc80db28b487688108087010c036453f87ba3e8a1d7c4dd075d11b60f781f7203501f603e937c87af0f5c236452d967611ac598446d972e11b45d944ab8956239425584a7113d12ae25484ab10f9149e0c88f4e87bb065c7b043d788d611945d143d588663d0a1d7d05d09ca3f521cbc07912a90e4600a939086f30de41c842dd8b6a0b721c8c39109ca139c86143919ffe138c7fc437989ba138426f8ff686ef00d41e383c11a310d9e1b38c51093a2e8a1b3c49b094e2f0206fc0df07a90d6e01a838506f238f2140c2d705b627fa137c8cf120e0d1c444424b8936129c5df4249977a0d1c659423d847a0f7203dc07b0ac6191c244423d875e0a020f0c3e907ca3b020d9c3911d8905460cc8ebc826f00240128b9a82671cf41b341078a4e08f40c886d0811b090c083407b849201ec04683771a8e00d41a082990f7a1664728408d80f600d41a08249073602340bd8363266502367288dad085213840a6405f826e017a03dc07b0292023412492810e7e12243a683d7072e13840048025049605d41ec856d1735023603d814927e901ee94081e1073e04cc04685f3049250bc39f807b029e05542b485890a7e05fc0d991bd0cc610640d78167244a0aa4325835b05b60c7c0a886ce83c317cc1248633285e14b2099c08d0be609248e786e904920c5454181e102ea4c5c09941e18c6605cc3ad91cf15261d3418a831303c215b42198b9d14524d04587408da5020924137839f0be650bc39f86e900f6053c2b48641011a16260ba8668811b4d4c2c4817f011a48943b4426f8be60924137942f04920f641cb8489029e05fc296d2250bd509be0ba863284970f5c0c6852c8493092c33184190d3a12340b29129069e09240b3826f0635092e34f83130c3a1a7412584bb098a30440458bee8b330a4c8de40038196000a2b2ce971d75149e0ab85ae8a3b16b430b44878b56221a1dec5a9077912160a2874687f3171c4c343bf861e0efa148c621052101be063806e872306440c98ea086430c84112437fa8ae3f3a0edc1db119e245425188fa86e7498ca29846086ab3c341f490c4867f0e441b7424b801216044da8b350f56292a124c6730d3d078685a82492099062e7c1819b1dd504ce1eb852d031623ba043c133010d02e68ab915b06a902960528fa9032e3daa052c18d0cc9021e5ee8bd480031954000403f97062e1c2518b92800311fc000814f017200fc0bb8770807f11fc05c8001029e1dc4000814f090a0e5c05c92610e76180423f837302d6485c26d92e30e9a1d742968087007d01fe05290b6808b05cc9024001808a05243008001017201140a492830c7e1a2c935912a800301140a48601017201fc02294430002008c06d80a8808b0934022413783260644752404583c20e6c05c8001008a0cfc9308373264e102437b83b90e760f4c14d805f03f2033409b41e18172000402292610a0217a499385ea826f04dc0ba82a2826f078431785af047a1b4c09b865108660032022c00101b6011412580b90002036c930804525324d2c27a816d264e1d942cd85d91e1e066c7ce40458caa0112097c5650a4d011600080db02a605b49a584db09ea02e4930873b00024c9c05c926106e61d6c3a68765008a10cc2428397216a176482640458eb61d9429680ed0b3601142ec81f721210116019804506fe04bc3b2848707f21ac2243c56528c2100e06280d11dc50cfe3cd80df0a01000619f81490a3a000219fc655067e02e4000847f02fe140420192250efa1bdc79b832500bd0cfe0008153090e1aa214dc5cd138d017e7b5819b1d91000632a800107361d0c204400180be1e0405c92610e7602e4000805f0e864894319407f8a0211fa02fc001017249841b9807f0292509c941926b287a0ac436e82c10e161cec1eb875b026e017c399407f8172498439d80b90bd6000632a92e30172121c930873b24fe054c2428397067e136c03f8185284e000203fc4870172498439d927f0eb601fc3118153090a0e5c19f84db02de14b4076800127a24b9407e8529287a0ac414d86bf0ada15945c88a2705b61662000c74d0eb61d743b2856d0aca00045c88b8d0a9a42d23b2cf9503363c22173c5a705cd1d8612186f68ea713d49a946bf8ada421c7a090c5217642b409c941e814b0fac782403f8ec21d743b283c5014a1afc3a9803f0aca0fea332c1911eb116ee8ef92ec8a3b1214300866485470a8c7f4408d87b216ec28e8a1d011919961cb83d88bd70f5c2f586ad0bb219923b4c2ff0c951d9606580d1018a3952332c6651ff91aa693583d884931764856412f825e04e47c2405f8d5209241928e7b20fa017c7de46a98d52406a3b0cf091f8606547ca463387ae14b40c486330a6e17647ce475d9cee3a1c2ec8e828eb73cc47a385d91e811d5e0ae924e8e9b431483285d921991b4e7d286d30316062474d4669a64e19a2336d0651e6210cc82646698cda19a475a818f1eb11cce1eb87330a590afe12182be8c471434285862306ed1cce0c58f088d53011c36e8e77209a40bc7db81ef00bd19a60c581891d4918c67bc8fb5032a3b8229fc63120b514de3548fb683c31ccc29b81e11f4d0f5e8038fd6823b)))) (q (q (q (ReplayFast.packedGroup 6 0x20c08080170a16143423f942f250e10fc3c38e4f0bba03ac040839b09cd03ae01a87871c9e0e1401b850d0a2204b40a781550292357c7048d7701d607ec14482a1054a07946e74101802e00d41a0850b0b0e14342fb81010bba05c41b1810b037a12a424d861d0a4646540eb817d0cfd075e285850d199208042a58cb8837b192c0804171802e143428581010bba042c09fc171094e127409f82931896152c6264171806a142c2868375093604fc1498248827f0a4c1b3410b802e143428581010bba36a42728e4682031bfc00b8035006e142c2c3850d1c9e36ac72480830c420e0c215813f18ae23341498c49012a317c8de84a50202014c006843f0f5238f2080c50b0a2207a40de81cb1b790256004850d18b218a42858c570b0e48fc958810a802f17f43028017012a021207fc051009618142fe84211a8e01346bc8d43238638f2042c4db01ae351c028804f009a00d42fe858f0ca2082c042864b03ea10ac97e8476810b0d6c0058035006e39246bc80851c79035e1088d4700a2013c026850d1c9e373c71d81010b9902562108438807f01440268d470422186407f804f0a1a226c448837508ce4bf200bc0350682142c2c3850d0bee005c33f87bd0d2a15840eb803f09e6025406b864b0c3a05c4312808682e3192c30e803508560f1c0be8d1a81af00d4724842b050a165c30284930bfa115c33840958bfa18142c3842f01ae041422d923f226900fe00b85f70b0e19fc26d84fd007e0254325803506820a6404383c106ee10cc0be8d5a812b14342858561006a0d049f982991b56390c04184630a1a143c19f80350782143428585611c7a02541f2843117222e3c3768b8c807f00d41a082990a1a142c2b08e411c9e021c1e18d1d262e35041f480070a16143460f8c230a9a308200bc03f02e20b342cb85870a1a143c19284e1064a13cc2fe80350682181432684331ac6053c3008461014e005a192c4f30b2e181424983248693021c21442cd82e200fc2798e50807f05c4286850f067e00fa043c50d0a16021c5e9854917b5025601a850b0a1a0b340438e3d066650cc4b78348807f165c30284930dfe025401a834105320e0401f42498492152c5dd403f8b2e1814249803506820a647218e3d07820f9401f4325870210a2166c0350a1614341e082cd17a62f6c3a885490e6a4d7471e409582e236a40418095064a10740c88d76864b38ec72083e51c9e00d41a0829908c6136c285850d06be0c940438a9d068e308c2598c1e864b00d4199850b022a0d942a58c20812b142c28687c1073e37ac04a83251c110dd6285850d27c90d866bc818f1a850b361e083fe82e30d8414286650bc600d41a085970a16161c287837512f2029c0b8817d059a04442f443758b2e1814249850d0a16158401a83811c9210ac32b43618cca14342858561006a0d0414c836106ba0dd41c08e491c8610ac1e08ba5173a2e7c5d08ba30c1e16b431485c10a664f0c3c643758b2e1434287913706e90d8601a834105321994286850b0ac2136c14983811b5639247218e3d06c210ac09f83c1066610fc22a43818a1614341af864b000e12b42518bba86c300d41a093f3053214346d58e491c8638f4041842b07820ccc5cf8b9706920d8437d874f0701035e286850b0ac2393c72385fd0c0a115c71d844301ad199627f850d0a16158472780d30c95178e286850b0ac2136c01a85e3085e18743258e4909fa0a1471e86570666110c1dc84548caf165c30284931c9217f422b8e3d08862e5c61d84a5188d10be286850b0ac200d47238e4f1abe10bc3254633806a3944319864c8cab192c72946518422351c028804d0a16143447a8923126a152407f464d8852192e285850d153a142c2868a9e89570844028804d006a142c30c826f09560402320c3c11c8918be01a850b0c5e48846aa463388563932042c42b0109187630e80348c5f00d46d985151c3d18960be83628c47068c62d46219c9e13ac724461d885610cc6ae4619806a142c44088c7068e23c22f4d1351b0a065c6b645e3a7fa500a273ce4109ce36a22eed3e10011173629888f28a5b1ed429645a18012241c2a5890888db11b42ee409b813616821b2c37b06ca49641fe407b80f60002270d11706dd137e27084df1fb50fee22d83510c120c2a1c6c24702290bf622c805105f90d462fa85f908b50b4616885e914a101760289453071a0cdc312912f06ae0d442af81c300b901fe1fd807e8503173414085e287f70f941f48efe83c3078438d438187f60e1c1c0461787d20f9476e438187020e2485745f3802629521f0c3e118ed04ae4c189bb025625b22f5c54d0a9e27822edc2470fd9056e2ed815a8bd30b5c50045db89b61b3c95345cd8502290a26ec4dd21050b4616882db159516be2d78b8507ee300a2d7c3f325b50b5630a82d48b37110c2248f888b33273c4a989d10476272a243c54d090d1626516913923a514d629a8a0305ae29a22b8c21307e10dae0ab836a8a6b0b6c53482d115c511069148b70845b16ac120821304590fd65c8842715410f8e9cd85df01460e8449f435f8e2651da15fc2430b520fe210ec219057d07f630c860f167507b6307825d088227220ecc5070cae169c307854d0c52048c0fe87d10f9e1e443bb87750a6a14cc2ed8b4d0c9a07b41af83f507c60504359878300a6) (ReplayFast.packedGroup 6 0x3d607a8b35022626d488c826318924ea462b85050e5a2fc2089cc5f136a08fc07a8b35001215fc3ea872b050e2b0c1368113136a08fc10980f5166a446418781ea8227317c00489b5047e15fc3ea872b146a292a07ac00901ea2b0c4078c5a80df0ef403740f5847226d410c863f0cc2316c1248a4b002a4464121824b18be002418a8113026230f423f813701ea31642ea83f90e3209343c981971edd03d61248a4b062a316c12191190b3603d2098c249149618fc132801502620f9c624424b936a316c12185c70012199c62d85630d3e498462c423984723182124cc5b00121eac4da423989b22fc2119c5ab048e076e375877703b508ae2e0856284232c6c44a83cd177d082e18a85f083eb455c3ef8777063901be2e185ab042a024c123879304720c9c2ef832b03e60e2409e806e8383135c0e08bb503ea2edc5d885c3176606d43ef8777041628ac57094391759082e0e08bb517662ec40fa8bb7036a1f743ba87010c4e185416d8a710032151c5d69151275206e48f48b1083eb07d40e08bb50df22ea42678b84838307045d88bb3041628ac16d911d131d082e5c288810762133c5d441f5975607d42638bb68383199c0e041f5931e2ec45d58bb3042208ac0fa831904162a92115c21117662ec42e3824317560c4c5da860f0b5e0b9a108cbb317622eac58881c10f5628ac18a8bb10002090c12683d72071082e2438baf0baa18ec16b824303460cb44ad87268383263c5da81c1175a2ecc2d691c10fa21ddc9bb8bb08383263c5888bb3057207043cf8a2a83832ed45d9860f0a262c4410c82770afe16d44f8859f0fa21f243ea858300b21bac205872b0d7608ac0a183270db207cc12f81c084031c54351841483eb093415c9030800f499c00341f183461dca0f5c7d50e561f44375822b09320c9a0f2c23f1351035e06b8aae83b708e40dc829083af132c4e241cd839a15244f5854f13d907364f285eb13c5070e01b9247010905360a680a48203070c08041cb89aa303a0e1c4d109ae32020dec4110f0906de18782a682fb44fc1c782c3237207320b8c4cb099e2fb20acc30f002a099c096830b08220daa0aac2470fd1054e29d8a4e82a3436c0da414da44a017a04dc3f51619001e003809a827f001c1c840df800e037a09bc0072889043e003810e826b001c34d4133800e0562061c007018504c60038232825b001c14f411b800e4dc205ac0070169042e0039130820b001c305410387c20452080ccc70996328207fc6990f9903d6314854d09de07aa075c6d718ed03a62e0849081af0b5c08a40d385361bdc38285d90e2d02562c983b7067a150201bc0370a4e14fa048c6d718f5021e0e181b6810b02140a88fa2810b06340c98eac810717442c4404188c60eba01fc6950d9500de0c683dc806b171c8a04017802a0efa005c62d0269001e003806b00ce005c2448017000e002c01a83410b2e142c2c385f701ae00dc33f874b02f205bc1ef861d232a00fc137849d119100de00380d7002e002c01a83410956076c1b1816d2329005e00380510096002c2cb86050a161434020803709ee13d400b849301fe1ef46a2835f010e024425288a8806f0214003c2930106001c01b800b006a0d042c385f701a60a6404a867f0f7a1d2c34e837700f604dc1258ba081a7002c0418153006e4fd204ac293000e00dc01a8341053246f2041c0070106187401b800b006a0d042cb85870c960254069874b07be01f2069c0d3006e1a7a04ac0830dfe3924003861d052600dc01a83410532390c8de84e90129034e04186ff000e187432a40838526001c01b800b006a0d0408d4007806e020c1a68e4f029a002c0a980350682142c244839b05323904043800707ee0fbc61040838016020c21740a7828a4df2041c1791c3900de00580350082020c01b80830526002c01a80a701a603a4215861d02f2386a074c041001600d4075837481a7002c020874b0701029e04180410526002c01a86ff1c9210ac0748d1f078e03d4069817902d60f3c05340f580822e8c2858b9d0b0e48fc5d0823b145103a604180350dfe392421583830082136c005874b02ee358406980e9078210fc72181050cad03ae1e3837709f23482069c0410c0e142c2868b9f173a2e8c5d286290c221134514824f059e175c32740a7961e2e640ae8d848107005c37f8e4f0016161c2fb842f0c9605e433f80d31ca10106005803506820a6427c84f50c6500de27b84f50c820d2200bc00b09ee3942005c0350682142c2868511010601a402780511a8e002c4418dab123e072c2b9400b8106351c033806900d6005c01a83410a16161c2868511006e168400584eb0a7212246a38051009e00d4285850d1b764bf428a891e8017020c00b80d7001610fc24040378106351c026804b06c1002e6a3805106b60134005804f008200d401b8d771b9e38ec727813103e20ccc29881330d55020e00b80350682142c2c385110202020c075829907364fe40539287091235343c3853902aa10cc6d580f50ae6208c52640a781d600d41a080a702020a641cd83630106005c2c3851102164a1c24485470a7205540a480f5020605d48c5862e82174a1c2448787029206446bc40eb8106005c075850b0a1a04fc2ee40eb8106040400b942f250e1e1c6d580eb080e390a075c035078213b409b40839b52)) (q (ReplayFast.packedGroup 6 0x13c1f28f0100fe058409884f7032207820b0c8f50a9a23da027c051009e012c13c8ed30a623bf203fc04b009a01fc1f583e51d3d01fe028804b009a3e4c1f48e9c80431a0400988a4803f003c0cf804b009a0a4445f88ad02c2041c00f885702ce22a424f81b2803f01340258107115a008400f82f302d2123426088a6801f067c1178239001e0144025807f094613344744239801e13344a4422f833e08bc4a484d9001d08be028804d045e08e447488c908322384230845f0c8a216c2138840847308bc0cf800f11d2134c463422f833e003c028804b045e12a403f422f8b02067c00784d90471003e46188bf045e22b400788a900ae012c02681310f5e13dc43c88a5095a06ca007c8c30916003a117c8c3049e136c033806b091204c20cfc22f033e01440338065009a01a40358291118622b4459843b0c5622bc45d854d28021164453846b049642f2148c69d0286019c032806900d618ac25e84b705220a5414988f7091a240214ac8f5091a23fa149c3f30a9a09e2148c43b11e6123447e427980a2012c85c83eb1e0d067e117819e849f12fc453422f8d2a08bc27b823909b201940348255009601343a488b28473004c474422f80a2013422c80571186135447c42278b8a237a10bc1830e3a061a104c69524c1080e8bf81910d81053e12693550089052e11f89c482834164271905e808301043aa41298212284a08dc86d064e179c2238722821f125c24a85930bfe1a2a085c10b229a29a2085c10f150e042c1e5867722861644544410fa2f628840878a891486173c16e410fa29a29a408581af14b5042e08580092286004c528410b898a290a082c5c30b56091c10a868301261e841f140f99fda180c7c740f1852a3f8206ac181030a036c0d440bd842608ca04fd27b25ca18f408d407184721144941406f8b8601bc8b3405b81f249ea023cef3009a3a9402d816f008d016e026805e808f065c75a40458216016c0228fd700e2011c2b780d5029606a2038c0451fae011c085856f00e23cc40228fd7008e042c7db856f01aa016c9a5906520c2147c364921b0d7a512c82d409781b64d2a047c14f242e0e4c0789135224a112c09f4061a0f24812023c0471e62051402d86c3000a3b8c8228567015e4df406d92f520b639dc817813900c23edc8c99065058211b4047942f20c101860a2805b0d86159c9be905b1dc6036c73b80610d760a42030c0471e62411402d80af25ea40bc09c8567028a4df482d80bd0d86001401986c705b208bc996821720ce403c13b866d0a42505a023c061205e37cc0788145208a4f441c9912502ee043c1608e7720c2419480d846d0282011c04b408f817e00c404740978062051402d856726fa02f406a905b1dc6023e8ee805480c303c4047405b85263dec02d806120c204ec79880f1028240bc047c10d20890186822805b05263dec8e48061242e1e9c7988139205d018602d82931ef637cc228844b020a005489a8f310272023c817405b812e016c83084f520b60a4c7bd8061089e414c1f2837b0092419426d81291f6e05aca098f3100664f64201904520f20b04236809f28c104a61498f7b00b64184030844f20a610fc27a905b20ca136c0cc8ee3285a01c69938e7680c30a4c7bd81271f6e4f44011819928d23b8a02dc2931ef6016c798921700b63cc404b8463053610fc26d806108e60e0c14c406182d60a6c8328fb7091e136c3af872f095e05dc73b83c70531016e04b805b20ca118c1498f7b009a136c27d807120ce0e2c030843f282a3edc83c904480c3419c1c5906505263dec26d81271f6e50542219053071e01849e8405ba0ca016c28f8fb70217025c0b7903e813f0f1414f405b812e40bc1138e7720ca10b426d86cd0ec6027c83386c90db60a4c7bd814501b6016c085839d0696080c0f482092036403c023827928223564289904d07a61cc2085c05b05263dec0a2902f044e39dc832842d09b61b343b1809f20ce1b240198df320b60e1c127843f27a204a49938005230e11b42ae82c1046a0b14085405ba05e089c73b82931ef6419421684db0d9a1d8c38f805b049e10fc0938fb720ca136c33783b9262e06647714227a0ca10b426d86cd0ec6027c38f86c90db60a84833839d20ca028c1498f7b09b601147eb814501c60d2c113820304123edc80d848f201e19bc258827928220f1c28e4227873a0d2c104816f044d0a8636687630d921af4231906505263dec26d905b0a060e1c1e28145049e117421f86ae8527025c14993d903363b8a14fc16d1ced0a6e832906108560a668268df3008a3f5c0a582991ef603c41c99125226a04fc0bc841b09f641141ca834b021a071e1ab81c708790a660228fd702d60a4e0cb8fb6812f3f5c022c045033a1ab49188536808b067404b818d1f6e411407c810d008a4184272819d1e62419427f842d01e90a4602a9064851316046ec4097a08a0a240a48193031a3b8c7db80f9258a4cd4225932720a610fc0c98ee3031a3edc04b819d1cee48140d182ff02d2124c83291ff285a416a144d04520f206347db4285850a3b9c1f28ee8850b0fa4362426f888a3e02120c21304820fe208cc6390231093e2168472849711242218f96849304fc13282ca825704ac08a42398236451a0a1c009004a03d209bc62725f249bc5384131809a130a089c5bb0285) (ReplayFast.packedGroup 6 0x3efa024d0a1285a39f2021c1e900ee388c0478f3b00660f942f0942d212e39f402180c525d63bca021c37b00921aaca30873d07720cc452e402b8ef20274227909921360f941bd8043009210fc0a28e23228e01c41c980151e7600cc242804501a2088c84b80ab0e8a0304838802b0272018a021c0971cfa04940c281251e760274090844f213205149ec8ef307d6424c08682c1090a41c4810804508da04e4118933100850496711808e813b051409281271f7e008ca34809c805741c40f781f703f607cc810903f214600ac80a4161a42e0e4c09f913481ef0df41c19099066e425a015c1b101ee00ac83886d5212503de11a82051c4603dc138402b859e008c015816106090a4e24780c885233e1c0cd8eee84eb179479141bd837a06640cb8e98837b3ab40cd8f4e81d318a42d4854d01d21d04381413789ba4212094c5c12651007600e814f00261a7200ec513091600740948b3f14aa16b412d861f0ead04a6245804118fe2ff41d489c104260ada00ecc7f0082007207ac23b198d010602080f5026e06f40948c78837b010408a80f5026e189c0d58c650a0a16c40848255074a1e5c4dd40f5808203d463c8a4f022a0ce44dd40f5808203d4527811505b60c4c4dd824d047e408c97b910b0c463f3207ac3130d0200fc99e89bb049a0ba4168823f2045010609b80f5008204a628c842480830c4c07a80412752091c1268a4d18ce0b6c811881505d103d602080f52752319c6358a4d067226da07ac041035631ac0948c67048e06d43ef87770cf62fca020c291008203d41888267002a14f45d38c7d0377153c12385a5037606e414b82cf064e1c9c3bb857b277503d652a823b18f9010602080f50d2a08e2020c29109b6010434e814e808304dc12381bd0b8e084c02085a50a0a196c1d293bf10e506f612384db137a153c11d8951002a0c44133829304ea0e9425a840f13621e8c31e813300ce1d9c0de4293821207d2148c4d1026d0a1e29680ba84f30d145aa4275893a128407a4251809e094212bc60f2792496a027c97704ae004c027426b92f6133c4ba425789b225d2128c97d098a25d2027c24d009e260a11ec2af08790706064847f1906119486141a9949e319437e8b38827f191409f4079a5020304844404184721a5412a80f5048e093403c8041097611fc3d780c880f303d4940807902de4f5c0e04079821216f429e828b0bf201e4932835101ab05c40644079a26a051406a81a902da4df403c823c8253095412b82510b7a0414094425184aa09ac59d89bd08f231143d7825084d709542de8105067225da12bd3a9048e095c2de855502a229349c5895082a30b6c0a84257a752319c28285a504c603244de872d17f109565d081f5174e094c5d2898d035a2c3c5d1938b06722e740d58a28835b07d40d64253974207d45d384371745093e8c680c11fa508e612380d883eb2e0c0fa80f504722e9437c824b899e032211ccba31742183c11c8b0f0e1e263211ccba1170617144c6824304722a8c9ea85d50ac62e7a11ccba10c1e0eb20fac4c5170506b60d68ba6838312ec064401f8b86007a0d6c1c1173e06b44c68ba504ea169c5d041c183ea2e8c2a68ba0835b2e8c2bb8627131a11e4516835314521f7c12b801503820c5432f80c9170606b42d1867e843b0c5428441f59746189c0fa8ba0819304dc0648c52826f00646284113874602c42e982190cba08fc2db880b02261bc42f782ea803307ac18a8a49026e006459981e30dfa03d448c8c4a826f31540f5831514920064599862705b61bf430a8137033e27dc62541eb98a2313c0648c5303d616f45cc824700322ccc10a828b1896203c0dd823b27762b040dc8a490e4e3bec21e41eb8192314c1458c4b0cfe314400a823b1491032662785a700322ccc4d982010de208740648c50803307ac4d98c4f0486006462a823901ea1a5406c4239989e26cc121801918aa31441178a4905b618540d1832d0e4e1c943ba90e3169a30ec626863d108d00666288681045e29240f582db003108be1178ac1047207ac62882d7003108e662889b3045e2b040f5821302aa0934627810917320b5c2438045189a1a5431d85d5057e03d43938b94845f08bc40a8c5503d626cc62881ab189e4e2c62541eb98a631442da89b3042608bc11f857f0faa1cac1438ac104da07ac19382db149108be117867918a908be189830f18a629244d98c4f0ad22b0418c8c5117de313c8d785d30486158c626401998aa314462793a90032312a0f0d2cb23e643920ecc60f0b96111c3c6419f84b60a748f440d9849a011205ac5950b1a036405a4191848601120acc47f06f1003e007815882d3003c1fd4161801e09aa098c00f05a5020600783b0802f003c00b407f801e0dc2035c00f069d01a6007942480cf003c1854065801e0bda028c00f05e1013600782e4805f003c017404b801e0202023c5c503b1003e028800f00960134023813109ea015e279805e808f015c023800f00a213e4032804b009a01a4129801311b61d843fd4051801e0194035840c801f003c023c04700ca01a412a804e808f22cc02580470162201a027c247008900862e0854d279d007e34187a10639003e00786810876007c010801311a90086007801f004201fc0cd800f003e008426a804b00a2003c00f802100ce0194034806b0c56))) (q (q (ReplayFast.packedGroup 6 0x1c8c3d182cf006a29ac51981d3033a0fb403184fc8093012406180c9099e267a024c951137e186c2d3825b249e00de0ab815d22520322016c60f0e1d000601b8001022a01243408013005a26ec62181ad099603249eb81570b6a160a016c5b321ca1f244dd802d17ed00de01b800180921a0400986950002311c26a8bfa800300042d3804d0402090c2e387230f461922026c63f137a26c44cf84cf03b203244dc806b076a17540ef80768093003c34080131642135459840378d2a1a04075402f8b8e17144a7400f805e291c40a816f001e0934918809f014d00be0078061005e00dc918800f049a0184017804d00b900be017800f0092120c0b2863d0d26165495480c4809300bc00787cb00920c3413380c48093018400786610b2a1a4c2fa807109fa01240424061801e02a4007802f00c2460405580c480c34b8c0de402f801e0184948808100c200bc055c30f02d60392017c02f00c302040308a4702de2052030c081001e0184054d27b25ca016c07d863d0cd60c32030c08105d2003c27b84f900c21f2c97180a90b2a1a14186860908b6037a054c7cb0d2618f406f4061a7b205ac8d7918102c605b40b7827303ce02ac030912f16960324054817080c3116403082851802407455a40ab815611640308285134102ae1ae912f07b22d2c4cf89bb137226f40748254815318f417e4081801e4604040824d014f0dfc0aa837f099e091c0f24081801e48c4523921b09fa020423e81c281034a0c01b406180c23e042218f7e80bb150c54b803a809b091c2a1403b847e26ea017c30f1029003e18c80a7001e00bc026830f00750136174804d072605fc993805d1d56064c7d0405d8332063475c404d85d2080a01dc18303024c9c1c98106805f029c3438681005e0054133830f0102019c05a402f8632036a007d2e309f2029c18c86870d2a00ec0078023002a099c187812d010221bc103806726da08840888177005e0cec340804d00260952026c24d01aa0aea011c24d05d21c84908838d08a6034425284ad02aa117c039824702a60784557400f86321a0400780230102004c168402386321a0429a8013045d003e01d83190d0e1a540119211071a114c30784cb00e6003c06d402380760c64011804d01ad008e12681a7034a13dc27c83190d0e49ec9728023227e02a4a2982bb0155013618c80db014e093427c86a7059e00ec34a8681036e05dc00985fb0d4e1ad431883c50946094a01dc1a509ee13e405383190d0e1a549eb805d25ca0e4c026913f002a02dc076817b07b244bc06280150c1a09343909211071a091c557925b0f9e00ec2ed40ed802a183412693d7030a028c06287212422055412384cf13e226a202ed3d7063201740bd817702d2039417480c501bd0396133820681bf093439080d581be055202ec24d27ae069c0d29365076621bc17480d503161c8490881550946017401482fd01bf132c03940d5a6ca21bc9eb80c4814f0c640b3816305fe0c040af80a709f205ac27b816d034a069c9ec805b040e035406dca9705a1035612682e90d2a1a040c5801300ba095406484a52422408a02ec3d900ba116406a405da4a20d4402e40a78cc21a2418c816306060bfc05392310ac9029e053941301be13f2068cbd71f75032e225813e80432bcc0688ae7019600840098ac480432bd406d8af70c1e032c57c926100422bc206dcaf501a22b9c0658af90d2a082442e8af10ac2281c174854d0a3503460688af715ea036c54c826309762b7206dc1a309b6078c0f88a070e5204243528ac515561ed41fb84a709e1034635084db01e5032e26c8ab8818b0a042678534817f0d1408040b5802605c411740ab8d02004c0fa40a780b60e4c0c34097812e08da04fc26d026102760ff808f02e610cc13a4097885a244a047cf8d1dea063c7f5407f862e00aa03bc54528be1502039c247029501a6121811a80c719141244061822e09ba02ac61108e10136330809e8093167405a4043825a04d2019ce570336398a015c02b00223e2c643819727b23efa015c02b002248c4151402b80223e2c7df802b03123fa2015cfbf00223e2c0ca8032802300447f488eb031a424c7df90dd00c10046008909b00560fa4019d2e31de500ae019816b1f7e00ac84e801121360e1c2718177214239f41e280cb0afa50da019c02b002213ec015909d1e7604ec008909b070e138c04e843f01ca1d7c35c80331f7e05b49ec8e7d1de601548504033a13a3cec21f909b070e138c07682888023029c04e843f005642740a290a100863efc0b592451e7605b4019813b085a39f40088255078e425c1ca93a48023428426d83b900fe10040f493d9000a3bcc00880bf0d7601cc029909707160df407b8357214642642af836e808702740ab91292142123c015909d00863cec02480c9214200ac84e8e230856425c1ca926302c10126015909d013a42840218f3b02ae44a424781451c4601fc200913503d610ac0b08393212e0cec17181c68087055c894842d052500ae850802b024e3efc247814527a2485c07e8f3b092a07ac219926b212d00ae01584f52136136c0a2843f08f6113c84c837b07ca010c026804501a2012406d8069058e083c81090a30bb214c41fe925906d1010e838844f213200ac23d843f214213d484d84db028a388c0478f3b027201240b680690086) (ReplayFast.packedGroup 6 0x42c2025c00b00960c4c015404b801621740278035007e015402b8b570096285a02bc035009e002c42e803f00ae042c19a89d080af013c005885d006a00fc02a80c90776136451c405594da2d6c37e8cca807f00fc531404d809a2d5a029c0f51995013e027800b0efe05bc33e404f801613fc027807502920532027c00b0a02098c3b8913723fe0c82026ca1716a208ec5aa40498016217201ac00b239d00c6126815500890086135800d849a0642005c00b001a00d200fc54d0251003e29287a2801b003c006800b002600043e68b3f048e1e242f9831502122b841328255037631aa007c00b002600e2006c00b0026000463e400b8016003c14783130019003e0058115001a003c33a85c3042a1a0c1de810504664c9437287a111321c64037400f801a19d400581150b86003c10a8093003e1a0c1de8635020a4c9401886e511322f54195832723f615442a9813d018e0b82007c00b07190036006853d0bf2002c00792710489003e0058115001a16f4082828e801b003400584d917210036005800d04c60912006c00b022a0ef4147800b80160c4c005800d0002008400740278c22185453c400f801e00341748001004e0b6c4d24027849a282c2ed82d7004d00e613180408017002c1e4800f8732003a013c323204900861918282801f091c005800d036a4d0c3f080210e5616e419382db275248fc4fe400b801a000437082150016170c12381b526861f7c010804905150036007800d0072189c0278339145a287c3ef85d1042619645948ae102122dac3798b1a801f00e4007400d80720034013826300a5009e0138627067228b43ef86f510162902013c26d05e6189c0d5855506220a0c2c285a30b7a013428280550fbe09f42a3802717b611d44f5821307e2098c65e40278c861504013823c80ab189c516834500a713444e7404d93c6339c041864303a6009c2a2854127620a5a006c26d0072189c28385c9001a06ac2aa83110b4616f48aa87df04c6014c13e804d13c5014e283852f0a920734026cbd30ae232d2006c24d27521724283852f0c4e158402691550f3a0c1c3ef87dd00a6474437a877520c629c453c89570c2216c491a80550a2e098c209879703aa0b7c2158a67015a0e940064053847e176c95889e2809b14bc0e68339123500e601c828b062600e414582470b8606d43ef8049017a085402740398b56189c02682650072153c18e821d0f4900e601c85ab048e170c313865900a606d405c87df0fb61f842a686eb0eee1c543958b1307da015c04982150a4a01bc05183a1023a223a02bc6eb0b562c5c53a804f0c86090411680a326a5014e1de81b50fbe1ddc5378b248073013400a85ab048e170c31384db062214f40da934301721f7c3ee87e10ab615643bb87750e562c4c01c832d019e098c02086130342014c53784d11815014e445888f09b2518201cc5c3009a06d43ef877716261bac1239343049a0054188853d059e10f40dc903b007208a41e28994809b091c9a1804d09b228f2026c24702a1012e19c826a809316ac0ed403f96a24be438c86f51396202c605401b96aa006c08a40378c2e0832019c69700021a7a003cfe3233e3f32001c0c3000e000c22f913701ba44a48ff803700a613d418f8224800f000c27c84f3076a012402640038006001c27e94132251001e02d91288007000c00380010d2e098c18f4007835e117c18f4003800644a49ec816f0521000e27e87af0cc644dc0b285010b16164c39c800308be03fc00381b301f2023c26c83c10135000e001803f155e000c08a84270689000e1268049226e162c3d7912908be015c02e84fd0a0211f40008697247e2f9c18f800305160bb410b8397264e034a001c04900ae017427e847d225244dc2c587af08be140423d80010d2e48fc5f382e901660c7c39c85930cc605d400380e7009607a40d98033011e03e404e800280bb012489b858b225205bc02e84f7005501760e780530e0e1a5a02bc0490f5e015c0d384f52246116202bd13723fe01241da80570099014e1da84190e1a116416184fa809b10643868459058613f2024c7af2252016ca098147232500de02d941309fd00d600086ca801f000434b803f0017002c268800f02122efc10f8c0e805b1364607400f80021a5c005923f00021a5c2c586e1155e002c061803f0392189c03684d71389002e0008697007e189c179800b0c2a0b6c12d83bb055a067c0d487b90372277c538400b80021a5c01f84d91481000634080130002003c34a802d00162a4459e8b3903fa0eb2005c6950d02004c000800b159a00b43078aaf0e1e258a005c02d0d02004c000800f0d2a136c005880f0205002e12e862d05ae183c0f689c90aea1c2439187bb056a002c1558327065240d40fc80cd0716014c0c4884311ad00b634080130002003c34a811515962cec04889bd011a31bc2ea863b083d000600786950d02004c0008b3d001e0004027868100262ce4121863f167607f4091822b0fa2211c53a40018d2a1a0401680eb005a00043408013006a16cc0fa87af04962fda01ac02d0d02004c4dd802d022a00043408013006e160a016c0010d02004c34a8049006a01342d3821b005a042a026c6950d02004c0008049006a294c3d58090806b1a5434080130002012433080c3019200d42678bfa806b169c10080690de2)) (q (ReplayFast.packedGroup 6 0x1600680050002498431e8529034a0062006c0010636001497192610c7a005427d842305820af4008863d0002498427d842301c6460c2c985950b0a05e40b7817b014200341a5840907be44bc22b8051010e11ba006c007000213ec1ca84010c8e013c02282550192006c25284cf17c5001600280010055001600e8001035e118c0ce80050a52003200ec0010471006e7e381991e190036557800d000e1c42006c11505ae4a2c13f4005800206bc27a92e3000a006c00686ee8037001c59c8b7b16aa2ca42518354801b00040d78031000e086400284cf17ee09ec6184005800206bc002819d001a006c4d584cf13a1006e53587230d4608040fe8122801b001c07740058002460c0bd875308f613d49719261000a003400389ef135a266c097835d01d1001600092e3000a498431e81af087e136c0ce860f02461f543958a6b04d6006c1b9856d0fe2262c02389968037001c000918309f618f40d7844b02f6010c3a9801b06320c5a00dc00725c6016c18d80c5004500660be84fa802f1a4434785931295005600081ae801f00040b3810e8017001c0194009800e000c22f803300fd001e00380090192002c21240078016160425d8007001616040848009002a042c00e800f005d005600480250212006a003c00b0b02007c003801515c20c540048027002e2d5c5aa808b0041005e004865d042a00ac0458bc1196e04540448c10802b006400f800b0b02001c1338315002a00240148c831782068c01a8ccb0c7a04cc0aa824d002e019c03291bf196e0c641a380ab1fa100d6005801f0b02082c0034029800e0c5400a800b0fde00240458030800f0024003801b898a28e2003c009001600945e0801b16ae0c4c08a824707ee068c126903700fa001a013c01500160bba00fc4bb004d005e2dc80168033009c01484b5001200d400c8109003e298c01f8a67007a28e200fc109003d006601b80350012006465b8bc1022a0fdc06490d5249a1d642bc877716250066005869d0012006201bc009006100d601a8037001e00dc01c803f8212042a01cc43f006e002400580c908ca042c5e0847f06ce0c5408a83f7048e07048cf9038806f473c0048019004a00245708a6c806b00bc9d480250b7200245ad8a1705f200660458018805f00249d48b56805312fc013401f803a002600581430012007c01482630f5e13044128a59146e2854414804080530094131802900370094007c25b006a0452004c263003e002408a80251482287c518811312ad0026131801f001e0024014801b098a2842014c4c5165500260058009004a2862007c029003e002c32e8215048e16ac0178009004a28ec51785c50cf60e8c007402f806a07c412d87270eee00bc5894029803e002c0ad80250551007e91f858b092610642ff84970b0a01ac13480290016042420283b515c20d640a1847f007e02bc00f93d105664f640b680e10ad60db40e280390576194c01b8141051a2e3a020c2150cba17141f98247162616ac3d187ad0e2a1b9c292872b0f260bd4a1a83a3074e0eac195826104be1adc02c403f8016056201cc00b00e6130425c4035a71a47540f840278016050a012c00b0036050a00fc00b0131006e0d182db004a007c00d8277001600fc01c87b5004e002c3d781cf225201240b2840520f20fdc09b40278192010401382470b5600d43938777044e2c8201fc01f00360094005807b250212ec005827715060a2c7f38217003a137c1e891368073007c00d80250c2a09dc01c87250e521c043ba86a5169a438405d82d50bda151c01f80490976151c30a827705920072024c7af0e6e073c894816528a644d412a9079169500fe012801f0c7a006c1fb84bb09e2131425380c9226e073c1da8ab317ea048408f8094807300d400d401f80360b6c0d1801f0072438a00fc03f04c6068c16d801b004a185413b800b03c6091c2d5823b006a007c5a2872514ea1dd42ea863b13aa151c143403f807e078c25d8b40807f09dc25d93a9003900e63e1872b006b091c197401b8976006c00587b50069006e00d827700162a0c0d1824f03c600e400e93a916a900e6131823f04a1006e01a827705b6068c00587b50072126c25381e3042216f401f928120d60c4c0bd801b2356287201fc00b1fba3f6423f83130f5e006a01cc00b00f23f7a01ac1e300722ce200fc629003d00960d1802504ee002c131831300821ed401a928105b603048354035801601043da827705b6002c01a8fd8804b068c16d84c70016078c59f87b5004a1c94194403595063f92012c2db0e021dd401290e101760d042f6854707b61102013c15d0a5500963b790e716e2002c34e91ce803b0074026800b004a131c0a140258016009c00480250081009e01382fb00a632ea013c1a3098a002c29a82e9004e02bc18981d1202206fc605402786263f6200ec01d066a166200ec2f3007d002e01a801d1232002c42e86f9049a011408a80270bb60124346823f13c61bf41354049801616148cb801d0baa217412680450bb61be401a8919047e278c0e6834304d5009e01a800b049a01140138585232e08fc09540278016007442e80352306246412680450df20ba406b8e13006201cc20b81150bb60ba40138aaf01ae09647078118806b002c11c401d80aa012c0248035003a200202ac4d10095013e04b823707aa) (ReplayFast.packedGroup 4 0x1608e40058001049a0062000c001098e000c003802a8007000426380070022000425484db000605bc00b86c30035000e00081a3002212a480240018002001426b800900062712004c001000a00242ab80108013000400180be8003050c004801504f2050c0048001001a055c0078030801b49f40084009802221d40a18015099e2ca2002c1430026053a001c14300220014004800d00061ebc5428be503ba1f24205845f16fa0c24968400d8012001421a400982861344004802c800b050c00081152306164c00284ff001a198400a91370636007416d801f0196017c91880a4803f29042678a66803b0074918805f05623f840c98eec803b029415880f08023002c0084005800a003200cc0190089005e7cd81971f8d003e000810e801b003400e80010dbe005c010400d803a003c000801d001a007c85484a317ed007e00086df003a075c00086df003a02c400f815d1df248c47e0400d899e003200fcb2909922d2200bc001002d0066123803a802b0074007c0190002003c2df91830dbe007c55785d508c6045431b82d704ad003e00780150043072c6404015801e00542658c02803f000400284fe80330004008c01101b1005626a8468800f001c36b4011800e4842006c0071861))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30532 : (runProg 6 (evenMask 217) (s30532,get4 s30532 0) p30532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h30 h31 h32 h47 h64 h78 h86 h87 h96 h103 h106 h110 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30532 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4232 u87 87),(R Z7482 u64 64),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),(R Z5317 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2067,(R Z5720 u103 103),Z2067,Z2067⟩,⟨(R u121 Z2938 121),Z6513,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z174 68),Z4480,Z7713,(R u68 Z174 68)⟩,⟨(R Z1314 u30 30),(R (R Z5412 u120 120) u124 124),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2290 u106 106),(R Z5792 u120 120),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3211,(R Z6862 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z431 65),(R Z4640 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,(R (R Z5503 u120 120) u124 124),Z1485,Z1485⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z5867 u124 124),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3566,Z7020,Z3566,Z3566⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5230 u87 87),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u4 Z1831 4),(R Z5585 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z6246,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3776,Z7243,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4274 u106 106),(R (R Z7596 u30 30) u64 64),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),(R Z5337 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2128 121),(R (R Z5739 u103 103) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2977 121),(R (R Z6566 u30 30) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z225,Z4510,(R (R (R Z7765 u30 30) u64 64) u110 110),Z225⟩,⟨Z1341,(R Z5443 u103 103),Z1341,Z1341⟩,⟨Z2353,(R Z5813 u120 120),Z2353,Z2353⟩,⟨Z3317,(R Z6913 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z535,(R Z4678 u120 120),Z535,Z535⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5532 u103 103) u106 106),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2602,(R Z6026 u64 64),Z2602,Z2602⟩,⟨Z3614,Z7071,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5259 u87 87) u103 103),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R (R Z5668 u106 106) u120 120),Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z6318,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3826,Z7296,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z88,(R Z4332 u106 106),(R Z7655 u31 31),Z88⟩,⟨(R u22 Z1186 22),(R (R Z5369 u103 103) u120 120),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2193,(R Z5756 u106 106),Z2193,Z2193⟩,⟨(R u121 Z3039 121),(R Z6658 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4550 u103 103),(R Z7832 u64 64),(R u4 Z339 4)⟩,⟨Z1384,(R Z5465 u106 106),Z1384,Z1384⟩,⟨(R u47 (R u15 Z2408 15) 47),Z5830,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3382,Z6939,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z566 4),(R Z4718 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1712,Z5551,Z1712,Z1712⟩,⟨Z2661,(R Z6086 u110 110),Z2661,Z2661⟩,⟨Z3645,(R Z7162 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z888,(R (R Z5276 u87 87) u106 106),Z888,Z888⟩,⟨Z1935,(R Z5684 u124 124),Z1935,Z1935⟩,⟨(R u53 Z2807 53),Z6402,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3862,(R (R Z7369 u31 31) u64 64),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4398,(R Z7681 u64 64),(R u4 Z157 4)⟩,⟨(R u57 Z1254 57),Z5390,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2241 u111 111),(R Z5773 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6752,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4580 u106 106) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1418,(R Z5484 u120 120),Z1418,Z1418⟩,⟨(R u47 Z2458 47),(R Z5850 u124 124),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3501,(R Z6978 u110 110),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5211 u87 87) u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1782,(R Z5568 u120 120),Z1782,Z1782⟩,⟨(R (R Z2713 u120 120) u124 124),Z6162,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3729,(R Z7193 u31 31),Z3729,Z3729⟩⟩,⟨⟨(R Z964 u87 87),(R Z5298 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1976 u110 110),(R (R Z5702 u120 120) u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2885 u64 64),Z6469,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3886,(R Z7443 u64 64),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4242 u87 87) u124 124),(R Z7502 u30 30),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),Z5322,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5725 u103 103),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2944 121),(R Z6518 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z181 1),Z4488,(R Z7723 u110 110),(R u1 Z181 1)⟩,⟨Z1328,(R Z5416 u124 124),Z1328,Z1328⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5798 u120 120),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3246,Z6885,Z3246,Z3246⟩⟩,⟨⟨Z456,Z4656,Z456,Z456⟩,⟨Z1497,(R Z5507 u124 124),Z1497,Z1497⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5871 u120 120),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3574,(R Z7026 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z706 15),(R Z5234 u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1837 4),(R Z5656 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),Z6266,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3783,(R Z7252 u30 30),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4279,Z7638,(R u65 Z31 65)⟩,⟨(R (R u22 Z1097 22) u30 30),(R Z5353 u106 106),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2143,(R (R Z5743 u103 103) u120 120),Z2143,Z2143⟩,⟨(R u57 Z3001 57),(R Z6594 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4524 u103 103),(R (R (R Z7793 u31 31) u64 64) u110 110),(R Z277 u86 86)⟩,⟨(R Z1364 u31 31),Z5447,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2360,Z5818,Z2360,Z2360⟩,⟨Z3341,Z6920,Z3341,Z3341⟩⟩,⟨⟨(R Z544 u79 79),(R Z4684 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R Z5538 u103 103) u120 120),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2609,Z6042,Z2609,Z2609⟩,⟨Z3618,(R Z7109 u31 31),Z3618,Z3618⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5264 u87 87) u103 103) u120 120),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u53 Z1885 53),Z5672,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),(R Z6334 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3830,(R Z7306 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4351,Z7662,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1200 32),(R Z5374 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u47 Z2207 47),(R Z5761 u106 106),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3061,Z6682,Z3061,Z3061⟩⟩,⟨⟨(R u4 Z346 4),(R Z4560 u106 106),(R Z7844 u110 110),(R u4 Z346 4)⟩,⟨Z1390,(R (R Z5469 u106 106) u120 120),Z1390,Z1390⟩,⟨(R u47 Z2412 47),(R Z5835 u124 124),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3417,(R Z6945 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z581 68),Z4732,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1734,(R Z5555 u120 120),Z1734,Z1734⟩,⟨Z2667,Z6102,Z2667,Z2667⟩,⟨Z3674,Z7173,Z3674,Z3674⟩⟩,⟨⟨(R Z911 u86 86),(R Z5285 u87 87),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1945,(R Z5689 u120 120),Z1945,Z1945⟩,⟨(R u53 Z2817 53),Z6418,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3873,(R Z7397 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4410 u124 124),(R (R Z7688 u30 30) u31 31),(R u68 Z162 68)⟩,⟨(R u121 Z1270 121),(R Z5394 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2246,(R Z5777 u106 106),Z2246,Z2246⟩,⟨(R (R Z3180 u30 30) u64 64),Z6800,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z387,(R Z4588 u106 106),Z387,Z387⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5490 u120 120),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2465,(R Z5854 u124 124),Z2465,Z2465⟩,⟨Z3530,Z6986,Z3530,Z3530⟩⟩,⟨⟨(R Z651 u79 79),(R Z5216 u87 87),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1790,Z5572,Z1790,Z1790⟩,⟨(R (R Z2717 u120 120) u124 124),Z6186,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3738,Z7200,Z3738,Z3738⟩⟩,⟨⟨Z970,(R Z5302 u87 87),Z970,Z970⟩,⟨(R u47 Z1986 47),(R Z5706 u124 124),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2920 57),(R Z6477 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z4196 u87 87),(R (R Z7452 u30 30) u64 64),(R Z4196 u87 87),(R Z4196 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4249 u87 87),(R Z7512 u30 30),(R u1 Z16 1)⟩,⟨Z1023,(R Z5329 u103 103),Z1023,Z1023⟩,⟨Z2083,(R (R Z5729 u103 103) u124 124),Z2083,Z2083⟩,⟨(R u57 Z2948 57),(R Z6530 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4496,(R Z7732 u64 64),(R u65 Z206 65)⟩,⟨Z1333,(R Z5421 u106 106),Z1333,Z1333⟩,⟨Z2320,Z5802,Z2320,Z2320⟩,⟨(R Z3261 u111 111),Z6902,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4664 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1533,Z5523,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5966,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3586,Z7037,Z3586,Z3586⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5250 u87 87),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u68 Z1853 68),(R (R Z5660 u103 103) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z6286,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3789,(R (R Z7264 u31 31) u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4290,(R (R Z7643 u30 30) u31 31),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,(R Z5359 u120 120),Z1135,Z1135⟩,⟨Z2153,(R (R Z5748 u103 103) u120 120),Z2153,Z2153⟩,⟨(R u57 Z3011 57),(R Z6614 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4538 u103 103) u120 120),(R Z7811 u64 64),(R u15 Z301 15)⟩,⟨Z1373,Z5453,Z1373,Z1373⟩,⟨(R Z2371 u14 14),Z5822,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3355,(R Z6928 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z551 4),Z4692,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1659,(R Z5542 u106 106),Z1659,Z1659⟩,⟨Z2623,Z6054,Z2623,Z2623⟩,⟨Z3632,(R Z7117 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5268 u87 87) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1905 117),(R Z5676 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 (R u22 Z2760 22) 53),Z6358,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,⟨Z3835,Z7337,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4366,Z7668,(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R Z5379 u106 106) u124 124),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2225,(R (R Z5765 u106 106) u124 124),Z2225,Z2225⟩,⟨(R Z3075 u64 64),(R (R Z6698 u64 64) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4566 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1395 32),Z5473,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z5839 u120 120),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3424,Z6964,Z3424,Z3424⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5198 u87 87) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1744,Z5560,Z1744,Z1744⟩,⟨Z2678,Z6118,Z2678,Z2678⟩,⟨Z3691,Z7180,Z3691,Z3691⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z5289 u87 87) u124 124),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1954,Z5693,Z1954,Z1954⟩,⟨(R u53 Z2821 53),Z6442,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3877,Z7426,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4418,(R (R Z7696 u30 30) u64 64),(R u68 Z166 68)⟩,⟨(R u121 Z1277 121),(R Z5399 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2258,(R Z5781 u106 106),Z2258,Z2258⟩,⟨(R (R Z3184 u30 30) u64 64),Z6823,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4600,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5494,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2480 u64 64),(R Z5859 u120 120),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3538,(R Z6993 u30 30),Z3538,Z3538⟩⟩,⟨⟨(R u78 Z683 78),(R Z5220 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1815,Z5576,Z1815,Z1815⟩,⟨(R u53 Z2723 53),Z6206,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3746,(R Z7229 u31 31),Z3746,Z3746⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5307 u87 87) u120 120) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2033,(R (R Z5710 u103 103) u106 106),Z2033,Z2033⟩,⟨(R u57 Z2928 57),(R Z6490 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z4205 u87 87),(R (R Z7460 u31 31) u64 64),(R Z4205 u87 87),(R Z4205 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4254,(R Z7568 u30 30),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),Z5333,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2121 121),(R (R Z5735 u103 103) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2952 57),(R Z6542 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4503 u124 124),(R (R Z7753 u30 30) u64 64),(R u65 Z213 65)⟩,⟨Z1337,Z5425,Z1337,Z1337⟩,⟨(R Z2346 u110 110),(R Z5808 u124 124),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z6908 u31 31),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z512 15),Z4670,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1592,Z5527,Z1592,Z1592⟩,⟨Z2582,Z6006,Z2582,Z2582⟩,⟨Z3594,(R Z7044 u31 31),Z3594,Z3594⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R Z5254 u87 87) u120 120),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u68 Z1860 68),(R Z5664 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z6302,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3806,(R Z7286 u64 64),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4306,(R Z7647 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1153 u31 31),(R Z5365 u103 103),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2160,(R Z5752 u103 103),Z2160,Z2160⟩,⟨(R u57 Z3015 57),Z6634,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4543 u103 103) u124 124),Z7821,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1377,(R Z5458 u103 103),Z1377,Z1377⟩,⟨(R u47 Z2404 47),Z5826,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3373,Z6935,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z560 4),Z4706,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1692 65),(R (R Z5547 u106 106) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,Z6070,Z2648,Z2648⟩,⟨Z3639,(R Z7124 u110 110),Z3639,Z3639⟩⟩,⟨⟨Z864,(R (R Z5272 u87 87) u106 106),Z864,Z864⟩,⟨Z1924,Z5680,Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z6378,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3858,(R Z7343 u30 30),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4382 u106 106),Z7676,(R u4 Z153 4)⟩,⟨(R u57 Z1239 57),(R Z5386 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2237 u111 111),(R Z5769 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6725,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4574 u106 106) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1404,Z5479,Z1404,Z1404⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z5843 u120 120),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨Z3491,(R Z6972 u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z611 15),(R (R Z5205 u87 87) u124 124),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1763 u106 106),Z5564,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2683,Z6142,Z2683,Z2683⟩,⟨Z3712,(R Z7187 u64 64),Z3712,Z3712⟩⟩,⟨⟨Z938,(R (R Z5294 u87 87) u120 120),Z938,Z938⟩,⟨(R Z1972 u110 110),Z5697,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2878,(R Z6456 u30 30),Z2878,Z2878⟩,⟨Z3881,(R Z7434 u30 30),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4472 u103 103),Z7707,(R u68 Z170 68)⟩,⟨Z1302,(R Z5404 u120 120),Z1302,Z1302⟩,⟨Z2268,(R (R Z5785 u106 106) u120 120),Z2268,Z2268⟩,⟨Z3206,Z6833,Z3206,Z3206⟩⟩,⟨⟨(R u65 Z424 65),Z4620,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5498,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2500,(R (R Z5863 u120 120) u124 124),Z2500,Z2500⟩,⟨Z3559,(R (R Z7008 u31 31) u64 64),Z3559,Z3559⟩⟩,⟨⟨(R u78 Z690 78),(R Z5226 u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u4 Z1822 4),(R (R Z5581 u120 120) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z6226,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3762,(R Z7234 u110 110),Z3762,Z3762⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5311 u87 87) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2046,(R (R (R Z5714 u103 103) u106 106) u124 124),Z2046,Z2046⟩,⟨(R u121 Z2933 121),(R Z6497 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R (R Z4214 u87 87) u106 106),(R Z7475 u110 110),(R (R Z4214 u87 87) u106 106),(R (R Z4214 u87 87) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4234 u87 87),(R Z7484 u110 110),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),Z5319,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2071,(R (R Z5721 u103 103) u120 120),Z2071,Z2071⟩,⟨(R u121 Z2939 121),Z6514,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z175,Z4485,Z7718,Z175⟩,⟨Z1316,(R Z5413 u120 120),Z1316,Z1316⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5793 u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6873 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z436,Z4644,Z436,Z436⟩,⟨Z1487,(R Z5504 u120 120),Z1487,Z1487⟩,⟨(R Z2506 u110 110),Z5868,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3568,(R Z7021 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5231 u87 87) u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u4 Z1833 4),(R (R Z5653 u103 103) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),Z6250,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3778,(R Z7244 u110 110),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4275 u106 106),(R Z7633 u30 30),(R u65 Z28 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5338,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2137,(R (R Z5740 u103 103) u124 124),Z2137,Z2137⟩,⟨(R u121 Z2979 121),(R (R Z6568 u30 30) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z228,(R (R Z4514 u103 103) u106 106),(R (R Z7768 u30 30) u64 64),Z228⟩,⟨Z1343,(R Z5444 u106 106),Z1343,Z1343⟩,⟨Z2354,(R Z5814 u124 124),Z2354,Z2354⟩,⟨Z3331,Z6915,Z3331,Z3331⟩⟩,⟨⟨(R Z540 u79 79),(R Z4680 u120 120),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5535 u103 103),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2606,Z6030,Z2606,Z2606⟩,⟨Z3615,(R Z7073 u31 31),Z3615,Z3615⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5260 u87 87) u103 103),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u53 Z1874 53),(R (R Z5669 u106 106) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,Z6322,Z2753,Z2753⟩,⟨Z3827,(R Z7298 u31 31),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4344,(R (R Z7656 u31 31) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1191 32),(R (R Z5370 u103 103) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u47 Z2194 47),(R (R Z5757 u106 106) u120 120),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z3040 121),Z6666,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4552 u103 103),(R Z7833 u110 110),(R u4 Z340 4)⟩,⟨Z1385,(R Z5466 u106 106),Z1385,Z1385⟩,⟨(R u47 Z2409 47),(R (R Z5832 u120 120) u124 124),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3412,Z6940,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z574 68),(R Z4720 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1717,Z5552,Z1717,Z1717⟩,⟨Z2663,Z6094,Z2663,Z2663⟩,⟨Z3649,(R Z7166 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z894,(R Z5278 u87 87),Z894,Z894⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6406,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3864,(R Z7387 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4401,(R Z7683 u110 110),(R u4 Z158 4)⟩,⟨Z1256,Z5391,Z1256,Z1256⟩,⟨Z2242,(R Z5774 u106 106),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6755 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4582 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1422,(R Z5485 u124 124),Z1422,Z1422⟩,⟨(R u47 Z2459 47),(R Z5851 u124 124),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3505,(R Z6981 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5212 u87 87) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1787,(R Z5569 u124 124),Z1787,Z1787⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6166 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3732,Z7194,Z3732,Z3732⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z5299 u87 87) u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1978,(R Z5703 u120 120),Z1978,Z1978⟩,⟨(R u57 Z2914 57),Z6470,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z3935 u106 106),(R Z7447 u30 30),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4244 u87 87) u124 124),Z7506,(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R Z5323 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5726 u103 103),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u121 Z2945 121),(R Z6519 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z182 1),Z4489,(R Z7726 u64 64),(R u1 Z182 1)⟩,⟨Z1329,Z5417,Z1329,Z1329⟩,⟨Z2295,(R Z5799 u124 124),Z2295,Z2295⟩,⟨(R Z3258 u111 111),(R Z6892 u31 31),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4658 u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1498,Z5508,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5872 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3575,(R Z7030 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5247 u87 87) u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1838 4),(R Z5657 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),Z6270,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3784,(R (R Z7256 u30 30) u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4282,(R Z7639 u110 110),(R u65 Z32 65)⟩,⟨(R (R u22 Z1098 22) u30 30),Z5354,(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2147,(R (R Z5744 u103 103) u124 124),Z2147,Z2147⟩,⟨(R u57 Z3002 57),Z6602,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z281,(R Z4526 u103 103),Z7801,Z281⟩,⟨(R Z1367 u31 31),Z5448,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2362,(R Z5819 u120 120),Z2362,Z2362⟩,⟨Z3351,Z6921,Z3351,Z3351⟩⟩,⟨⟨(R Z545 u79 79),Z4686,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z5539 u103 103) u124 124),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2610,Z6046,Z2610,Z2610⟩,⟨Z3619,Z7110,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1887 53),Z5673,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 (R u22 Z2757 22) 53),Z6342,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,⟨Z3831,Z7332,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4354 u120 120),(R Z7663 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5375 u106 106),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2219,(R Z5762 u106 106),Z2219,Z2219⟩,⟨Z3072,(R Z6685 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z347 4),(R Z4562 u106 106),(R (R Z7845 u64 64) u110 110),(R u4 Z347 4)⟩,⟨Z1391,(R (R Z5470 u106 106) u124 124),Z1391,Z1391⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z5836 u124 124),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3418,Z6947,Z3418,Z3418⟩⟩,⟨⟨(R u68 Z583 68),(R Z5193 u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1735,Z5557,Z1735,Z1735⟩,⟨Z2668,Z6106,Z2668,Z2668⟩,⟨Z3675,Z7176,Z3675,Z3675⟩⟩,⟨⟨(R Z913 u86 86),(R Z5286 u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1947,(R Z5690 u124 124),Z1947,Z1947⟩,⟨(R u53 Z2818 53),Z6426,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3874,Z7423,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4414,(R Z7692 u30 30),(R u68 Z163 68)⟩,⟨(R u121 Z1271 121),Z5395,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R Z5778 u106 106),Z2248,Z2248⟩,⟨(R (R Z3181 u30 30) u64 64),Z6812,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4594,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5491 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2467,Z5855,Z2467,Z2467⟩,⟨Z3531,(R Z6988 u110 110),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z679 78),(R Z5217 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1799,(R Z5573 u120 120),Z1799,Z1799⟩,⟨(R (R Z2718 u120 120) u124 124),Z6190,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3739,(R Z7201 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5303 u87 87) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u47 Z1995 47),Z5707,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2921 57),(R Z6478 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z4198 u87 87),(R Z7453 u31 31),(R Z4198 u87 87),(R Z4198 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4250 u87 87),(R Z7521 u64 64),(R u1 Z17 1)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z5330 u106 106),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u57 Z2086 57),(R Z5730 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2949 57),(R Z6531 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4498 u120 120),(R (R (R Z7740 u30 30) u31 31) u64 64),(R u65 Z207 65)⟩,⟨Z1334,Z5422,Z1334,Z1334⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5803 u120 120),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3263 u111 111),Z6905,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z478 78),Z4666,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u78 Z1536 78),Z5524,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2560,Z5970,Z2560,Z2560⟩,⟨Z3589,Z7038,Z3589,Z3589⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z5251 u87 87),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u68 Z1854 68),(R Z5661 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z6294,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3799,Z7272,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4298 u120 120),(R Z7644 u30 30),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1150 u31 31),(R Z5360 u124 124),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2154,(R (R Z5749 u103 103) u120 120),Z2154,Z2154⟩,⟨(R u57 Z3012 57),Z6622,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z304,(R (R Z4540 u103 103) u120 120),(R (R Z7814 u64 64) u110 110),Z304⟩,⟨Z1374,(R (R Z5454 u103 103) u106 106),Z1374,Z1374⟩,⟨(R Z2372 u14 14),Z5823,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3357,Z6930,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z554 4),(R Z4694 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u1 Z1663 1),(R Z5543 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6058,Z2634,Z2634⟩,⟨Z3633,(R Z7119 u31 31),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5269 u87 87) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R Z5677 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),(R Z6362 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3837,Z7338,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4368,(R Z7672 u64 64),(R u4 Z145 4)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5380 u106 106),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2230,(R Z5766 u106 106),Z2230,Z2230⟩,⟨(R Z3077 u64 64),(R Z6710 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4567 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1396,Z5474,Z1396,Z1396⟩,⟨(R u47 Z2418 47),(R Z5840 u124 124),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3427,Z6965,Z3427,Z3427⟩⟩,⟨⟨(R u68 Z590 68),(R Z5200 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1760 u106 106),Z5561,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2679,Z6122,Z2679,Z2679⟩,⟨Z3696,Z7181,Z3696,Z3696⟩⟩,⟨⟨Z917,(R Z5290 u87 87),Z917,Z917⟩,⟨Z1963,(R Z5694 u120 120),Z1963,Z1963⟩,⟨(R u53 Z2822 53),(R Z6453 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3878,Z7429,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4419,(R Z7700 u31 31),(R u68 Z167 68)⟩,⟨(R u121 Z1279 121),(R Z5400 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2264,(R Z5782 u106 106),Z2264,Z2264⟩,⟨Z3197,Z6824,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z418 65),Z4604,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z5495 u120 120),Z1447,Z1447⟩,⟨Z2497,(R Z5860 u124 124),Z2497,Z2497⟩,⟨Z3539,(R (R Z7000 u30 30) u64 64),Z3539,Z3539⟩⟩,⟨⟨(R u78 Z684 78),(R Z5223 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1816 u103 103),(R Z5577 u120 120),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2724 53),Z6210,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3747,Z7230,Z3747,Z3747⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5308 u87 87) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2038,(R (R Z5711 u103 103) u106 106),Z2038,Z2038⟩,⟨(R u57 Z2929 57),(R Z6492 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4206 u87 87),Z7468,(R Z4206 u87 87),(R Z4206 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4258,(R Z7577 u64 64),(R u65 Z22 65)⟩,⟨(R u53 Z1039 53),Z5334,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 Z2123 121),(R Z5736 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2953 57),(R Z6550 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4504 u124 124),(R (R Z7758 u30 30) u64 64),(R u65 Z214 65)⟩,⟨Z1338,Z5426,Z1338,Z1338⟩,⟨Z2349,Z5809,Z2349,Z2349⟩,⟨(R (R Z3314 u96 96) u120 120),Z6909,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z517,Z4671,Z517,Z517⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5528 u120 120),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2585,Z6010,Z2585,Z2585⟩,⟨Z3595,Z7053,Z3595,Z3595⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5256 u87 87),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u68 Z1862 68),(R Z5665 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),Z6306,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3808,(R (R Z7289 u64 64) u110 110),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4310,(R (R Z7648 u30 30) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1154 u31 31),(R Z5366 u103 103),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2161,(R Z5753 u106 106),Z2161,Z2161⟩,⟨(R u121 Z3036 121),(R Z6638 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4544 u103 103) u124 124),(R Z7822 u64 64),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1378,(R (R Z5460 u103 103) u120 120),Z1378,Z1378⟩,⟨(R u47 (R u15 Z2405 15) 47),Z5827,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3375,(R Z6936 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z561 4),Z4708,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1694 65),(R (R Z5548 u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,Z6074,Z2649,Z2649⟩,⟨Z3641,(R (R Z7136 u30 30) u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u22 Z875 22),(R (R (R Z5273 u87 87) u106 106) u120 120),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1926,Z5681,Z1926,Z1926⟩,⟨(R u117 Z2785 117),Z6382,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3859,(R Z7349 u110 110),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4384 u106 106),(R Z7677 u64 64),(R u4 Z154 4)⟩,⟨(R u57 Z1242 57),(R Z5387 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u111 111),(R (R Z5770 u106 106) u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6736,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4576 u106 106) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1407 32),Z5481,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2454,Z5845,Z2454,Z2454⟩,⟨Z3493,(R Z6973 u31 31),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z613 15),(R Z5206 u87 87),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1764 u106 106),Z5565,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2684,Z6146,Z2684,Z2684⟩,⟨Z3713,Z7190,Z3713,Z3713⟩⟩,⟨⟨Z941,(R (R Z5295 u87 87) u124 124),Z941,Z941⟩,⟨Z1973,(R Z5698 u120 120),Z1973,Z1973⟩,⟨(R Z2880 u64 64),(R Z6458 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3882,Z7438,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4474 u106 106),(R Z7708 u110 110),(R u68 Z171 68)⟩,⟨Z1308,(R Z5405 u124 124),Z1308,Z1308⟩,⟨Z2273,(R (R Z5786 u106 106) u124 124),Z2273,Z2273⟩,⟨(R Z3207 u110 110),(R Z6838 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u65 Z427 65),Z4624,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),(R Z5500 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z5864 u120 120),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3560,(R Z7015 u64 64),Z3560,Z3560⟩⟩,⟨⟨(R u78 Z692 78),(R Z5227 u87 87),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u4 Z1825 4),(R Z5582 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z6234,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3763,(R Z7237 u64 64),Z3763,Z3763⟩⟩,⟨⟨(R u4 Z990 4),(R Z5312 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2052,(R (R Z5715 u103 103) u106 106),Z2052,Z2052⟩,⟨(R u121 Z2934 121),(R Z6498 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R Z4216 u87 87) u106 106),Z7477,(R (R Z4216 u87 87) u106 106),(R (R Z4216 u87 87) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4238 u87 87) u120 120),(R (R Z7485 u64 64) u110 110),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),Z5320,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5722 u103 103) u124 124),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u121 Z2942 121),Z6515,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4486,(R Z7719 u110 110),(R u1 Z176 1)⟩,⟨Z1326,(R Z5414 u120 120),Z1326,Z1326⟩,⟨(R (R Z2292 u106 106) u124 124),Z5794,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3242,(R (R Z6880 u64 64) u110 110),Z3242,Z3242⟩⟩,⟨⟨Z440,Z4650,Z440,Z440⟩,⟨Z1495,(R Z5505 u120 120),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5869 u120 120) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3570,(R Z7023 u110 110),Z3570,Z3570⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5232 u87 87) u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u4 Z1834 4),(R Z5654 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),(R Z6254 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3780,(R Z7247 u64 64),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4277,(R Z7634 u31 31),(R u65 Z29 65)⟩,⟨(R u22 Z1082 22),Z5339,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2138,(R Z5741 u103 103),Z2138,Z2138⟩,⟨(R u121 Z2981 121),(R Z6570 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4516 u103 103) u106 106),(R (R Z7775 u31 31) u64 64),(R Z250 u14 14)⟩,⟨Z1349,Z5445,Z1349,Z1349⟩,⟨Z2356,Z5816,Z2356,Z2356⟩,⟨Z3337,(R Z6916 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R Z541 u79 79),(R Z4682 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1623 32),(R Z5536 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2607,Z6034,Z2607,Z2607⟩,⟨Z3616,Z7107,Z3616,Z3616⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5261 u87 87) u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u53 Z1879 53),(R Z5670 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),Z6326,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3828,Z7299,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4346,(R (R Z7659 u31 31) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1192,(R Z5371 u103 103),Z1192,Z1192⟩,⟨(R u47 Z2196 47),(R (R Z5758 u106 106) u124 124),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z3041 121),(R Z6670 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4554 u106 106),(R (R Z7839 u64 64) u110 110),(R u4 Z341 4)⟩,⟨Z1387,(R Z5467 u106 106),Z1387,Z1387⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z5833 u120 120),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3413,(R Z6942 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z577 68),(R Z4722 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1726,Z5553,Z1726,Z1726⟩,⟨Z2665,(R Z6098 u64 64),Z2665,Z2665⟩,⟨Z3651,(R (R Z7169 u64 64) u110 110),Z3651,Z3651⟩⟩,⟨⟨Z899,(R (R Z5281 u87 87) u120 120),Z899,Z899⟩,⟨Z1939,Z5686,Z1939,Z1939⟩,⟨(R u53 Z2809 53),(R Z6410 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3866,(R Z7391 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4403,(R (R Z7684 u64 64) u110 110),(R u68 Z160 68)⟩,⟨(R u121 Z1265 121),Z5392,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2243,(R (R Z5775 u106 106) u120 120),Z2243,Z2243⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6767,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4584 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1423,Z5486,Z1423,Z1423⟩,⟨(R u47 Z2461 47),Z5852,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3527,(R Z6982 u30 30),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z634 78),(R Z5214 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1788,Z5570,Z1788,Z1788⟩,⟨(R Z2715 u120 120),Z6174,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3733,Z7196,Z3733,Z3733⟩⟩,⟨⟨Z967,(R (R Z5300 u87 87) u124 124),Z967,Z967⟩,⟨(R u47 Z1982 47),(R Z5704 u120 120),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2916 57),Z6471,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z4190 u87 87),(R Z7448 u30 30),(R Z4190 u87 87),(R Z4190 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4246 u87 87),(R Z7508 u110 110),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),Z5325,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5727 u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2946,Z6526,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z186 1),Z4490,(R Z7728 u110 110),(R u1 Z186 1)⟩,⟨Z1330,Z5419,Z1330,Z1330⟩,⟨(R u47 Z2297 47),Z5800,(R u47 Z2297 47),(R u47 Z2297 47)⟩,⟨Z3259,(R Z6900 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z462 u14 14),(R Z4660 u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1499,(R Z5521 u103 103),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5954,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3577,(R (R Z7033 u64 64) u110 110),Z3577,Z3577⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z5248 u87 87) u106 106),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u68 Z1848 68),(R Z5658 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6274,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3786,(R Z7257 u31 31),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4285,Z7641,(R u65 Z33 65)⟩,⟨(R (R u22 Z1100 22) u30 30),Z5355,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2149,(R Z5745 u103 103),Z2149,Z2149⟩,⟨(R u57 Z3003 57),Z6606,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4528 u103 103),(R Z7807 u64 64),(R u15 Z289 15)⟩,⟨Z1368,Z5449,Z1368,Z1368⟩,⟨Z2365,(R Z5820 u124 124),Z2365,Z2365⟩,⟨Z3352,(R Z6923 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z546,Z4688,Z546,Z546⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5540 u103 103),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2611,Z6050,Z2611,Z2611⟩,⟨Z3620,Z7112,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5266 u87 87) u103 103),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u53 Z1888 53),Z5674,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2758 53),(R Z6346 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3832,(R Z7333 u30 30),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4358 u124 124),(R Z7666 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R Z5376 u106 106),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2223,(R Z5763 u106 106),Z2223,Z2223⟩,⟨(R Z3073 u64 64),(R Z6686 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4563 u106 106),(R (R Z7851 u64 64) u110 110),(R u4 Z351 4)⟩,⟨Z1393,(R Z5471 u106 106),Z1393,Z1393⟩,⟨(R u47 Z2415 47),Z5837,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3420,Z6953,Z3420,Z3420⟩⟩,⟨⟨(R u68 Z586 68),(R Z5194 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1736,Z5558,Z1736,Z1736⟩,⟨Z2671,Z6110,Z2671,Z2671⟩,⟨Z3677,Z7177,Z3677,Z3677⟩⟩,⟨⟨Z914,(R Z5287 u87 87),Z914,Z914⟩,⟨Z1948,Z5691,Z1948,Z1948⟩,⟨(R u53 Z2819 53),Z6430,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3875,(R Z7424 u30 30),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4416,(R (R Z7693 u30 30) u110 110),(R u68 Z164 68)⟩,⟨(R u121 Z1274 121),Z5396,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,(R (R Z5779 u106 106) u120 120),Z2254,Z2254⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6819 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4596,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1444 u124 124),Z5492,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2469,Z5856,Z2469,Z2469⟩,⟨Z3534,(R Z6991 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5218 u87 87) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1813 u103 103),(R Z5574 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2721 53),(R Z6194 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3741,Z7227,Z3741,Z3741⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5304 u87 87) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2030,(R (R Z5708 u103 103) u106 106),Z2030,Z2030⟩,⟨(R u57 Z2922 57),Z6486,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4199 u87 87),(R Z7455 u31 31),(R Z4199 u87 87),(R Z4199 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4251 u87 87),(R (R Z7530 u30 30) u64 64),(R u1 Z18 1)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z5331,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u57 Z2089 57),(R Z5732 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2950 57),(R (R Z6534 u30 30) u31 31),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4500 u120 120),(R (R Z7744 u30 30) u110 110),(R u65 Z208 65)⟩,⟨Z1335,Z5423,Z1335,Z1335⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5804 u124 124),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3293,Z6906,Z3293,Z3293⟩⟩,⟨⟨(R Z490 u106 106),Z4668,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u78 Z1545 78),Z5525,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2576,Z5982,Z2576,Z2576⟩,⟨Z3591,Z7041,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z716 15),(R Z5252 u87 87),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1857 68),(R Z5662 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z6298,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3801,(R Z7282 u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4302 u124 124),(R Z7645 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1151 u31 31),Z5362,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2157,(R (R Z5750 u103 103) u124 124),Z2157,Z2157⟩,⟨(R u57 Z3013 57),(R Z6626 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4541 u103 103) u124 124),(R Z7817 u64 64),(R (R Z328 u79 79) u87 87)⟩,⟨Z1375,(R Z5455 u103 103),Z1375,Z1375⟩,⟨(R u47 Z2402 47),(R Z5824 u120 120),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3359,(R Z6931 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z555 4),(R Z4696 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1680,(R Z5544 u106 106),Z1680,Z1680⟩,⟨Z2635,(R Z6062 u30 30),Z2635,Z2635⟩,⟨Z3635,Z7120,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5270 u87 87) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),Z5678,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 (R u22 Z2762 22) 53),Z6370,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,⟨Z3841,(R Z7339 u110 110),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4374,Z7673,(R u4 Z147 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5381 u106 106),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2235,(R Z5767 u106 106),Z2235,Z2235⟩,⟨(R Z3078 u64 64),Z6719,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4572 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1398,(R Z5477 u120 120),Z1398,Z1398⟩,⟨(R u47 (R u15 Z2419 15) 47),Z5841,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3430,(R Z6970 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z592 68),(R Z5201 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1761,(R Z5562 u120 120),Z1761,Z1761⟩,⟨Z2680,(R Z6130 u30 30),Z2680,Z2680⟩,⟨Z3708,Z7182,Z3708,Z3708⟩⟩,⟨⟨Z924,(R Z5291 u87 87),Z924,Z924⟩,⟨Z1966,(R Z5695 u124 124),Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R Z6454 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3879,(R Z7430 u110 110),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4420,(R (R Z7701 u31 31) u110 110),(R u68 Z168 68)⟩,⟨(R u121 Z1280 121),Z5401,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2266,(R (R (R Z5783 u106 106) u120 120) u124 124),Z2266,Z2266⟩,⟨Z3199,(R Z6825 u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z421 65),(R Z4608 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5496 u124 124),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2498,(R Z5861 u124 124),Z2498,Z2498⟩,⟨Z3540,(R Z7001 u31 31),Z3540,Z3540⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5224 u87 87) u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1817 u103 103),Z5579,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2725 53),Z6214,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3749,Z7232,Z3749,Z3749⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5309 u87 87) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2040,(R (R Z5712 u103 103) u106 106),Z2040,Z2040⟩,⟨(R u121 Z2930 121),(R Z6493 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R (R Z4210 u87 87) u103 103),Z7472,(R (R Z4210 u87 87) u103 103),(R (R Z4210 u87 87) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4266,(R Z7579 u31 31),(R u65 Z23 65)⟩,⟨(R u53 Z1041 53),Z5335,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2125 121),(R Z5737 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2954 57),(R (R Z6554 u30 30) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4506,(R (R Z7762 u30 30) u64 64),(R u65 Z218 65)⟩,⟨Z1339,(R Z5427 u120 120),Z1339,Z1339⟩,⟨Z2350,(R (R Z5811 u120 120) u124 124),Z2350,Z2350⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z6910,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z523,Z4672,Z523,Z523⟩,⟨(R (R Z1601 u87 87) u96 96),Z5530,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2600,(R Z6014 u110 110),Z2600,Z2600⟩,⟨Z3596,Z7056,Z3596,Z3596⟩⟩,⟨⟨Z758,(R Z5257 u87 87),Z758,Z758⟩,⟨(R u68 Z1863 68),(R Z5666 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),(R Z6310 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3809,(R Z7292 u64 64),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4312,(R Z7650 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1182,(R Z5367 u103 103),Z1182,Z1182⟩,⟨Z2162,(R Z5754 u106 106),Z2162,Z2162⟩,⟨(R u121 Z3037 121),Z6646,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z334,(R Z4546 u103 103),Z7825,Z334⟩,⟨Z1379,(R (R Z5461 u103 103) u124 124),Z1379,Z1379⟩,⟨(R u47 Z2406 47),(R Z5828 u120 120),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3376,(R Z6937 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z563 4),(R Z4714 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1698 65),(R Z5549 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6078,Z2659,Z2659⟩,⟨Z3642,(R (R Z7144 u31 31) u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u22 Z877 22),(R (R (R Z5274 u87 87) u106 106) u124 124),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1928,Z5682,Z1928,Z1928⟩,⟨(R u117 Z2787 117),Z6394,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3860,(R Z7352 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4394,(R Z7678 u110 110),(R u4 Z155 4)⟩,⟨(R u57 Z1248 57),Z5388,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,(R (R Z5771 u106 106) u124 124),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6740,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4578 u106 106) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1412 32),Z5482,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u47 Z2455 47),(R (R Z5847 u120 120) u124 124),(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3495,Z6975,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z615 15),(R Z5207 u87 87),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1765,Z5566,Z1765,Z1765⟩,⟨Z2690,Z6150,Z2690,Z2690⟩,⟨Z3725,Z7191,Z3725,Z3725⟩⟩,⟨⟨Z942,(R Z5296 u87 87),Z942,Z942⟩,⟨(R Z1974 u110 110),(R Z5699 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2881 u64 64),Z6462,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3883,Z7439,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4476 u106 106),(R Z7711 u64 64),(R u68 Z172 68)⟩,⟨(R Z1310 u30 30),Z5407,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2275,(R (R Z5787 u106 106) u124 124),Z2275,Z2275⟩,⟨(R Z3208 u110 110),(R (R Z6847 u30 30) u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z428 65),Z4632,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1473 u31 31),Z5501,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z5865 u120 120),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3563,Z7016,Z3563,Z3563⟩⟩,⟨⟨(R u78 Z695 78),(R Z5228 u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u4 Z1827 4),(R Z5583 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z6238,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3764,(R Z7238 u30 30),Z3764,Z3764⟩⟩,⟨⟨(R u68 Z999 68),Z5313,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2055,(R (R Z5716 u103 103) u106 106),Z2055,Z2055⟩,⟨(R u121 Z2936 121),Z6502,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4226 u87 87),(R Z7478 u64 64),(R Z4226 u87 87),(R Z4226 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4240 u87 87) u120 120),(R Z7488 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z1010 68),Z5321,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2078 u103 103),(R Z5723 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2943 121),(R Z6517 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4487,(R Z7722 u64 64),(R u1 Z180 1)⟩,⟨Z1327,(R Z5415 u124 124),Z1327,Z1327⟩,⟨(R Z2293 u124 124),Z5796,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3244,(R Z6883 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z450,Z4652,Z450,Z450⟩,⟨Z1496,(R Z5506 u124 124),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5870 u120 120) u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3572,Z7025,Z3572,Z3572⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5233 u87 87),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u4 Z1836 4),(R Z5655 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z6262,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3782,(R (R Z7248 u30 30) u31 31),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4278,Z7635,(R u65 Z30 65)⟩,⟨(R u22 Z1088 22),(R Z5352 u103 103),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2140,(R Z5742 u103 103),Z2140,Z2140⟩,⟨(R u57 Z3000 57),(R Z6578 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4520 u103 103),(R (R Z7790 u31 31) u64 64),(R u78 Z263 78)⟩,⟨(R Z1363 u31 31),Z5446,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2359,Z5817,Z2359,Z2359⟩,⟨Z3339,Z6917,Z3339,Z3339⟩⟩,⟨⟨Z543,(R Z4683 u124 124),Z543,Z543⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5537 u103 103),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2608,Z6038,Z2608,Z2608⟩,⟨Z3617,(R Z7108 u30 30),Z3617,Z3617⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z5262 u87 87) u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 Z1883 53),(R Z5671 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2755 53),Z6330,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3829,(R Z7303 u110 110),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4349,Z7661,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 (R u22 Z1197 22) 32),(R Z5372 u103 103),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2198,(R Z5759 u106 106),Z2198,Z2198⟩,⟨Z3060,(R Z6674 u110 110),Z3060,Z3060⟩⟩,⟨⟨(R u4 Z345 4),(R Z4556 u106 106),(R Z7842 u64 64),(R u4 Z345 4)⟩,⟨Z1389,(R Z5468 u106 106),Z1389,Z1389⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z5834 u120 120),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3415,Z6944,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z580 68),Z4730,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1729,Z5554,Z1729,Z1729⟩,⟨Z2666,(R Z6100 u64 64),Z2666,Z2666⟩,⟨Z3671,(R Z7172 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z905,(R Z5283 u87 87),Z905,Z905⟩,⟨Z1942,Z5687,Z1942,Z1942⟩,⟨(R u53 Z2810 53),(R Z6414 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3868,(R (R Z7394 u64 64) u110 110),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4406 u120 120),(R Z7687 u64 64),(R u68 Z161 68)⟩,⟨(R u121 Z1268 121),(R Z5393 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,(R (R Z5776 u106 106) u124 124),Z2245,Z2245⟩,⟨Z3158,Z6791,Z3158,Z3158⟩⟩,⟨⟨Z384,(R Z4586 u106 106),Z384,Z384⟩,⟨(R Z1441 u96 96),Z5488,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u47 Z2463 47),(R Z5853 u120 120),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3528,Z6985,Z3528,Z3528⟩⟩,⟨⟨(R u78 Z635 78),(R Z5215 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1789,Z5571,Z1789,Z1789⟩,⟨(R Z2716 u124 124),Z6178,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3735,(R Z7198 u110 110),Z3735,Z3735⟩⟩,⟨⟨(R Z969 u87 87),(R Z5301 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1984,(R Z5705 u124 124),Z1984,Z1984⟩,⟨(R u57 Z2918 57),Z6474,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z4194 u87 87),(R (R Z7449 u30 30) u110 110),(R Z4194 u87 87),(R Z4194 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4248 u87 87),(R Z7511 u64 64),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z5326,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2082 u120 120),(R (R Z5728 u103 103) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2947 57),(R Z6529 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4491,(R (R Z7729 u64 64) u110 110),(R u65 Z202 65)⟩,⟨Z1332,(R Z5420 u103 103),Z1332,Z1332⟩,⟨(R u47 Z2299 47),Z5801,(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R Z3260 u111 111),Z6901,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z464,(R Z4662 u124 124),Z464,Z464⟩,⟨(R u78 Z1532 78),(R Z5522 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5962,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3585,(R Z7036 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z710 15),(R Z5249 u87 87),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1851 68),(R (R Z5659 u103 103) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),(R Z6278 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3787,(R Z7259 u31 31),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4287,(R Z7642 u64 64),(R u65 Z34 65)⟩,⟨(R (R u22 Z1102 22) u30 30),Z5356,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2151,(R (R (R Z5747 u103 103) u120 120) u124 124),Z2151,Z2151⟩,⟨(R u57 Z3010 57),Z6610,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4536 u103 103),Z7810,(R u15 Z290 15)⟩,⟨Z1372,(R Z5450 u120 120),Z1372,Z1372⟩,⟨(R Z2370 u14 14),Z5821,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3353,Z6924,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z548 4),Z4690,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5541 u103 103),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2613,Z6053,Z2613,Z2613⟩,⟨Z3621,(R Z7114 u110 110),Z3621,Z3621⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5267 u87 87) u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1903 117),Z5675,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2759 53),Z6350,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3833,(R Z7334 u31 31),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4362,Z7667,(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R Z5378 u106 106) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨Z2224,(R (R Z5764 u106 106) u120 120),Z2224,Z2224⟩,⟨(R Z3074 u64 64),(R Z6694 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4564 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,(R Z5472 u106 106),Z1394,Z1394⟩,⟨(R u47 (R u15 Z2416 15) 47),Z5838,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3422,(R Z6958 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5197 u87 87) u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1738,Z5559,Z1738,Z1738⟩,⟨Z2677,Z6114,Z2677,Z2677⟩,⟨Z3690,(R Z7179 u31 31),Z3690,Z3690⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5288 u87 87) u120 120),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1949,Z5692,Z1949,Z1949⟩,⟨(R u53 Z2820 53),(R Z6434 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3876,(R Z7425 u31 31),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4417,(R Z7695 u30 30),(R u68 Z165 68)⟩,⟨(R u121 Z1276 121),Z5397,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,(R (R Z5780 u106 106) u124 124),Z2256,Z2256⟩,⟨(R Z3183 u30 30),Z6821,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u1 Z395 1),Z4599,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5493,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2472,(R Z5858 u120 120),Z2472,Z2472⟩,⟨Z3536,(R (R Z6992 u30 30) u31 31),Z3536,Z3536⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5219 u87 87) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1814 u103 103),Z5575,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2722 53),Z6202,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3743,(R Z7228 u30 30),Z3743,Z3743⟩⟩,⟨⟨(R u4 Z978 4),(R Z5305 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2032,(R (R Z5709 u103 103) u106 106),Z2032,Z2032⟩,⟨(R u57 Z2927 57),(R Z6489 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z4200 u87 87),(R Z7459 u31 31),(R Z4200 u87 87),(R Z4200 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4252 u87 87),(R (R Z7538 u31 31) u64 64),(R u65 Z20 65)⟩,⟨(R u53 Z1036 53),Z5332,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2095 57),(R (R Z5734 u103 103) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),(R Z6538 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4502 u124 124),(R (R Z7747 u30 30) u64 64),(R u65 Z212 65)⟩,⟨Z1336,Z5424,Z1336,Z1336⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5807 u120 120),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z6907 u30 30),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z493,Z4669,Z493,Z493⟩,⟨(R (R Z1548 u86 86) u96 96),Z5526,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2581,Z5998,Z2581,Z2581⟩,⟨Z3593,Z7042,Z3593,Z3593⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5253 u87 87),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u68 Z1859 68),(R Z5663 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z6301,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3803,Z7285,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4303 u124 124),(R Z7646 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1152,(R Z5364 u103 103),Z1152,Z1152⟩,⟨Z2159,(R (R Z5751 u103 103) u124 124),Z2159,Z2159⟩,⟨(R u57 Z3014 57),Z6630,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4542 u103 103) u124 124),(R Z7819 u110 110),(R (R Z329 u79 79) u103 103)⟩,⟨Z1376,(R Z5457 u103 103),Z1376,Z1376⟩,⟨(R u47 Z2403 47),(R Z5825 u124 124),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3372,Z6934,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z557 4),(R Z4700 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1689 65),(R Z5546 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,(R Z6066 u31 31),Z2647,Z2647⟩,⟨Z3637,Z7123,Z3637,Z3637⟩⟩,⟨⟨Z859,(R (R Z5271 u87 87) u106 106),Z859,Z859⟩,⟨(R u117 Z1917 117),Z5679,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 (R u22 Z2763 22) 53),Z6374,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,⟨Z3854,(R Z7342 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4380 u103 103),(R Z7674 u110 110),(R u4 Z152 4)⟩,⟨Z1235,Z5383,Z1235,Z1235⟩,⟨(R Z2236 u111 111),(R Z5768 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6722 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4573 u106 106) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1401 32),(R Z5478 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u47 (R u15 Z2420 15) 47),Z5842,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3489,Z6971,Z3489,Z3489⟩⟩,⟨⟨Z599,(R (R Z5204 u87 87) u120 120),Z599,Z599⟩,⟨(R Z1762 u106 106),(R Z5563 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,Z6138,Z2681,Z2681⟩,⟨Z3710,(R Z7184 u110 110),Z3710,Z3710⟩⟩,⟨⟨Z935,(R Z5292 u87 87),Z935,Z935⟩,⟨(R Z1971 u110 110),Z5696,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2865,(R Z6455 u30 30),Z2865,Z2865⟩,⟨Z3880,(R Z7433 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4470 u103 103),(R (R Z7704 u31 31) u64 64),(R u68 Z169 68)⟩,⟨Z1288,Z5402,Z1288,Z1288⟩,⟨Z2267,(R (R Z5784 u106 106) u120 120),Z2267,Z2267⟩,⟨(R Z3205 u110 110),(R Z6828 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4612 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5497,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2499,Z5862,Z2499,Z2499⟩,⟨Z3543,(R Z7003 u31 31),Z3543,Z3543⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5225 u87 87) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1818,Z5580,Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z6218 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3756,Z7233,Z3756,Z3756⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5310 u87 87) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2044,(R (R (R Z5713 u103 103) u106 106) u120 120),Z2044,Z2044⟩,⟨(R u121 Z2932 121),(R Z6494 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R (R Z4211 u87 87) u103 103),Z7474,(R (R Z4211 u87 87) u103 103),(R (R Z4211 u87 87) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4270 u103 103),(R Z7587 u64 64),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),(R Z5336 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),(R Z5738 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),(R Z6562 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4508,(R (R Z7764 u30 30) u110 110),(R u65 Z219 65)⟩,⟨Z1340,Z5430,Z1340,Z1340⟩,⟨Z2351,(R Z5812 u120 120),Z2351,Z2351⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z6911,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z529,Z4676,Z529,Z529⟩,⟨(R (R Z1602 u79 79) u96 96),Z5531,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2601,Z6022,Z2601,Z2601⟩,⟨Z3613,Z7070,Z3613,Z3613⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u68 Z1864 68),(R Z5667 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R Z6314 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3823,Z7295,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4314,(R (R Z7651 u30 30) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z5368 u103 103),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨Z2189,(R Z5755 u106 106),Z2189,Z2189⟩,⟨(R u121 Z3038 121),Z6654,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4548 u103 103),(R (R Z7829 u64 64) u110 110),(R u4 Z335 4)⟩,⟨Z1381,(R Z5462 u103 103),Z1381,Z1381⟩,⟨(R u47 Z2407 47),(R Z5829 u124 124),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3380,Z6938,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z564 4),(R Z4716 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1700 65),(R Z5550 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6082,Z2660,Z2660⟩,⟨Z3644,(R Z7151 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u22 Z882 22),(R (R Z5275 u87 87) u106 106),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1933,(R Z5683 u120 120),Z1933,Z1933⟩,⟨Z2806,(R Z6398 u64 64),Z2806,Z2806⟩,⟨Z3861,(R (R Z7361 u30 30) u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4396,Z7680,(R u4 Z156 4)⟩,⟨(R u57 Z1253 57),Z5389,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2240 u111 111),(R Z5772 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6742,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4579 u106 106) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1413 32),Z5483,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u47 Z2456 47),(R Z5848 u120 120),(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z631 78),(R Z5208 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1771,Z5567,Z1771,Z1771⟩,⟨Z2696,(R Z6154 u110 110),Z2696,Z2696⟩,⟨Z3726,(R Z7192 u30 30),Z3726,Z3726⟩⟩,⟨⟨Z958,(R Z5297 u87 87),Z958,Z958⟩,⟨(R Z1975 u110 110),Z5701,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2883 u64 64),Z6466,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3884,(R Z7440 u110 110),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4478,Z7712,(R u68 Z173 68)⟩,⟨(R Z1311 u30 30),Z5411,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5788 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3209 u110 110),(R Z6850 u31 31),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4636 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,Z5502,Z1476,Z1476⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z5866 u124 124),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3564,(R Z7018 u110 110),Z3564,Z3564⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5229 u87 87),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u4 Z1828 4),(R Z5584 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),Z6245,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3775,Z7241,Z3775,Z3775⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5316 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2056,(R Z5718 u103 103),Z2056,Z2056⟩,⟨(R u121 Z2937 121),Z6510,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4230 u87 87),(R Z7479 u110 110),(R Z4230 u87 87),(R Z4230 u87 87)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30532 ok30532)
