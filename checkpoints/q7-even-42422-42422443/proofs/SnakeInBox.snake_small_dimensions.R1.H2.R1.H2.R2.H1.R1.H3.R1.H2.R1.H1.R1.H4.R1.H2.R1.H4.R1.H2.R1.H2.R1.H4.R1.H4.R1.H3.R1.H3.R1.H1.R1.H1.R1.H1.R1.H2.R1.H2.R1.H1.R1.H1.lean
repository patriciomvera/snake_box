import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375405) (lf 8560136014899087638560) (lf 90117)) (node (lf 125905692565667) (lf 1144001175226662940) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650795946142) (lf 102261024522298) (lf 139650795946142) (lf 139650795946142)) (node (lf 13282128667113555558440) (lf 1044959922616074328) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1646745) (lf 3391835) (lf 1044956071641022512) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 1135026961187029020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 112156629172300) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 990899679556829196) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 102263507337244) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 11543511084) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448525) (lf 1022405086275698708) (lf 14027448525) (lf 14027448525)) (node (lf 16712114405) (lf 6789149498030877360148) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590957989897477251090) (lf 102263507550266) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 136351858458776) (lf 7600977391653600460852) (lf 136351858458776) (lf 136351858458776)) (node (lf 1558312547387064394) (lf 124809335046180) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1720444884832141374) (lf 828750296124751898) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1204359) (lf 3359031) (lf 1044956070567280672) (lf 1204359)) (node (lf 127005338443943) (lf 98961684070428) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926090784102505085681668) (lf 139651667968076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 7231790286609372577804) (lf 893003) (lf 893003))) (node (node (lf 80999653353768227677749252) (lf 3359079) (lf 104466221613116) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 6641611579735509680158) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504331) (lf 126450683084884) (lf 14698504331) (lf 14698504331)) (node (lf 15906709681) (lf 7969714093854136991758) (lf 15906709681) (lf 15906709681))) (node (node (lf 99516071190675) (lf 94566925910060) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538930286629) (lf 927837185984872494) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 1022405086409916438) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 990896381558767636) (lf 7986667575) (lf 7986667575))) (node (node (lf 18144022421519) (lf 14362402902) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911276715) (lf 1035930175722176566) (lf 105015911276715) (lf 105015911276715)) (node (lf 138553297944780) (lf 846777891659677752) (lf 138553297944780) (lf 138553297944780)) (node (lf 3416479) (lf 846777889042399258) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3309885) (lf 103365099356196) (lf 1613957)) (node (lf 7046832169) (lf 102261024309276) (lf 7046832169) (lf 7046832169)) (node (lf 127007083520195) (lf 16912449620) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056431) (lf 1044912086343434252) (lf 2056431) (lf 2056431))) (node (node (lf 113810124972175) (lf 3506547) (lf 990900782826569796) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 119857371365406) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 1117019159478976608) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 990896381156114446) (lf 811091) (lf 811091))) (node (node (lf 963853893275631750) (lf 927840488210939956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996881045) (lf 8412634127599762243630) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557713788950) (lf 124807723647002) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905775325369) (lf 6936696430122569564182) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 104464276177038) (lf 16912539772) (lf 104464276177038) (lf 104464276177038)) (node (lf 68723570745373) (lf 1135020364117164086) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 1022424880169648188) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 13959299098) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335897) (lf 3342673) (lf 14765309990) (lf 335897)) (node (lf 3959808043) (lf 1026933971449659420) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 15435874400) (lf 7047028807) (lf 7047028807)) (node (lf 1941733) (lf 990883186882166796) (lf 1941733) (lf 1941733))) (node (node (lf 2214731789) (lf 3473789) (lf 1044956074325377112) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 1144001175227203614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 124809334849548) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859795) (lf 9932324884) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 8926167094) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855638) (lf 1116991671687888948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1022425977802244128) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 990895282181341206) (lf 2056379) (lf 2056379))) (node (node (lf 11208532131) (lf 1035945571099918422) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 1144039658134208566) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 15235317828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178785) (lf 8560036935707285307424) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 107762877497376) (lf 155655)) (node (lf 125906229502117) (lf 918828887084204060) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 1135009369001033786) (lf 13356277955) (lf 13356277955)) (node (lf 136904835916005) (lf 127558584336488) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1006739467) (lf 3539291) (lf 990896383974686776) (lf 1006739467)) (node (lf 97318390292621) (lf 138546787385372) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107537483) (lf 9298194953222417596492) (lf 6107537483) (lf 6107537483)) (node (lf 1958063) (lf 990910674673270796) (lf 1958063) (lf 1958063))) (node (node (lf 1812127763) (lf 112155286536199) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 138550008840236) (lf 3557187603) (lf 3557187603)) (node (lf 14027432137) (lf 1022418280415428628) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 6936804515414115024916) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477275) (lf 1135009369605242938) (lf 33537319477275) (lf 33537319477275)) (node (lf 1531963) (lf 1026919677798547508) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 1022418281623388198) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114783935) (lf 936836688792256538) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1597579) (lf 3227961) (lf 6789194542823244169252) (lf 1597579)) (node (lf 1035920284480454790) (lf 1116991671687872540) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 918844288368394372) (lf 13825212494) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909387) (lf 7010438364923710062604) (lf 909387) (lf 909387))) (node (node (lf 112711552835723) (lf 3309929) (lf 7969930291925018607676) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 98966650126366) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 1117019159478976596) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908945) (lf 6936714440123032567822) (lf 1908945) (lf 1908945))) (node (node (lf 98966248267908) (lf 11543085063) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568025198314593337380) (lf 8412553062806469427246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 1022431474689376278) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 114359142055956) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636696870935) (lf 786437) (lf 34636696870935) (lf 34636696870935)) (node (lf 1126003273486450858) (lf 688182) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 193520556769312) (lf 1022424879901212728) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178761) (lf 936852081955274778) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3227973) (lf 6936768496512700645414) (lf 319495)) (node (lf 12416524455) (lf 688156) (lf 12416524455) (lf 12416524455)) (node (lf 127007486173379) (lf 125358687682646) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859755) (lf 7010483400919983849484) (lf 1859755) (lf 1859755))) (node (node (lf 113811198697611) (lf 3408249) (lf 990910678431367236) (lf 113811198697611)) (node (lf 97318524510351) (lf 136350046027806) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 1022398488668962828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 118756785979406) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 1026919680013271092) (lf 1677910037) (lf 1677910037)) (node (lf 9002839869819446395028) (lf 963865983540953134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 15235514394) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712016089) (lf 990879889018322966) (lf 16712016089) (lf 16712016089))) (node (node (lf 53328528777241) (lf 17046757502) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021045) (lf 136347495596086) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678058756990325784612) (lf 1022435875286089788) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3195157) (lf 15570108442) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187975) (lf 3473749) (lf 7010609521500759752752) (lf 1187975)) (node (lf 11611234443) (lf 1144027563506122780) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 126459138850916) (lf 5973352521) (lf 5973352521)) (node (lf 16980484325) (lf 990888684440387596) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 98967589650476) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 1044959917515800588) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 6936696429023057936404) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 126452763508790) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136297) (lf 837768493180338228) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769417) (lf 138003474546720) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711436586065756220) (lf 107762206408726) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12013854883) (lf 1135043454465704056) (lf 12013854883) (lf 12013854883)) (node (lf 34638307647519) (lf 113262180548666) (lf 34638307647519) (lf 34638307647519)) (node (lf 135805189808295) (lf 15235334214) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293473) (lf 990888685782564896) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 286731) (lf 3260721) (lf 7969930276531855818784) (lf 286731)) (node (lf 8412526040113556504708) (lf 1135001672419213340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 13690896460) (lf 14161600707) (lf 14161600707)) (node (lf 136904835915945) (lf 6493893502061884063756) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9597722763) (lf 3440993) (lf 118759604551736) (lf 9597722763)) (node (lf 103915728511141) (lf 1117019159478976540) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 1135020364117311566) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 81373390077966) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 117656804573212) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 94564443127852) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 1022425976996937748) (lf 5839167571) (lf 5839167571)) (node (lf 8121147495) (lf 990893083023835156) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888187405) (lf 13825064965) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665770) (lf 981883681256456244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 137453719216330) (lf 1022435873809694758) (lf 137453719216330) (lf 137453719216330)) (node (lf 2089213) (lf 1044923081459761178) (lf 2089213) (lf 2089213)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 990888686051000356) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 119852807667740) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878649892996) (lf 138552290541646) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 614443) (lf 792710503452590092) (lf 614443) (lf 614443))) (node (node (lf 7527046280383705464964) (lf 3457387) (lf 14765490236) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 1026907583170396190) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301387) (lf 9150621006130030886998) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071986469257216176) (lf 91268994875406) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 84023517438318590189256710) (lf 1026915279751708679) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 117659421818926) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308436063486623764) (lf 16845553686) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 66528440164409) (lf 720658405899059222) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 105014166282391) (lf 15301927012) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064504349) (lf 15301640246) (lf 33539064504349) (lf 33539064504349)) (node (lf 827491) (lf 1022435875017654328) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 1044938474622779418) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3211591) (lf 7231952430489609371686) (lf 1368199)) (node (lf 15637749925) (lf 15301640220) (lf 15637749925) (lf 15637749925)) (node (lf 8486430125394151096454) (lf 139652339056726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023323630321834) (lf 87970325725196) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 7969930297422576746566) (lf 7600842263877932630150)) (node (lf 131404458762415) (lf 9298086841542593069086) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898083468) (lf 1022408384273760268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 5903633724897170210836) (lf 2007219) (lf 2007219))) (node (node (lf 2214797333) (lf 102263507337270) (lf 2214797333) (lf 2214797333)) (node (lf 31339772796951) (lf 8412697177994545545262) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 127558583386138) (lf 135804116066455) (lf 135804116066455)) (node (lf 9187586568371679461560) (lf 7305658333195195957270) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10625756950164750401552) (lf 1144027563506122759) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1135011022429913260) (lf 1135024762163740726) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003074085041039229124) (lf 15235252284) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 990882088712699936) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3424599) (lf 990896383437815856) (lf 1187973)) (node (lf 12550758563) (lf 136347495596060) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 136354877866086) (lf 14027399367) (lf 14027399367)) (node (lf 16980484269) (lf 7010609501709550452748) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 26941189365777) (lf 918828887084285996) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071971074416656526) (lf 1022413881966198798) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121131061) (lf 7969714097152671875092) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673631771) (lf 139646903238710) (lf 32437673631771) (lf 32437673631771)) (node (lf 11511025036863824265240) (lf 117659824472116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136903762043033) (lf 1022408385884373028) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549853) (lf 7969930271034297679894) (lf 16980549853) (lf 16980549853))) (node (node (lf 55528894341157) (lf 86867055984668) (lf 55528894341157) (lf 55528894341157)) (node (lf 11732412989545260630046) (lf 12483035194) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076870067985174806694) (lf 15235416144) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260709) (lf 990893083829141536) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 990910676015448096) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 98959670804508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042021443) (lf 125358016593996) (lf 55531042021443) (lf 55531042021443)) (node (lf 16712016041) (lf 5903624713299868942348) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624270987) (lf 3391845) (lf 7305766440476973973564) (lf 13624270987)) (node (lf 130304007577741) (lf 1144050653250650140) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198019) (lf 9298276019115222040654) (lf 13893198019) (lf 13893198019)) (node (lf 1958097) (lf 120955808727054) (lf 1958097) (lf 1958097))) (node (node (lf 46732801187861) (lf 10603446277) (lf 46732801187861) (lf 46732801187861)) (node (lf 837768498751226002) (lf 1135001672419639340) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698602707) (lf 15234924564) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 7969840197942238478356) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302559) (lf 1089620) (lf 1302559) (lf 1302559)) (node (lf 94905178124557991190806554) (lf 9150620987438333214772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138553297944780) (lf 1022431476434206768) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195139) (lf 846773490995822618) (lf 3195139) (lf 3195139)))) (node (node (node (lf 565253) (lf 3522875) (lf 990893084097576996) (lf 565253)) (node (lf 3288670245) (lf 139646432886812) (lf 3288670245) (lf 3288670245)) (node (lf 98530627489893313900199942) (lf 786516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 936825693675929612) (lf 2056429) (lf 2056429))) (node (node (lf 43433863553039) (lf 3359091) (lf 114361960628286) (lf 43433863553039)) (node (lf 34637770743847) (lf 112160789856286) (lf 34637770743847) (lf 34637770743847)) (node (lf 121510062301381) (lf 9298276025712291807322) (lf 121510062301381) (lf 121510062301381)) (node (lf 958515) (lf 96766553096206) (lf 958515) (lf 958515))) (node (node (lf 118208171548823) (lf 12080021509) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447589) (lf 126455514972206) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587159) (lf 124806381305882) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466033208) (lf 120956345597974) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87971601760398) (lf 16644087928) (lf 87971601760398) (lf 87971601760398)) (node (lf 68723570860061) (lf 17046683702) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876195) (lf 15235219512) (lf 1876195) (lf 1876195)) (node (lf 3260685) (lf 972885277557686298) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204807) (lf 3490125) (lf 990895283255083046) (lf 204807)) (node (lf 8560118009301034123428) (lf 17046683676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 136354072559706) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 7231862344203410636812) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 3375485) (lf 8560262142076933308496) (lf 1140973581)) (node (lf 105015105904783) (lf 963857188119035934) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322785372643846045710) (lf 1130507969470382092) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 2023603) (lf 720657306387431444) (lf 2023603) (lf 2023603))) (node (node (lf 5972959257) (lf 1105974) (lf 5972959257) (lf 5972959257)) (node (lf 34638307680279) (lf 12080037940) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076770979996205891734) (lf 1022418281220735008) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 7969822184643240591382) (lf 1007675) (lf 1007675))) (node (node (lf 10805821584) (lf 136348368306260) (lf 10805821584) (lf 10805821584)) (node (lf 138551150149804) (lf 1117012562409111606) (lf 138551150149804) (lf 138551150149804)) (node (lf 9003074083391570215076) (lf 16845881406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293463) (lf 7010510433512864399392) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253521) (lf 3211609) (lf 114361021104176) (lf 1253521)) (node (lf 33538393350181) (lf 1117010363385823260) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270277) (lf 139654620758136) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 103363488743436) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 139646903238663) (lf 14026940557) (lf 14026940557)) (node (lf 1369121227708629008) (lf 113261241024556) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53331750412365) (lf 16845488142) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564565) (lf 6936714443421567451156) (lf 7852564565) (lf 7852564565))) (node (node (lf 50031738707987) (lf 12483354682) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614280873) (lf 126455917625396) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117012018962432152) (lf 1022425978070679588) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9335178535360133824700) (lf 14765178902) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414894044227608580) (lf 1026907583170199580) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551768223) (lf 138550948364346) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500755017) (lf 124809335472216) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211559) (lf 7674692299359418548256) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 990896382364074016) (lf 155653)) (node (lf 125906229436579) (lf 810742494416699420) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 981886979791339578) (lf 1597507) (lf 1597507)) (node (lf 13282196222757367775272) (lf 1802339) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1646761) (lf 3440987) (lf 7969840217733447778360) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 125351037239324) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769540) (lf 8486484170782192386124) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958119) (lf 7969930265536739541004) (lf 1958119) (lf 1958119))) (node (node (lf 1543675923) (lf 229381) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 125355869110316) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 1022407285298987028) (lf 114912858316945) (lf 114912858316945)) (node (lf 16712114357) (lf 7674593213570546450452) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957989897477251082) (lf 963872583764852794) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1116994424494424216) (lf 8043699249423435006004) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1558312547387064346) (lf 15235055652) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1720444884832075838) (lf 846764694902669338) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1335431) (lf 3408183) (lf 127554087092256) (lf 1335431)) (node (lf 127005338427555) (lf 963869282075574300) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681079912863791333380) (lf 13825114190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 7674512144379207122956) (lf 892971) (lf 892971))) (node (node (lf 81000833945388945089052676) (lf 3424615) (lf 8560145037491505184828) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 95668115193886) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8043708269824413548682) (lf 138546787385428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941713) (lf 990879888481452046) (lf 1941713) (lf 1941713))) (node (node (lf 83572884127876) (lf 837764097616855084) (lf 83572884127876) (lf 83572884127876)) (node (lf 33538930286613) (lf 981880382318624814) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 1022418280549646358) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114800375) (lf 104463537258516) (lf 17114800375) (lf 17114800375))) (node (node (lf 34636831121431) (lf 14630469637) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150620029098) (lf 1116994970222805046) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16913244364) (lf 1022420481854636088) (lf 16913244364) (lf 16913244364)) (node (lf 3514795) (lf 120958627545114) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3309887) (lf 7969930278730879074340) (lf 1105927)) (node (lf 7046897705) (lf 1144016568389681180) (lf 7046897705) (lf 7046897705)) (node (lf 118211393167559) (lf 17046683732) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958091) (lf 6493974566855176880140) (lf 1958091) (lf 1958091))) (node (node (lf 113811198713999) (lf 3539315) (lf 108864805060676) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 10603986974) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886822541) (lf 1144052852273938528) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 104463134605326) (lf 811059) (lf 811059))) (node (node (lf 963857191877664902) (lf 98964972666932) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 6936804533563976614036) (lf 9150503890549486485550) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511405016791359471638) (lf 124807857881114) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114409) (lf 7010483406417541988374) (lf 16712114409) (lf 16712114409))) (node (node (lf 1318945) (lf 17046683653) (lf 1318945) (lf 1318945)) (node (lf 11658617006051033448476) (lf 6443139126) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 57731139018789) (lf 1022425979681292348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260687) (lf 120960775290906) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598041) (lf 3375445) (lf 1044956070969933862) (lf 598041)) (node (lf 11745468587) (lf 1035941170838618140) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 16643981408) (lf 5436416069) (lf 5436416069)) (node (lf 2072813) (lf 6936768482219049484300) (lf 2072813) (lf 2072813))) (node (node (lf 3288473613) (lf 3506557) (lf 15571058792) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 9298194927933650157598) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858267791) (lf 138003474382860) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 6051252713483388846100) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 117656670355510) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 1135006070465806388) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 1022431475360464928) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 103364159832086) (lf 2072701) (lf 2072701))) (node (node (lf 11476967587) (lf 1117010364392734806) (lf 11476967587) (lf 11476967587)) (node (lf 34638576082975) (lf 1135033558256894006) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563297027211302) (lf 1044959921273897028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 6789194540624220913696) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286727) (lf 3522863) (lf 7674737335355692335136) (lf 286727)) (node (lf 6641602578041397330052) (lf 94563637493788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 1144016568389992506) (lf 13624713411) (lf 13624713411)) (node (lf 16712016103) (lf 15571116136) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812045835) (lf 3318163) (lf 990899682509619256) (lf 1812045835)) (node (lf 103915460059301) (lf 139646433230876) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996939) (lf 9298276018015710412876) (lf 5167996939) (lf 5167996939)) (node (lf 17114718439) (lf 118756651761676) (lf 17114718439) (lf 17114718439))) (node (node (lf 10134659219) (lf 113258757996572) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 139649520484396) (lf 3959873587) (lf 3959873587)) (node (lf 14027432081) (lf 1022420479438716948) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982748852) (lf 7010591491709087449108) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 15944730714125) (lf 13690830853) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638710399027) (lf 1116991671688134708) (lf 34638710399027) (lf 34638710399027)) (node (lf 121510733439179) (lf 1022424878693253158) (lf 121510733439179) (lf 121510733439179)) (node (lf 17114718399) (lf 972865486348091418) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1335443) (lf 3277113) (lf 6936768495413189017636) (lf 1335443)) (node (lf 1035923583082487942) (lf 1135006070465789980) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412634141899923931268) (lf 125358150811726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 990874390789013516) (lf 909355) (lf 909355))) (node (node (lf 112711552868493) (lf 3342697) (lf 114361826410556) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 7896017198347805163550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386436) (lf 1144050653250650196) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1908913) (lf 6936723447322287325198) (lf 1908913) (lf 1908913))) (node (node (lf 1237015) (lf 11543830572) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 112161863598126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1022435872735952918) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 990910675210141716) (lf 17114783959) (lf 17114783959))) (node (node (lf 34636696870927) (lf 1089632) (lf 34636696870927) (lf 34636696870927)) (node (lf 1126004372998078634) (lf 14362001462) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520556703776) (lf 1022425979412856888) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211529) (lf 972880879511109658) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3293509) (lf 990888686185218086) (lf 581639)) (node (lf 15637749927) (lf 14362001436) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 126458199326806) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056395) (lf 7674566187574735667212) (lf 2056395) (lf 2056395))) (node (node (lf 113811198828687) (lf 3424633) (lf 118760409858116) (lf 113811198828687)) (node (lf 105015240155303) (lf 138549069316126) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 124803965206540) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 14765113358) (lf 2056437) (lf 2056437))) (node (node (lf 2214797335) (lf 1035926879268028468) (lf 2214797335) (lf 2214797335)) (node (lf 9002857884217955877012) (lf 1116988373153251374) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 16846127130) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712016057) (lf 87970996813846) (lf 16712016057) (lf 16712016057))) (node (node (lf 53328528777233) (lf 1026932871938015239) (lf 53328528777233) (lf 53328528777233)) (node (lf 139100906021037) (lf 117654187327542) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 124809335242812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227925) (lf 6125057710773940551712) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253511) (lf 3490133) (lf 7969840213335401267248) (lf 1253511)) (node (lf 11745452195) (lf 117653516222492) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 136354743648356) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 96766418878476) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 7896017206044386557996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416656582) (lf 1022399588314824718) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389599349) (lf 7010483405318030360596) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416458905) (lf 136348368306230) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136281) (lf 112162266251316) (lf 66524279136281) (lf 66524279136281)) (node (lf 103971162662587912732344344) (lf 15235022880) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1711436586065690684) (lf 7674737329858134196246) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013887651) (lf 1144050653720461432) (lf 12013887651) (lf 12013887651)) (node (lf 69823216672815) (lf 12482936890) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394310) (lf 1044959921408114758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 96767761055776) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 990906277968871456) (lf 548875)) (node (lf 8412526040113757855876) (lf 810743593928343580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161633475) (lf 117661435084876) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 6936615359831718608908) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476770955) (lf 3473761) (lf 14765457464) (lf 11476770955)) (node (lf 97318390243469) (lf 1135033558256893980) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 9150611994532729618510) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 6936651389728249266190) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 125351036682247) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 963864884700430380) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 1022431474555158548) (lf 6107603027) (lf 6107603027)) (node (lf 8121147479) (lf 101165002326036) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477269) (lf 13825515598) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 1135006070466150452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820241098) (lf 1044959919260631078) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2089209) (lf 855775192826560538) (lf 2089209) (lf 2089209)))) (node (node (node (lf 106501) (lf 3440955) (lf 8560081973902582349860) (lf 106501)) (node (lf 3288670247) (lf 126450682740764) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 139651802185806) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 828739301008424972) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918828891447050372) (lf 3539307) (lf 990900782423916606) (lf 918828891447050372)) (node (lf 26941189316623) (lf 102265185058846) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 1135026961187078234) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 6936768483318561112078) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 11678031918) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 119858445107246) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308434414017740820) (lf 1044959918186889238) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66527500640313) (lf 747680004065935382) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 105014166282383) (lf 15435874309) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570860085) (lf 15435874358) (lf 68723570860085) (lf 68723570860085)) (node (lf 843875) (lf 120958627897400) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 936853181466918938) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3260743) (lf 990893084231794726) (lf 1630343)) (node (lf 12416589993) (lf 15435874332) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 14630518874) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 6493992581253686394892) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581174406) (lf 3539321) (lf 118760544075846) (lf 7600842271574581174406)) (node (lf 131403519221903) (lf 963857187447930910) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1022413881831981068) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 6789077440436839301140) (lf 2056439) (lf 2056439))) (node (node (lf 3825410069) (lf 442373) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 9150566940944269787182) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270019068102) (lf 1022407286104293408) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1024123) (lf 990883187553255446) (lf 1024123) (lf 1024123))) (node (node (lf 88521290481808) (lf 6443139077) (lf 88521290481808) (lf 88521290481808)) (node (lf 138551150198964) (lf 119853210615862) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074085041039229092) (lf 1044959920737026108) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211543) (lf 90170691190816) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3473751) (lf 990899681972748336) (lf 1253509)) (node (lf 12550758539) (lf 139646433132572) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 138553901154406) (lf 14564270279) (lf 14564270279)) (node (lf 15906480301) (lf 7674692288364302270476) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 981879282806997036) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071971074416623758) (lf 1022420479036063758) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566565) (lf 990879888884105236) (lf 8389566565) (lf 8389566565))) (node (node (lf 50029859676187) (lf 12482723845) (lf 50029859676187) (lf 50029859676187)) (node (lf 94300641405253634983526424) (lf 119858847760436) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136354006221000) (lf 1022413883442593828) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980484317) (lf 114359276273686) (lf 16980484317) (lf 16980484317))) (node (node (lf 88253503491431971867082756) (lf 963857187447488540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911243935) (lf 125356808634426) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908841) (lf 16846028880) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 101165807632416) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 118757993938976) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 837768490630152220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 126457528238156) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150634525732254580904) (lf 6051198665889813790732) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 909820592747806859) (lf 3424613) (lf 7674701321951836094524) (lf 909820592747806859)) (node (lf 103915460010125) (lf 1144052852273938460) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698537163) (lf 117654187327572) (lf 14698537163) (lf 14698537163)) (node (lf 1958065) (lf 9529671694) (lf 1958065) (lf 1958065))) (node (node (lf 83417800140907063963435012) (lf 10604290078) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 16845537300) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 990895282047123476) (lf 8523800631) (lf 8523800631))) (node (node (lf 18144022454295) (lf 688135) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559987) (lf 12482723894) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832845004) (lf 124809335144496) (lf 14832845004) (lf 14832845004)) (node (lf 3227907) (lf 972874282441244698) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1155205) (lf 3195197) (lf 8560118002699601379364) (lf 1155205)) (node (lf 3825541157) (lf 12482723868) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 15301640276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941707) (lf 972854491231764492) (lf 1941707) (lf 1941707))) (node (node (lf 43433863667727) (lf 3391859) (lf 990910678028714046) (lf 43433863667727)) (node (lf 34637770711055) (lf 113260301500446) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 9372081016405773746266) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 101164599672846) (lf 974947) (lf 974947))) (node (node (lf 118208171532435) (lf 12080685108) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447573) (lf 136351119769646) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 124806918242330) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130793) (lf 10066542614) (lf 16712130793) (lf 16712130793))) (node (node (lf 104464343359638) (lf 16643981319) (lf 104464343359638) (lf 104464343359638)) (node (lf 33538661785629) (lf 1035940071326974006) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892579) (lf 12349038648) (lf 1892579) (lf 1892579)) (node (lf 3293453) (lf 120959432949786) (lf 3293453) (lf 3293453)))) (node (node (node (lf 204817) (lf 3457359) (lf 990896382766727206) (lf 204817)) (node (lf 1400875) (lf 1026932871938015260) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 138553095848026) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 7969732107153134878732) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731791) (lf 3391869) (lf 14765654096) (lf 2214731791)) (node (lf 105015105872015) (lf 9150548917749667250206) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758551566) (lf 1022425976460066828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056419) (lf 855765297221812244) (lf 2056419) (lf 2056419))) (node (node (lf 5973155865) (lf 112159112134710) (lf 5973155865) (lf 5973155865)) (node (lf 34638307581975) (lf 98961684086836) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270018969750) (lf 1022420480244023328) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072827) (lf 990893083158052886) (lf 2072827) (lf 2072827))) (node (node (lf 88521290481808) (lf 138547391594580) (lf 88521290481808) (lf 88521290481808)) (node (lf 1564735) (lf 138546787385398) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 1022425980218163268) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 7674593220167616217120) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384593) (lf 3277145) (lf 990910677089189936) (lf 1384593)) (node (lf 26941055082509) (lf 1135024762163740700) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 139654889193596) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 7674701295563557027852) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 98964972404764) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 11543412780) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 1044959917650018318) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852564533) (lf 7231862348601457147924) (lf 7852564533) (lf 7852564533))) (node (node (lf 50031738707979) (lf 918836587491065914) (lf 50031738707979) (lf 50031738707979)) (node (lf 136901614280857) (lf 136351522422836) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117012018962432152) (lf 1022431475628900388) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089087) (lf 1044956069896192022) (lf 2089087) (lf 2089087))) (node (node (lf 95119098552483) (lf 1035914782559158300) (lf 95119098552483) (lf 95119098552483)) (node (lf 105015844126878) (lf 139650460008506) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500754985) (lf 14496325720) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227943) (lf 7969840204539308245024) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548869) (lf 3506477) (lf 104464342564896) (lf 548869)) (node (lf 99517413531813) (lf 94561624227868) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 9150566947541339553850) (lf 4765294659) (lf 4765294659)) (node (lf 13282196222757233557544) (lf 1859804) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7379454317793767374980) (lf 3473755) (lf 990895284463042616) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 126450683084828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1135019264605683788) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 990906276626694156) (lf 2089199) (lf 2089199))) (node (node (lf 1812111379) (lf 1089564) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 126455380754476) (lf 3691421747) (lf 3691421747)) (node (lf 14027448521) (lf 1022408384810631188) (lf 14027448521) (lf 14027448521)) (node (lf 16980549861) (lf 990883187419037716) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888236565) (lf 1026922978548154426) (lf 18143888236565) (lf 18143888236565)) (node (lf 136351858360472) (lf 918833286473154612) (lf 136351858360472) (lf 136351858360472)) (node (lf 1558312547386998810) (lf 1044959919126413348) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 14093884496544902529086) (lf 855771894291628058) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204363) (lf 3424567) (lf 6789149506826970382372) (lf 1204363)) (node (lf 783718705347707014) (lf 1026919677798285340) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 125907840311491) (lf 117661569302606) (lf 125907840311491) (lf 125907840311491)) (node (lf 909411) (lf 81373255860236) (lf 909411) (lf 909411))) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 8560172059089269456956) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 8412499010814847860766) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 139646433230932) (lf 1679437) (lf 1679437)) (node (lf 1941681) (lf 87970459942926) (lf 1941681) (lf 1941681))) (node (node (lf 810731505810817156) (lf 11543085061) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 102266258800686) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369477) (lf 1022420479572934678) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 990899680093700116) (lf 16712130791) (lf 16712130791))) (node (node (lf 34636831121423) (lf 14630821978) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126004373065261234) (lf 13690830902) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332287299617) (lf 855785090914435128) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 12348489754) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3350935) (lf 14765293604) (lf 122887)) (node (lf 11342766245) (lf 13690830876) (lf 11342766245) (lf 11342766245)) (node (lf 127007486189767) (lf 119861129461846) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958059) (lf 6789122472035066576908) (lf 1958059) (lf 1958059))) (node (node (lf 96217938911371) (lf 3252619) (lf 7969930296323065118788) (lf 96217938911371)) (node (lf 97318524510375) (lf 125354929586206) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629901) (lf 9298276032309361573990) (lf 130306960629901) (lf 130306960629901)) (node (lf 679987) (lf 108861181181966) (lf 679987) (lf 679987))) (node (node (lf 963857191810515078) (lf 963869285229969460) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424759972) (lf 927837187193028654) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 124808529051674) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114393) (lf 7305631311597431685142) (lf 16712114393) (lf 16712114393))) (node (node (lf 53328528793629) (lf 17046741118) (lf 53328528793629) (lf 53328528793629)) (node (lf 11658900734476825231388) (lf 125351037141046) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 107598678076773038304280644) (lf 1022431477239513148) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326223) (lf 14496235546) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598057) (lf 3391829) (lf 990893084902883376) (lf 598057)) (node (lf 11611234467) (lf 1117005965339246620) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 16912449632) (lf 5973286981) (lf 5973286981)) (node (lf 1941709) (lf 7674638245168773726220) (lf 1941709) (lf 1941709))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 95669054717996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 15234859020) (lf 131405666967695) (lf 131405666967695)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 119855693643830) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 102266661453876) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1022435873407041568) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436586065756268) (lf 990896381692985366) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013838499) (lf 1117012563281772634) (lf 12013838499) (lf 12013838499)) (node (lf 69823216705583) (lf 1135043453861691446) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 1022431477910601798) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 6936768493214165762080) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548871) (lf 3211569) (lf 990900780410650656) (lf 548871)) (node (lf 8412490009117514285188) (lf 1035922479140667420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161584323) (lf 9150611983537613340730) (lf 14161584323) (lf 14161584323)) (node (lf 15638257833) (lf 5903597691702104670220) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812062219) (lf 3375457) (lf 114361557975096) (lf 1812062219)) (node (lf 95119232770189) (lf 1035953265466703900) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107553867) (lf 113256140800078) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 14765096972) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 5637373957) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 8043699245025388494892) (lf 3959840787) (lf 3959840787)) (node (lf 941365585509941392) (lf 1130507970007253012) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 7231952420594004721684) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025429) (lf 13691297868) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638710399003) (lf 8043744285419708792884) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126020867820241098) (lf 1022425978204897318) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1148555360443678910) (lf 120957016735770) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597587) (lf 3309881) (lf 7231916400593078714404) (lf 1597587)) (node (lf 1035923583015338118) (lf 442396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026930679425286276) (lf 126457662455886) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811083) (lf 82472767504396) (lf 811083) (lf 811083))) (node (node (lf 774698310208405636) (lf 3359083) (lf 990910677894496316) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 10603642910) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531386380) (lf 1135024762163822678) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15638077617) (lf 7305658328797149446158) (lf 15638077617) (lf 15638077617))) (node (node (lf 47832447049751) (lf 918828887084204039) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025196665124454420) (lf 113261375242286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623812) (lf 124809334931478) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781975) (lf 118757188632596) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551816850933027127310) (lf 1106016) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1548349) (lf 14630469686) (lf 1548349) (lf 1548349)) (node (lf 1585320401054597152) (lf 1022431476971077688) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227913) (lf 120958896013338) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1171591) (lf 3342661) (lf 8560081975002093977638) (lf 1171591)) (node (lf 11879653541) (lf 14630469660) (lf 11879653541) (lf 11879653541)) (node (lf 127008023109831) (lf 136353804124246) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056363) (lf 7969714092754625363980) (lf 2056363) (lf 2056363))) (node (node (lf 6420178585566483398790) (lf 3449251) (lf 8560262135479863541828) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 139648580960286) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 1022405085738827788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 1044956069359321102) (lf 2007267) (lf 2007267))) (node (node (lf 3825410071) (lf 1116991672560844852) (lf 3825410071) (lf 3825410071)) (node (lf 9002857885867424645268) (lf 9150548926545760272430) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1859610) (lf 135804250415255) (lf 135804250415255)) (node (lf 16711884985) (lf 90170020102166) (lf 16711884985) (lf 16711884985))) (node (node (lf 10625473221738958618640) (lf 1117004866700378188) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100905971885) (lf 1035945568885194806) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644037) (lf 138003474776124) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277077) (lf 6789140497428692369440) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384583) (lf 3359063) (lf 990895283926171696) (lf 1384583)) (node (lf 12550791339) (lf 6443139100) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 138553766936676) (lf 7047159881) (lf 7047159881)) (node (lf 15906676909) (lf 6936804511016068513804) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956877) (lf 3441023) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 810742497369554988) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 124804099424270) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121131109) (lf 7231844334202947633172) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563942553) (lf 136347495350279) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119913) (lf 113261777895476) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297449857048) (lf 16845635616) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14020088513050675347516) (lf 7969885235038023893014) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8338730055520019054755) (lf 774706000279355420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216672799) (lf 117660227125306) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870068535266394278) (lf 1022435876628267088) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 6936804522011184791584) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 114359947362336) (lf 286739)) (node (lf 1368103) (lf 11677319196) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 119860458373196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638241481) (lf 990869992742436876) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624254603) (lf 3490145) (lf 1044956072177893432) (lf 13624254603)) (node (lf 103915728511117) (lf 1144040757645852700) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698520779) (lf 9150621001731984375886) (lf 14698520779) (lf 14698520779)) (node (lf 16040714415) (lf 990874390923231246) (lf 16040714415) (lf 16040714415))) (node (node (lf 945853788350218387) (lf 126450682527751) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12550824099) (lf 9298122878036193493036) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 1022435872601735188) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 7010609506107596963860) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477261) (lf 13825531982) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550600218) (lf 1144013269855109172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 137453652033738) (lf 1022418282294476848) (lf 137453652033738) (lf 137453652033738)) (node (lf 2072825) (lf 936839987327189018) (lf 2072825) (lf 2072825)))) (node (node (node (lf 172037) (lf 3473723) (lf 7231952429390097743908) (lf 172037)) (node (lf 3825541159) (lf 136347495350300) (lf 3825541159) (lf 3825541159)) (node (lf 56630151028807) (lf 14362001492) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958125) (lf 846753699786342412) (lf 1958125) (lf 1958125))) (node (node (lf 918828891648401540) (lf 3285391) (lf 108864402407486) (lf 918828891648401540)) (node (lf 61026184060967) (lf 837756398552432670) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713566560397) (lf 9150612001129799385178) (lf 112713566560397) (lf 112713566560397)) (node (lf 958563) (lf 7674638246268285353998) (lf 958563) (lf 958563))) (node (node (lf 84023517546408279848181766) (lf 11678048302) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103915996995733) (lf 11677728814) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308436063486509076) (lf 124805307432986) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496543863466164312) (lf 846759197344481302) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014031999119) (lf 15436128358) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064438813) (lf 16643981366) (lf 33539064438813) (lf 33539064438813)) (node (lf 811075) (lf 124809335210040) (lf 811075) (lf 811075)) (node (lf 3195149) (lf 120959030247450) (lf 3195149) (lf 3195149)))) (node (node (node (lf 57349) (lf 3342663) (lf 8560118003799113007142) (lf 57349)) (node (lf 15637815465) (lf 16643981340) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489772093574) (lf 125358956118106) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501029) (lf 6789140486433576091660) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 14765572166) (lf 7600842271574514024582)) (node (lf 105015105904807) (lf 86867861733406) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523106831) (lf 1022418279878557708) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 7010438369321756573716) (lf 2023651) (lf 2023651))) (node (node (lf 5972893717) (lf 1089590) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930775) (lf 1135002771931267118) (lf 34638441930775) (lf 34638441930775)) (node (lf 972895731106496662) (lf 1022408385615937568) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1040507) (lf 91269531746326) (lf 1040507) (lf 1040507))) (node (node (lf 88521290481808) (lf 6443139079) (lf 88521290481808) (lf 88521290481808)) (node (lf 138551150198956) (lf 1026940568519524406) (lf 138551150198956) (lf 138551150198956)) (node (lf 8707908163813707907236) (lf 972881979761164350) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227927) (lf 8560027928508030550048) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384581) (lf 3490135) (lf 7969930285327948841008) (lf 1384581)) (node (lf 6862972516324592599178) (lf 117654187327516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 139653412798566) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 7969840193544191967244) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 8925921287) (lf 10805715085) (lf 10805715085)) (node (lf 11215841098488869093392) (lf 102266124582956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071970524325265550) (lf 1022431474152505358) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566549) (lf 87970862596116) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738724379) (lf 12483338298) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308765289750265880) (lf 12080382004) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311374549144) (lf 1022418281489170468) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980353213) (lf 990910675344359446) (lf 16980353213) (lf 16980353213))) (node (node (lf 88255274378863047984037892) (lf 981871586225405980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 126456320278586) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755045) (lf 1044959922079203408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326245) (lf 7010609512704666730528) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 8560262115688654241824) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 12080021532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 55531042054213) (lf 136353133035596) (lf 55531042054213) (lf 55531042054213)) (node (lf 909421) (lf 6936642381429482881036) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 3457381) (lf 7969849227131725791292) (lf 1155085)) (node (lf 130304812884133) (lf 6420241643651337650206) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893197963) (lf 1035947767908483156) (lf 13893197963) (lf 13893197963)) (node (lf 1941737) (lf 6493974567954688507918) (lf 1941737) (lf 1941737))) (node (node (lf 83418980732527781374738436) (lf 10603446279) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538930286643) (lf 9150395804158429397038) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430134419) (lf 1044959918052671508) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 103364025614356) (lf 7986798679) (lf 7986798679))) (node (node (lf 18144022454287) (lf 1106004) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559979) (lf 102261024309302) (lf 105016045559979) (lf 105016045559979)) (node (lf 16913244378) (lf 15235153968) (lf 16913244378) (lf 16913244378)) (node (lf 3293443) (lf 120958090608666) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1220741) (lf 3244349) (lf 7010609514903689986084) (lf 1220741)) (node (lf 7046766629) (lf 927843783054671900) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821732469624815622) (lf 15435874388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941675) (lf 120955674509324) (lf 1941675) (lf 1941675))) (node (node (lf 81604190059559036492267526) (lf 3424627) (lf 118760007204926) (lf 81604190059559036492267526)) (node (lf 61027123585063) (lf 10603888670) (lf 61027123585063) (lf 61027123585063)) (node (lf 121510062301325) (lf 1117018059967332448) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 7010609502809062080526) (lf 974931) (lf 974931))) (node (node (lf 711652314142883974) (lf 12080021511) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973625493) (lf 138550143057966) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 124807186710554) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130777) (lf 6125039690877872898070) (lf 16712130777) (lf 16712130777))) (node (node (lf 104464343359630) (lf 16912449541) (lf 104464343359630) (lf 104464343359630)) (node (lf 68723570810925) (lf 1117004865827602486) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859779) (lf 1044959920468590648) (lf 1859779) (lf 1859779)) (node (lf 3326221) (lf 972891874627551258) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335889) (lf 3244369) (lf 7969930279830390702118) (lf 335889)) (node (lf 3154485291) (lf 1035940071326973980) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 139652607492186) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 990882087370522636) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 3416479) (lf 1044956073788506192) (lf 3288473615)) (node (lf 131403384938639) (lf 981871586628550686) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920480632667160590) (lf 1022431474018287628) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056403) (lf 936830091722440724) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 113258623778870) (lf 10268893333) (lf 10268893333)) (node (lf 65425170161687) (lf 98962489393204) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108003719927611542) (lf 1022421579755667488) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 101165136543766) (lf 2089211) (lf 2089211))) (node (node (lf 10805772432) (lf 1026938369496236039) (lf 10805772432) (lf 10805772432)) (node (lf 34638576148527) (lf 139646433230902) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 1022431477776384068) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162395) (lf 990883188224344096) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646737) (lf 3293529) (lf 118759067680816) (lf 1646737)) (node (lf 33538393350157) (lf 1144031961552699420) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564335817) (lf 8486430127586663841868) (lf 14564335817) (lf 14564335817)) (node (lf 8523735119) (lf 990896381021896716) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 98959536390151) (lf 14027071633) (lf 14027071633)) (node (lf 11879686313) (lf 117659287601196) (lf 11879686313) (lf 11879686313)) (node (lf 12396576851988690042896) (lf 1022399588717477908) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852433461) (lf 7969732111551181389844) (lf 7852433461) (lf 7852433461))) (node (node (lf 85231410240267290920763402) (lf 927843786745823290) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101716906541208) (lf 138550545711156) (lf 101716906541208) (lf 101716906541208)) (node (lf 136354006106264) (lf 972867686110003236) (lf 136354006106264) (lf 136354006106264)) (node (lf 1720444884832141422) (lf 127553416003606) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 99517145063587) (lf 1116979577059786780) (lf 99517145063587) (lf 99517145063587)) (node (lf 139650796044462) (lf 9150503897146556252218) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500738633) (lf 15235481688) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260711) (lf 990895282852429856) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90119) (lf 3408175) (lf 990899680899006496) (lf 90119)) (node (lf 125906229469349) (lf 11543085084) (lf 125906229469349) (lf 125906229469349)) (node (lf 5570601027) (lf 9298140900131284402234) (lf 5570601027) (lf 5570601027)) (node (lf 15638257893) (lf 2056412) (lf 15638257893) (lf 15638257893))) (node (node (lf 1138699) (lf 3490139) (lf 103366441533496) (lf 1138699)) (node (lf 103915728511147) (lf 136347495694364) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231115) (lf 9150621000632472748108) (lf 5302231115) (lf 5302231115)) (node (lf 1958095) (lf 114358605185036) (lf 1958095) (lf 1958095))) (node (node (lf 3422724115) (lf 229383) (lf 3422724115) (lf 3422724115)) (node (lf 3959857203) (lf 136350985551916) (lf 3959857203) (lf 3959857203)) (node (lf 14027448465) (lf 828743701940862996) (lf 14027448465) (lf 14027448465)) (node (lf 16980549813) (lf 990888684977258516) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888236557) (lf 1116994971095728186) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116994424494424216) (lf 98962489638964) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12765696388194831515674) (lf 1022413883576811558) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114783983) (lf 891800691847462938) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1335435) (lf 3522871) (lf 8560036937906308562980) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1035926877187244060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 119860592590926) (lf 125907840344261) (lf 125907840344261)) (node (lf 1007727) (lf 6124994649384040972300) (lf 1007727) (lf 1007727))) (node (node (lf 81000834017453136398098436) (lf 3260777) (lf 108864268189756) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 9297942726354516951070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1117018059967332436) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906513073) (lf 8560009904213916385294) (lf 15906513073) (lf 15906513073))) (node (node (lf 98966046916740) (lf 11543814188) (lf 98966046916740) (lf 98966046916740)) (node (lf 33538661720085) (lf 8043618181331607306286) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369429) (lf 1022424877619511318) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 107762072190996) (lf 16712130775) (lf 16712130775))) (node (node (lf 17044242358287) (lf 14630469639) (lf 17044242358287) (lf 17044242358287)) (node (lf 1126004373065261226) (lf 13825065014) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 193520556769360) (lf 882806688678707256) (lf 193520556769360) (lf 193520556769360)) (node (lf 3383707) (lf 855787287454646298) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3547567) (lf 6789194543922755797030) (lf 188423)) (node (lf 11879653543) (lf 13825064988) (lf 11879653543) (lf 11879653543)) (node (lf 118211393151171) (lf 14362083414) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 6936696424625011425292) (lf 1859787) (lf 1859787))) (node (node (lf 113810124955787) (lf 3375481) (lf 8560226106682844512324) (lf 113810124955787)) (node (lf 105015240155307) (lf 126454441230366) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898132676) (lf 138003205611608) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111830139851395718072385586) (lf 114358739402766) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 981883683739484212) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759956) (lf 8486430111093989425198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 124809065988122) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114361) (lf 7969714098252183502870) (lf 16712114361) (lf 16712114361))) (node (node (lf 53328528793625) (lf 17046683655) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665325) (lf 126450682986550) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076773038304280612) (lf 972880880249536572) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 1802266) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014184452) (lf 3424597) (lf 8560118009296671146032) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 1135020364117164060) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 17046683744) (lf 7047028805) (lf 7047028805)) (node (lf 1941677) (lf 7969786150348663422988) (lf 1941677) (lf 1941677))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 8412499018511429255212) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 16845471756) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056518695862450) (lf 6789122476433113088020) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393365) (lf 125353251864630) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136309) (lf 7896044232040197341236) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769429) (lf 124809335013408) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050675347516) (lf 104463671476246) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476983971) (lf 139646433230855) (lf 11476983971) (lf 11476983971)) (node (lf 69823216705567) (lf 112162668904506) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407143297191) (lf 1022435875957178438) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277089) (lf 7674638256163890004000) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 108862389141536) (lf 155659)) (node (lf 8412526037914533249156) (lf 1116987273641295900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624729795) (lf 113263388508236) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 6051171644292049518604) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033385995) (lf 3408225) (lf 990910677626060856) (lf 5033385995)) (node (lf 103915460059277) (lf 1117018059967332380) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107521091) (lf 9150566958536455831630) (lf 6107521091) (lf 6107521091)) (node (lf 16040911023) (lf 990873291411587086) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 5637373959) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 9150503889449974857772) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1022424877485293588) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 7969822183543728963604) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025421) (lf 13691314252) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064487963) (lf 9298122882434240004148) (lf 33539064487963) (lf 33539064487963)) (node (lf 137453719216338) (lf 1022431475763118118) (lf 137453719216338) (lf 137453719216338)) (node (lf 17114833145) (lf 10737680410) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1597603) (lf 3359035) (lf 7969786163542802956324) (lf 1597603)) (node (lf 1384489) (lf 113254932594716) (lf 1384489) (lf 1384489)) (node (lf 1026932878448541828) (lf 136353267253326) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811051) (lf 720652908340920332) (lf 811051) (lf 811051))) (node (node (lf 918813498284261508) (lf 3391851) (lf 118759872987196) (lf 918813498284261508)) (node (lf 1433647) (lf 86867861487646) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 9150611998930776129622) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1712305) (lf 990883187016384526) (lf 1712305) (lf 1712305))) (node (node (lf 84022336846697872777953286) (lf 1026915281966759980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447603) (lf 11677630510) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544182333624451366932) (lf 15234940950) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2039929) (lf 14765162516) (lf 2039929) (lf 2039929))) (node (node (lf 88521357582479) (lf 15301910628) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 786486) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859683) (lf 972878681226281016) (lf 1859683) (lf 1859683)) (node (lf 3260681) (lf 12616957978) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3162439) (lf 6936804525309719674918) (lf 1237127)) (node (lf 12416524453) (lf 786460) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 138552827412566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1663147) (lf 990879888347234316) (lf 1663147) (lf 1663147))) (node (node (lf 7600770206283894702214) (lf 3473785) (lf 14765555780) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 8486430102297896402974) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 1022407284762116108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 127552879132686) (lf 2007251) (lf 2007251))) (node (node (lf 5972893719) (lf 1135006071070359604) (lf 5972893719) (lf 5972893719)) (node (lf 34638441930803) (lf 981880382721572910) (lf 34638441930803) (lf 34638441930803)) (node (lf 118211661586583) (lf 2056218) (lf 118211661586583) (lf 118211661586583)) (node (lf 136904835801273) (lf 6936723451720333836310) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 87046200935750735069642768) (lf 1026933971449659399) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103916332548268) (lf 1117010363385823286) (lf 103916332548268) (lf 103916332548268)) (node (lf 128108474179749) (lf 12617277500) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293461) (lf 6936714450018637217824) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646727) (lf 3408215) (lf 103365904662576) (lf 1646727)) (node (lf 11745452171) (lf 125351037141020) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 139653278580836) (lf 13490512069) (lf 13490512069)) (node (lf 16980484301) (lf 990893082486964236) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715087) (lf 3473791) (lf 10805715087) (lf 10805715087)) (node (lf 26941189365801) (lf 11543167020) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781587041621250719886) (lf 1022405085873045518) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131093) (lf 7674566191972782178324) (lf 8121131093) (lf 8121131093))) (node (node (lf 14564139161) (lf 138547391594550) (lf 14564139161) (lf 14564139161)) (node (lf 66524279119897) (lf 12080283700) (lf 66524279119897) (lf 66524279119897)) (node (lf 136903762043081) (lf 1044959918857977888) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436585663037500) (lf 108861718052886) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1351717) (lf 10603446300) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 119859250413626) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076843046387410583718) (lf 124809335406672) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227941) (lf 7969822190140798730272) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 8560226086891635212320) (lf 548883)) (node (lf 56628540203047) (lf 1026916379263352860) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 13690994764) (lf 1613893) (lf 1613893)) (node (lf 15638241449) (lf 666609712409772044) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476787339) (lf 3514795) (lf 7231979464182001549372) (lf 11476787339)) (node (lf 130304812916909) (lf 1135043453861691420) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 9298194954321929224270) (lf 13758980235) (lf 13758980235)) (node (lf 1958121) (lf 82472901722126) (lf 1958121) (lf 1958121))) (node (node (lf 1220629) (lf 136347495137287) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 981879283209945132) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 124809334915092) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 7674692292762348781588) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537050976269) (lf 688133) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178115550791936065562) (lf 9150611980239078457396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103053766861) (lf 1022420481317765168) (lf 139103053766861) (lf 139103053766861)) (node (lf 17047716088) (lf 120957419438106) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 303109) (lf 3506491) (lf 7969822192339821985828) (lf 303109)) (node (lf 7046766631) (lf 138546787041308) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 14630469716) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 855760899175301132) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3482023) (lf 990906279982137406) (lf 1171471)) (node (lf 34637904994319) (lf 9150422816960100646942) (lf 34637904994319) (lf 34637904994319)) (node (lf 121509793849485) (lf 9298194960918998990938) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 990888684574605326) (lf 958547) (lf 958547))) (node (node (lf 118207768879251) (lf 98964972421172) (lf 118207768879251) (lf 118207768879251)) (node (lf 99517816152213) (lf 125356003328046) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 124805575901210) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 855766396733440022) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 855771900802154638) (lf 16643981317) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860077) (lf 16912449590) (lf 68723570860077) (lf 68723570860077)) (node (lf 811043) (lf 120958628094008) (lf 811043) (lf 811043)) (node (lf 3244301) (lf 12751192090) (lf 3244301) (lf 3244301)))) (node (node (node (lf 139271) (lf 3457357) (lf 7010609516003201613862) (lf 139271)) (node (lf 15637881001) (lf 16912449564) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489704943750) (lf 126458467762266) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693645) (lf 6936714439023520940044) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 3219847) (lf 118761215164496) (lf 1187857)) (node (lf 96218744414351) (lf 1116979577060229150) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920481182758551622) (lf 1022420478901846028) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023635) (lf 7969669061156398088212) (lf 2023635) (lf 2023635))) (node (node (lf 3825475609) (lf 442375) (lf 3825475609) (lf 3825475609)) (node (lf 31339772698647) (lf 837768490630168628) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068054) (lf 1022413883174158368) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1007707) (lf 96767089967126) (lf 1007707) (lf 1007707))) (node (node (lf 10805821592) (lf 125353251864660) (lf 10805821592) (lf 10805821592)) (node (lf 1135011022429913260) (lf 1035947767908483126) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003056068993060733092) (lf 138003474792510) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277079) (lf 6936723457217891975200) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646725) (lf 3178841) (lf 990906279042613296) (lf 1646725)) (node (lf 1417261) (lf 1035945568885194780) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 138555109113976) (lf 14027399365) (lf 14027399365)) (node (lf 8523735143) (lf 990895281510252556) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 113258623778823) (lf 11879456909) (lf 11879456909)) (node (lf 1369121227842846736) (lf 112161729380396) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1712209) (lf 124809334865934) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 6493992585651732906004) (lf 8389566517) (lf 8389566517))) (node (node (lf 50031738740763) (lf 12482723847) (lf 50031738740763) (lf 50031738740763)) (node (lf 11511308765289616048152) (lf 125356405981236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136354006220952) (lf 1022420480512458788) (lf 136354006220952) (lf 136354006220952)) (node (lf 139104664395965) (lf 118757322850326) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88255274414891845003001860) (lf 86867861291036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866527) (lf 136351925076026) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273498665) (lf 120960775381080) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162407) (lf 7231970441589584003104) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 14765260832) (lf 1138823)) (node (lf 127004935774371) (lf 918833285130780700) (lf 127004935774371) (lf 127004935774371)) (node (lf 55531042086981) (lf 138552156323916) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 7010429357724455305228) (lf 893027) (lf 893027))) (node (node (lf 42334217805837) (lf 3506533) (lf 990896384243122236) (lf 42334217805837)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504387) (lf 125351037239380) (lf 14698504387) (lf 14698504387)) (node (lf 15906709713) (lf 7674566188674247294990) (lf 15906709713) (lf 15906709713))) (node (node (lf 83418980840616371656237060) (lf 10604306462) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638579221) (lf 11677384750) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569923) (lf 124804636295190) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7674701299961603538964) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636831121435) (lf 14362001413) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399648939) (lf 1026922976333217846) (lf 103916399648939) (lf 103916399648939)) (node (lf 138553297944780) (lf 1044959919931719728) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326211) (lf 11811553306) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1351813) (lf 3277117) (lf 7969840206738331500580) (lf 1351813)) (node (lf 3825606697) (lf 981886979388424220) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768226848774) (lf 16643981396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958115) (lf 9395453964) (lf 1958115) (lf 1958115))) (node (node (lf 81605370651179753903570950) (lf 3473779) (lf 14765506622) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169894) (lf 117658348077086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 1135032458745249888) (lf 130306155323533) (lf 130306155323533)) (node (lf 974899) (lf 990895281644470286) (lf 974899) (lf 974899))) (node (node (lf 7895918115861830975622) (lf 918833288956182580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025301) (lf 139649654702126) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713788998) (lf 138001460477978) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130745) (lf 6789122477532624715798) (lf 16712130745) (lf 16712130745))) (node (node (lf 855771900802154638) (lf 16912523388) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570810909) (lf 981897974504865846) (lf 68723570810909) (lf 68723570810909)) (node (lf 1859747) (lf 1130507972691607612) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 120960238354458) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598033) (lf 3260753) (lf 990910676418101286) (lf 598033)) (node (lf 3959791659) (lf 1117004865827602460) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 15301640288) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 7010510422517748121612) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 3441021) (lf 14765719640) (lf 5435957263)) (node (lf 131404458745999) (lf 9150566932148176764958) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300615) (lf 1022435872064864268) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056371) (lf 120956211380244) (lf 2056371) (lf 2056371))) (node (node (lf 10805780631) (lf 113254932594695) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855654) (lf 1026919677798301748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 1022424878290599968) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 7010609507207108591638) (lf 2056411) (lf 2056411))) (node (node (lf 2617548835) (lf 1026938371845161046) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148511) (lf 1035953265466703926) (lf 34638576148511) (lf 34638576148511)) (node (lf 108203214782563847118798918) (lf 1022435875822960708) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408159) (lf 91270202834976) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1384601) (lf 3359067) (lf 14765391920) (lf 1384601)) (node (lf 33538124849165) (lf 119853210615836) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638077641) (lf 9298086866831360507980) (lf 15638077641) (lf 15638077641)) (node (lf 8523735087) (lf 104463000387596) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 98965106622492) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 119858310889516) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632368042000) (lf 124804502077460) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980582645) (lf 990882087907393556) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590831888008332066826) (lf 927843783054671879) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136351858458792) (lf 139650057355316) (lf 136351858458792) (lf 136351858458792)) (node (lf 1794139) (lf 1022435873675477028) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 792721498568917018) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413499043) (lf 1134993975837704220) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044446) (lf 9150512904345811009594) (lf 139650796044446) (lf 139650796044446)) (node (lf 66527500738601) (lf 14496522328) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309863) (lf 103364830920736) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p34573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c607e8084a45f218c298487b8fda1eaa3d7c0670f5e21ea916c7ad118a21723f7c8c50fdd48ae0798084a45305bc0425227852a0f52912cc6d0cba2c0a911c2fb24431a24173521fa1e21bd431087648b130e5490b8588a43b1464208844ea43708e40f9458d8ebe1a4424d878d0dae1632902c75f0b22163c3219204a4330c5c18a91aaa42f20e44238888a42b1d641f091d8a42716ac898d13110fd21c64668870a42303fc04251478eb205d48a3520f908e20e2452c8b7114946463ac83e1232148363ac830b07be0e42905c44d0bd5239e473882f0eff1d543bf86bf0721482644785a8a40f44dc46c52058dae1e32901c5170b01480646e888ea30f16cc8c351ff8e2e19dc3be51a58c8e1b842c94895912a46928fec65f013e12b2875c50109dd43a63b090e9075243ac8fdc315062e46b23eec8d50fb947e63f391f78f5e019a874c7610c9e09c413990e89053231441451f589020212416c88b105947ce28b85408f4f1e9c4005193a3261df2458c8b10c6547c6333849b239d47be34482e2a3db1bd45c547a18f42236a8c9c75711ce23ac3d387a111b222048c986210ed546763ab84890cb646728f5c26d0ca147a624891e7819613c28f2c76104da0fd434983a30db21e328f1c8e910fd46963ab85850b0618a48d247838eaa1e0a8f0c76104e60ea28efc07d010207528eec67d0f05476e3439164a3b31c6c3c048958ea6239c47587a70f42236444091d88f471e8c44a51d98b0a160c31086b70ec9475e2b08540a3ab063c73f51bfa03e169486d45778cba46fc3be45738ae602042bb51d38ec20fdc3c6455b8ec222ba2aac55b0dae15528e8c67f0eaa1c6c1f5877ea39f1a1c32851cd893a126401851cb8eaa1d948e4c80b238f1d5438b86770efd471612a861a8bc716cc2f151c38b761a34226872d0be14706248919e8edf196c37a876ea37f202c3b551bd849609142e951bb8b7616fc11348ad8f4e22b431951b98c66236447488aca36f199c8b482a505f6089a443c7a3110d46d632d91b38eaa46c43b2911991b21e9c43f88e7223146c6246867d0eaa1acc35b877d225e16028d7c8dd110146b6250849f006146ae24b8493006146a63be912fa25e22028d3c3cb0ce20a92451c8a311d9469635e877ca34716f42df8030a3431c643be4857916e215a8cfc67322c9467647587a11102239c3d388d90eca1adc2c0519b8eaa1dfa8ccc1e90459465e065826d07e60b9a405d18911cd1e963d2880a91472334451519584c20afa8c3c4370bc521ce45288b710e51e163c29187057d449e8938784a3271d5c2c086b70ed146461858390a31f09841858398a31b144429f477d8eaa1df28c5c87f231323a446c4809916e20228c3c809116e23ba8c2c2250d1e08a28c1c051044a1a3c42747af916a1eba8c0c40908a10d3601f824503c2083a1a1c3430da20d328bfc0fb03b945f6028824705960892056c03b052a02b28bdc7c922f3235c3f141838a32163a0c0c183001e06028bbc10f021a1b9a8bac30f074545ce01e87030251407601f826303c6184c10650178db21b942a95011a02e40742359010a02f11b42349016a017117c234900aa2e300f40b38084a2df16ec2f38650a2db0784106516b80a6103c248844ea2d3091c12282a4a2cf079c13a4fe3848208f47f182931f9945963b082670ca1458e3468fd5892219427e5cfcb1fc208c47ea4fcb846e08f47e5516180760a7c25f80b0a2bf0fec34983fea2bb08fc1b8515b84c619cc8acc4950ca145368a682f2a2af1d841ff515586720df28a9d14f015e454633982a4a29f00ec056514d901a1fb646b87ec909f0914427514b82d6076a427c05103c208a2000c013000e000403384390f5220c646a884e8fbf20c446e87de8edb1e9c46c876ca2931d4c41788370f4e1e8c46c88870b06161435b86210ed906b61f180bb0359451e1cb86c50b0d45163aa871b07da1e128a1d1430eda23643d3882f11720e4431786c6a287187c31186c70722450645e88cd106544fe0858126a21f1d7c887513d80f215d289dc5110ac214fa89cc69509e944de474882ea26b1d54185871b0732441c3bf5133a226169a898c8e9111944be3d088ea895b13e424384ac83b307642ca512d888e00c2895c4f90b5544a63aa8831106e1e843d188eb110e1df43148584a203197c8805127a20e0e5287ec5b10df6196487e5125861e0d2a891c1bb059e06e2890c5610b4d447e2dc85d0a23b07bc1768280a2371d7c24a8592a2331d5433e848d0efa1af42c051178eb619bc24a87790d9e164a88ac1770731444e876888ca2231d7c28c910f8936163287ac75f21e9443637b865d077a1d9a885c7552215440e3aa9102a2171e043c186b30c3a1d9a884c75502e2440e88187a711b21da435986b90f020e4c883c8eb220b237441851038eaa20bc47383930d7e1e02880c09f050943fe1838390a1fb07c42e550fb89f2169a87cc75510fe22043d387a111b223ac3b2861d0ef90e063aa878111d61e8444084890cbe0e043608580a1ef159c39c50f5893622be28c859487031d5433f825d0efe18cc47588dd115d0dfe1c0807f06fd43ce375865b0ecd43c63ab85130b0143be3ab8177072943b647488e6a1d7164c37283a8a1d3164c0ecc51f0a4200c20ebc1d700f20762873c40f08ad4396243843709ad) (ReplayFast.packedGroup 6 0x28601980a0814700cc05140a78066029a099c047026504c60238130826b011c09a412f808e04ba05ec045017902fe02280be8437012410d421d8092087210cc0490431047e01a811e83f300dc0fc411d806a047221dc04b087510f6025843c8873012c21c443f809610fa3c0c7550f01219646e88649133237444c47b191d21ec244bc8e9114121b6474886c904323a441047fd916a1ff23f8c8b50fe11ee645a87b890bf22d44534811916a20423e1c8b50f85214e45a885e909322d4429479b918a1e6a423c8c510911fee46287fa8fab23143ea47cb918a1f2a413c847104d207e423881e90eb225c43a486b912e21aa42cc89710b122ae45b88b0913723344654819919a2062433c8cd10cd2136466889a908b211442648a9908a22aa430c84510c1215642288549117222c45448439116210a420c88b1081204e44588128fff222c3ff47f391161fca3ccc8d70f3120ee46b883a8fef23543fb46c791861b1a459c8c10d8d1ece45f86c68f6322e43634633916618ca033c7b300cd1eae3d880668f531eac033479f8f52019a00cc79f00311e763ce80188f371e6c00c47998f320062893c3e50cfe1d540ba8261224d20e641c884711e6466a440c3e702ee0e4c3628755072a18c435f862b233623ac46e88810b0d47763aa91dc87231d641c843998eb20e621c9c75907250e5e3ac83968ecb1d4c3b2476b8ea61daa879c75321e516163ab85848b031d5c2c045838eae160a2c3c7570b0d171e2d885c68b9316c42e445cb8b62172a94bc053252d4a660299298a52b013494a52838b7a4a0a91dc04f247549562dd9254a5031404940521d80a64872911c263244546660289198a30709148c1518580a24612056c0f7015946f62dc91bca303014c8c051a784ce469a8cbc695232d4a6e33e91a0915f1d7c45741838ebe060a8bac76122e945b6122916ca2c303e48b0422580a20892113c051044d08a60288228845b0144116445380a6114a22bc05308ad11460298450889f014c227445580a61152873c05321cd1e363ae878c84570144115420d807e08322c8c75f0b21163e3af858e87571d841d545958ebe16522c9c75f0b25445e2cb9116816700ec05940af807602ba0f6c5bf03d910562de8414824f00f40934123807a048a068c04d01a1035602680d48be316ec2f8513f807a44fa09fc04f027d05060278140828b013c0a24143809e050a069c04d01a5033602680cc819f013406740b1807602c205ac03b0169049601e8124827b013c09e4129807a04a22e9c5b90ba5175e2dc85d68bdf16ec2f745ed8b7617b22f5c5bb0bd5082e01f820a842700fc109420f807e083a108c03f042110ae020842a88530104214442f808210ba216c041085910c6020843087471d841d143a58ec20e921d3c761074d0ea63b083a8a21b1d4c88645d58b7217522ecc5b90bb11de63ad8778a4b7013494d4c078ea6301a65dc7531975174633085d0a377199c92d51a58ebe46928a4c051237543be1db8177229243ba955c19b0b514aa60668097254f026432852a580ce046c3e487aaa547114c2de84110dcd4a76373811525394a86324827304e21b9c94fc51b0a3a00c294ec649253915b60aa80390ad94a76323809b2345178633b85e0a53703cc2709294a533137c94bc40f08a14a5604c80cea527013402882e4980f1d5c3ac8c06a52319640f8828099771d5c3aa8cbaa4171c9c34385bb0c16482a943d287251f014c2aa528d8b7e192410782a689b7121c27c84daa517438c82285c3219d4a2680385c31fa14a1e39385550aae1044228528582da0772941c47308f21052940c68724ff1244278527d8ae2155293dcc73086e313a93ccf2f03223a3285acec32172135485a4fbb9f1a3d240d38ea29e4b3c947dd818b1d0149de5658c65038a295a3b6c7530ed948062d9867b0e3e49da8c4c6550de609841f2918891b7480446d5277842e17828c4c67f105f1d4c8c447a78f4e20ba93ac6f30caa1d9e3a98766a4d716ec935527384ce0a9a401c8b7100549c624690f0a4df062c69a526d807a00fc381912482fb1f740be47698ea61da287fc26121fd49ae305872524a949a61438650a4cf085417682bea4cb145c2c151898ece239e8c488e6a4c7498c851485b916e216a931c5c3212d38d60c281911c691db63b6882ea4c3133c4c651c98ea647243b3456d8a5615b292fc5450dcd49763ac826107ba0e4292dc03b007e0bec13182a6a283450436352598462364a920d24100cd495e0339241014d409601f8041204a41542e19050a4ab1a0c2f6487f90fe23a444685a68ba316e438086130ba1227645b889ca4a72acc928c3ed1735493e33b85dea49b1d743b082cf07f91f9e42f88b50fcd1eb646287ad00cd48b6916806690f7019c43d81f2a497226c46688dea493058404242cb8596089a3e8c8d50fa1491e4528884a46b05ac91a48bb91ba22ec3635245a48a2bd41d98ae8a48b0edc1de8b6485ef019c3d688c5101e0bda2b6c56d023a21e643c87c991ae1f222b6c4650ad9490e03380a1248348dc3d5523f8fca074291ec1030261455e3ae9156a477058c09e51799052203a3dad1790f6920964668824a4731bec45ec8cd117a1b1a40bc8dd102d1efe46a87bea46748cc5fc48738e3a14fc43985dea46f235c3da523581f60212919c3e1176d)) (q (ReplayFast.packedGroup 6 0x3c418054318a021a1c33286b10bb650b2a17c6f3239550b624887df059e13c2a15c3bf140d50a6020803b09951f7e129805309220ff420087610fbe509c328919f07420e7418092a300e24ef2a13c5bd0dc2114c27881b50aad1f7e129807d01020c041be83e384ce0f1c9d341ad87c609840d687df07295096187934587524d141d254238782508632e876aa83f202c9ca541d824e099ca0a541b82d204a2a0cc267074d505e36883a8a82b0c5c1d454138ac20464a08c5110a61503e07a80b4a81b057c0a1540b8f921f4aa04c68d0ca1501e07680b4a80b19fc8cd540382320caa9dac7a30b51475e2b0851123ae1bf408c93b4a8031bac3b453ff87824ff637a92d0a7f715842d453f98cae4f229fbc7b90f994fd613683aaa7e7122425753f18e1e1e029f7c7190f014fb632d876aa7d71af49f4c6290b014f9e47888e30f061e0430e86b30ec91e1633f8784a7cb1a34396844d0bd54f8e0f886fb0b8d4f861f688a6a7bf0c1445e53dd82e6160a9ecc3ef27b14f6e1d988caa7b319fc3c153d78dea1da29eac26305514f4e13182e6a7a3098c32853cf82ee0e5a9e6c5130b054f2e34983f50f194f2620f85caa78f0c3c9509174a78b123434084dca78744bc2c24829a39a1942407c80f10520dda96ac70925a94f063b2880b0f014efe43288eaa77b4a841d453bb8e5a1b9a99ac68d26694ee6384911ea76f18b42c053b58a624ece432886ea763024401853af8cba1d92983c6f7260d451633e9144a75b04b49d5c5630a8143e637b90f911294ea60ae813ca74f0c3c1d453a58412174a9d1c217057d4e864519200a73f1cb42f6539d8e364c829cdc5b30e3e22f29ccc30f07494e5e13983a6a72b0efc9c9c6f70ed1483612f83b724194e4644d8738a71f187c3b2538d907a1f2c08d538b8f6223628fcd1f903994e26041938780fe15f226dc0bb0d02136a9c2d2ff0a814e0e096872123af14448eb53818dd64b029bfc12d23e54df632782a8a6f704b439091f2a6f30c2c1c9537782c6050a9bac0f509954dce335820ca6e30924115536f838a406a9b6c16b07094dae3d188d0a2f345e417c536982e20e4a9b3c30f068d4d96395878ca5db4bb43c65363822e0d1a9b0cf7703423b2214ec29d0ca14d7e0af813ca6071444981534b8cfa477427c934b09b54d763e487a8a6b7082433685d8a6b31bd4960918b22a54d5e3108764a6ab0f243bc53538d2a19429a8c5110a594d3e38c85610f02444c2d448e987ce23a29a6c26707454d2e0d285aaa6930c3c37353478dea15843b488db0b514d161368400a687219c44d88bd0a620c7c39c534188d6090c916d22d09f94cfe32a86f30ec94aae3d185412556160a99ec09701a94cee1339174a673024c8a7533783fe0a92990c51326414cd622684eaa6671bd438c8561264f4c9c2d45331881a10a2997d0f90b021884314876510161df2996c6fd11794c8637a92cf21f216044759320a657096c1cc53298aca16a2993c88f111a1e8487693258eca18743be5323a1da1604990c6290ef94c7e20f86570df21444296886910c6227443685c50a7e4c662f984330bd546f644385828bdf17ac2f786350d1e46f498c8224a63b202c3b3531b90d6238a98cc1e10ba54c5e204844ea62b4b0427c92afa55e238a989c767240e0e4a988c6570ac21be4288841f0a5a12ac987c85710d14bfe43a88b2a5cb1bac38992e50ac643c4219888325fe17aa986c6ed0a2e158c96b530b84960892984d1af0b014c1e1df8766a60b1bd496053038ac614fa980c897118d4bfe44d92fd8be61cd2213c66b084e447a97dc36506894be644388b2a59319a496452d7883e4b5a97bc7a111914bd61278384a5e7058409e52f18dda17d439b52ef8ac248269679208a5db19141d352eb8dd6159c96788c90e714ba6129837ca5cf0b9c174826b04514b9628b856321e24b8e29f92e190e2220a96fc16702494b7613683a29f0f3e1c29e8f8aa5b7039c17b52d98bea486e32b921aa5af49948a952d584120d12969d18b0ecd4b4632e8766a58b07140b992c4a59f46bc3d090fea59b107c2b085110df214b2965c7d10f3d4b26382911ea58f124427552c58b064b0e89885a8a583196c3b252bfa3161da246ac4f911a94af6375865b255a4aee8c58764a573481c1ca52b781e6034a95ac85b11094ace2b385a6a56303f40ea52af8f46169a956c517255312242c0528d891a1602932c52d24af219c441524f8cba472a91ec6ef0ace1cd291ac7ab10260be290fc5190b25486e20f85c4a407159439a51d984c20e628dbc0f101a513b632184eca31f102422951558ac61cd28a9c48921e1451e01992568b131d642c447858eaa1e122bbc7530aed450e3a99142a1df097c8775135809a4aa288ac5b9251921ce2d98872a21312248a350ff8ea6487a872c051236d07663af81d8a03b093480e4fe38076454a71ac2431fc523a61dc910891bb1d6488a48d787c244d246ac67921c917862d985e0919b064c71a48cb8eb243fa462c0472479230e2d9924e8597014416548c184a648d245fc75524c922e63ab9202916f00dc90d48b582c20df2458c3dd231d229e3aa91d89143093c8aa43958eb20e522e2c5b10b89046e01a811a8bbf16cc2ef41f5806e07d20fbc03703ed07ce01b81f2884700e4211442180721082052c0330149) (q (ReplayFast.packedGroup 6 0x226439a45df8e6a4c042ef54cb862645dc1a54817902e2322a64d19b0c560e42a63c819113622f419585270e715316399852ca9872274442489f895e216444f54c1860a1ec2a5fc437253623bc42d84d6a97b221c471876aa977095c1c252fb892a127c21545c791de23b444e889b0b8e1cdc0f792faa9730c3c892834502ce048aa5bc6d9075152d6104866d0549226644c88c8a96743b48cd54b1855a0aa40ff8269006152be36b8750a95b1bdc1d98766a957444c3be53a58cda4e929e3c761278d52a637a8764826f00ac01281372895529e8bb9492a94b036c0ce81cca813114c227916b2811528e0a094a182260444373549f812203b48a780af28ca03343e2c4910d2a51ea00bc017001e135405f843910aa1f12a4ec26b04461a3c171549ba9161e7a268c6350c86132a264c4d10c761322262c4c5096e1942a4cc0170845525e188837ca92b0c5413883a88f9f046c1b8882d0f9d524e0b28122a9231fcc425402384ae008aa47c2dd28f552362ee821aa9171f443fb812f0432066415780cca3eb00cc072879e8047008c00e816f23e952263a583869fab1c242ec47db88ea17943328fd508a113ce42a87da89db13b42794f6f8096011c7b754878d161e32a42c7ab10260bd2a41c07f0af500560978015043152060b581dca8ff08dc8a3547d80fa0772a3dc67327a151e607a9284a8ef11843d654758c76193c15254738ce21c1c3bc5471896612fc32847bb89c603423d9c8a50f6507960f2820e80cb0914112406380c6017c03281f30fe61f3c3dd946f8236003c05053f780c6017c008801527ed51b62a58140a7ef02849fb811ca8d7173c21654698e5a155a10ec35703be0872304c409231e1824216546780f21432a05c11b281604c2a32c09101da033a3bfc75928c222ac41a88ef0efd518635d86c32893466ca22d107072150a604980f9015d4b1e24d8594a25b4a7ca258553027644b28bec24d041d43be8fb80670fae21540998017087132f65be8b09075e2fe2198c6870a02124427883310ec21d745d0c3fd01960ffa3efc5190aad0cc63438501092213c433287df0ca20b64275917d0d621d2c12b8475197a186c96390ef17420cc41bf50ef8f120ff25d0c6870a02199424884eb09e245f4358874b04ae1f7c328809728a6014ca14944b0aae078c0f586cf06fe1a1c2808665092213ac278917d0d621d2c12b84750fbe194465e861b258e0b6412d85f321de0ff41ed879106ca0e140b3834b075a31c463986eb0ed2237c46c889b226e1cdc35f871507222e82963c053092250a41d0837f28921c243c492a1254532f63438501092213c433287df0ca2025c275917d0d6211d412b874b00a650a42248607288a03b421684c7197a4b1ca304cbd83b209948a74ca7997a1584653546185b251841fe54638e26159429f54618f221672a2fc61d2335510e3d888c6a84f0c2c8a1527f8d7e0e428bec6870a02124427884eb0fbe1994355825301e250cca2f927f0ca20994a21917d0f1217b4a13527f8d0e140493f545f8d0e140424884f10fbe094ca19919f059e1e4c1fe545d821204baa1ac0dd01b63f9aa16c0e901be3a72963d165070a01e48a747df8922140434385bb0b721f7c3a582570c3611d427547df8daa1b6c2dd85bf0d9a1404332849128521a1c35892c72502013407882cf018e06d4275944b285a1f7a963c491258e50d4278545b88d237d2a2cc1670695515e2dc85bd099611bc21654358daa1b6c2dd849101e20b3ca1a80cd231e024426550ef8a02124434390ef09d551566f38d910bba380293fd24d24fd51463d5888b0c09511e0408083070950c603d9446a85b199428086870f261e241bf8331284e1ac2198d18f00a6095c23a861b0e120cc2877c0530bb6124433285010d0e50c4a1686b10be6095c23a861b0b7213c4a28875d0f221e24328837f0e1243bc8c78331a5460cc42ec50efa8a6025c16c837f0e12014c21984912852155ca2586e521de078c3888365070a059c1a583ad28aa515c39b86ef1881515e46788a50bbe19ec59e54558e221bac39b88cf119222943d085df0c3a1d9aa29c161070943be04b837f0eba1244a1483db0d9e143c3728519253e4a840f1826521de03048b8834b075a2ed45fb8c77187e0c2c37a871f228543be5648bf7160e31dc8778c58a8a314043438665285a1ac42ed943108ea095ca24861aa89f4bdc3b4544ba53e155a461c717238e228c4615449892213c42dc805328520dfc1c2870900f205840b39449088e512ca26c6d90dca155aa25d44b0da61b5c328809705b20ff413881150061512e2ab86dd0ca20b6495083fca8930dfc384918f08a6132c2ec80290412453aa16d43104a650b4a23c079070950b635594310bb619942808687285a509e12984910eba1e2427882cf286650d48c784cb0512024432880cd284e50de0408384a31f11bc8c7543584a6014c2489429088e110c04281610aae1b3c37286e1286a50dca22c42d099550b612985010cca124434384f1059e50cca16919f07f950b62ed86d50d9a50b2a21c651058e0ff48b28300a883077c0f9543f85260832a1ecd1d064e3612a1dc3b5143950e6a1c83af0762281aa1ccaf5077628eaa1bc65109e20a24a19543580a616e42e986510dce078c2788097253d50c63c9874b0e8e1cfca185433859e) (ReplayFast.packedGroup 6 0x2e2c58e8b611b160d5c6934b8b8e6644542b38d931a660d5c5ad4b439686342c1908d0296870c8c1928d76963b16ec5c58b6117322c7429582171a090dce2df85bb044e191c2dc8d591aca357c6b78d63202235540ad803904861ccc0248ddd287e083c66684cb0636039425491f7190e2d0c415821706e537766ad8d590dc616e43668d53068a0c84ac24917823e19c436695630ef218fc32485b90b7609dc15482a5122e343c6898d591aca357c6ab815b0072119411f8ddd0d62358c30d80eb08ea48d40258d609bbb16e435484bd1ade1cccac38c1d083e31aa689c16501ea0772687c07f040a04a248bc6710c92558c152811f0d9a1b8c2dc85bf068e083c03d807f03ba35646ad8d012aa60c8c5b7433d9b8a16946e4411f823e16ec2dc8257286e186a08fc6710c92558c2dd85bf22d2047a0f9c4bd015d047e33886492ac61b343bc95a503e6356c08f863f1aaa245c35784bd01f20a946ab80af150a0cf469a80911a0233bc172818d0566285248bc6712ac61b3408f863f0dc6343a0f9c11f0ce21b34ab1863f0dc607cc48b8d0f8d62094c1498a8e952316e42dd957514512a3e1bf945907092a3611e82371ae12a1e23584671bb921ee0ef887a922f192435782a5150a0cf43e48915922a064c0c48cfe922b342c0c28d3c8f9316e42dd956114a907ce33886492ac609dc3b18dd303e61abc1528a85067a354418d8d1d031a04140a8938d2b2507ceab18dd3023e19c4324863f0b7616fc13b87630d62094c14990e51b0a364c11881df03e606246a841f3949e56640b78387063607cc3f7883d0789047e33895630c92569432385bb0b7e09dc15582a9049e2a1419e86af05f60c6c113811f09960e1452e814702de56543e48d1d1bc63804acc95788f93343c54180e908d616946ef8d9119be012411b84a9228d047e2df86712ac61924155824f0b76569415482fb044e2a1418d86af067a191c2dc85bd04ee17ec2529457085a116423c80a72b2a047c6898a832b1e054448987c90b4a159c66e8d8f122e51fa3e4c5bb28aa364466f891528fd029e6ad8d6f199a34046b18d551aca00cc0cb80e5014e012411b8155248117ee2dc85bd085d047eaca8d131506563c01a8151023e1f343e485fb122703840748cdc8bf716e42dd8a87151e244c54685fb23ed2a1e5438a91122e17dc8fb4a878bea17fc48a87a895072a0c5434d13ab32293a687cd0f1a26377466e8d8f02a2119c0708049046e51be3d687a90f6e297e3e4946e94bb16e42dd8d5b1ade33346808d631abe065c2548a5f14ba17d452d55a582d6077407d80f50551568e260842e9a1f00d401c8d0eab2b565466b81911a1556560c99594ab43007c03480aeab3f0cf4542559d82ce566e1298384ab3337d42d28e00ab2f02440685169a2d208a2acac1951991361e6c38d9f0466364a6c3c241046e361aac9cdd303260f126b5cd6b2b2337c42d28dfcab1f34542d28d1299fb344429e8cfc8f6b038404587b4ab1b01ec03c8386ab17057c0d881d2ab13059409455878b7216ec61f8c3b0bea30f2ac2c5c3172d560e5228a49083e2942ac0cb6f16ee107c5b547b581421ed40e7557f8fc21f44097554786ce28b288ac72f0b7216ec2df9547222a0774040807f02ca083c30d954916e955eeabd8c60aafb11dcaa7557b8bea317a542c5b90b7e54ea541c5b90b762a142fa8a82aaf314ac536557786ce2ebaabaca270bea2892ab9c5c31abd55c636a86e10ab955be0a58130aadb05bc1c3556b9b3655a60739234aacf1b543708556aacb120430d55638eea3812ab0ca530bea2942aafc0c109e155762dd85bf0451556e0e28a2caab318c42c355578b7216fc128820eaaab495c29855539abe14ac6b255518a2e160aaa7c5b90b7a10b247fc88b0f5523ee47d88ff0109553625c84770855552e1ab8d20aa93361468e83251b79551e038807303b955160b38128aa870c946c0554191d644141c9553f838a2af2a9ecd750b8636a2a9dc24f041d54e66ac8d53064a3402a9bc2fb07f954d66f48dfd0a7a34ba88ac07b01f603d488a553380f60772a98c48d0b0954be1ed878caa5b1c143bc53a58e124e923d7c7af0ad554ae31a863d05cd54a61a695192a4f19b488f546d82c651b2a92c1630a9611cc2bc5523881210b2a90c49b09e1153e2a785510dcd547e3e4811aaa3b0924114551b821605740a0551983c2082aa8bc0f7229d412615d9048a8c7145ca315515862a09c41d1530b8be24c2c2f555138bb2094488f55118ce60aaaa87c73f0e8e1b9a9bac0fd26e95436332850b01ea1332a55c5670e1e52ac2d4550b809e01340e05509a3f6541ea8283aaa3f71b948fd55058c9e09c413981d8aa0703ec9425391a72223b2a44c25702d65222a80c4910a024cd2a7fc24f042553f633286b0a9f7159c90454f9918e1ce2997c7190a2e4cbaa7bc8f1253553d698e877ca9e7057c09f54f18eca462c94654ef8d22474aa76c87f251953ae389856529d31d9497b8734a9cf0c1439087b0a9cb11349f294dd0aba17c491d824b00560892a71c12d1e9553860b08142912f225c46c51fba3f61652a6fc5190aa552e60ff94b8a9bb11343968552a47f1eb491f54db890e135aa6cc55b0c9e0eaa8b1c5bb22c5535e20b85c4a9ab43b48ff54d3892a22baa68c24d0601533e3db80a0a99b)))) (q (q (ReplayFast.packedGroup 6 0x11cc22747e38fc60742929c09101da02ba920d46507e6565a010c04b28ed006e00d8021010940468088122a38b45dc0914a5fa46e297a8bec07922f701f42be5173808e066c8fc513d8e9a56349425115881610aa872c125202345cc8bb4e358e4e1c942294e1d84ae186a199c12506660cfc3734e178d1a17b26f1c093012a19426efc47b28d537761229518823f00d408f4dc3880a177421d4dad811212a40524da981da453a6afc03b01ea02126a1c4e109ca19426a0c6910f1934e637587669a6f0f34a394d3389ce13a43284d2585920b4c3284cfb8a7a04c267ac4750bca4a5a43cc7ab105a0dc208ec11d10f215aa665c7750f2d32d601480d0994f01f489e41f78462077c0fb4005909247dc0028438990f025c16480d0839f073c8bd811c9717023405e48cd919a385c0c48e1c814f1e540534b89990e06540c48cca916b094c45a4b4382d21d42548d43d1ba52a364088a1c884319242104a878a2653b2541ca8317f62ee41ef8acc9507494c1f083e7155920fe5f883e1175d20465a18d751b460c9c68447c981b633d22e4d5a517120d1a210c2ab19620aa2203cb991a410f16191815302350e3e0a48103025d0e365438de308c637d2179ca8d24b236120fcc15902a2345208fd1f70f9a0472053c6712ac6192413b8763023e029c1c7838d1506172415281f9080e055c21087c91b3e354411f80e7152234cc5c583c5107e20ec40887e305e652940e682af19f60664606c0ed012203325c5c31b064644fc68e4a9182ae16ec084819b039a1f843e8812f06ae213c6c941f9aac616f42dc842d04ee24545488b99171606246e98dc103f234925c5cd511a82347c0fcc467008e07e22e4ca830dc61924ab183a90b7a16e433886cd0ef20e34216838f014e047c3238293068a172448a8a911716506c6e98d3d1aee37046e485c30e6630340ba8cb5115e329c65745c9823e0e3c20382fd0b912a0e1c6838f014e047c33886cd2ac61de432486e305560aa41268cb1068e34dc2e48a5d150534de5c58c879a7a061c66b4b97807e00ec1554a839b7a36c454186af0b4a36b21c6c459071e029c08f86710d9a558c3bc8277071a24545488157172e321c69b81891aa234e46a0824301ce00e45cc8d431a3d34de0ab845900ee01bc6e98d971b82090c07380391a6e468c0858d251a87011c91a4d378102349e0128122998347dc399882b06ed2e5eab180a7071a2454040838f023e19c436687790dc62e2c69e818719ae0a4c1a2812897172a4448a86e30b7216f436681950312332c6a882932b460d1469b8d4128360c842e18d470e662e5a548cda3031234ea1c6c083071e047c1c684070b93558c1c780a7023e09dc3b187c90b7216fc6e98d510b92083c6c28321143917266e986e30b7216fc366831b068a0f14a1f883f19d21ee42e3c0e1011602821c6c6492ac61164041838f0ce216e42df8277054a07bc10787630f220e34210c7c91ba50e363718649075216bc2dc85bb0d9a1f241c68d50880f1f246de438f814e047c33886cd2ac61de432485b90b7609dc3b185f30d521e4435582a5190e07bcaab82510c3611642408475071e368c6d88dad1a7616940c48a4e871f1b8c32483a90b5e16e42dd86cd17160e3c1c68d39047e241c548438f867a293a1c6c31b078a29545288a3b14a6296441e87110dda1d641c6838f238e211c47788ed0b8e227444d88bd0cae172439a8525080e10825c5cb8b009607e60fc823f1b2e062469c4b8b9b8606246a141f982ae2a440c48d9703f23702548c1571a7235040fcc0392ad1029e2dc85bb03f22e2c8e2811f0ce21b34ab180a71716192437181f914ba0d1c65882ab01ee4a145484cb18b7216fc8be4b8b8b7219c43669563014e07e452e86e3023e0d1c32485bf054a4e1c1074a918dc61b341a38d591ab635bc69a8d01031a0c8c5484a5d82d215f20fcc5bd0b7219c43669563014e0b2c08f86490dc616fc03e8081010607e452e82a9054a02bc107802502460d1a52ec47d08e6120422c80830b7216fc13b8ca91ab2356c6af8d6f1ac63584121804b171650fc52e8ccd01ca12a45cc8d21029a34d40c791469717356c6ac86e30d9a0d146a9941b064234d4680818d152107e6053847d08e6120422c80830b7a16e433886cd2ac60b2c08f86470dc616fc25284cb17160d1c1078ca91abe3584a9c8d53080a35bc13b8e350b8607e4a48842299530204a3e4b8b814e15cc2398b992ae10dce07580dd19e90b2e23c842c814f047c33886cd2ac61de436a86e10b7216ec2df85bd04ee0dcc643842d00fa0204041845908ee11ec2378b8b059610bc25284c103ba35646b28d6f1aaa358405387330bba2e646548cc10ab215846584b8b8b7a16e41b9842d010201f408f8b8b03ba35625c5c6712ac61b343bc83730b7216f4217842d0b2e01f4040847b0dc619241d181dd1aca35bc5c58d349a1f16e42de95a2990f19242dc85bd2b460aa25ccc15d0216048a5c5c7330f9231640ba8bf69713344c0b2917f05512d8607d8b5f82ca077258ecd0f041d245e1fc878c86e7245c08f86710d9a558c37185b90b7616fc35582fd0d5e0bfc17d822706e607740af8165068e083c58e8da31b6236a46848dbd1aea14aca9e832717112c7637186cd068e16e45a18b1d1afe38046ef8d911a56170c1ab8b5e963b) (ReplayFast.packedGroup 6 0x58f6377963cace31bbcb38567d8d2a126c32844c9885a1322b3dc1752c9d455638991549087210c3ec5679906658d62c3862d117958c613196352c62460c1525677973206eab3ac18b0a6559ce38e88bcace316cc3889628ac170c44b05566f8ac614c2b36c7591106222445e920f0c5e0e62a63c6ef298d592e289848d0b0d582e132960aabd3098c336867304c616e49ad82092bd119b62dc866d26b6592c23d566b807e00ec15144299faa10a42e953ab8e264eaa23dd35b274a10a623d8428acd3124426656678c761ac28acc66522b159961958db310294f7e38a93deacc71cb492a4283813e197c141566180fe01e4180565f890e12bab2ec65f1155596e12983008817102c25155eb9fe657ac7ae533b878e4ceab2cd50523f60ea2b2bc64f075159561d586450c9e1e34b29c6d70b29130e7838f9d031639a225ac4b5098619429fac3f527e9593e289964eaca33e8c7f881871cdd593e2448586ac9b378c057564b88161942b24c0f70169591e205842eac8b1c942f65643840600c27cccf991fc945d61f99174ac833dfc0c78e429f33398c0c38f98ac7f174c2eb846f081219ac214563d8e26158c39c563b8be607bc2e956399e223e8c0c58e6eac6f05a4092444b80a6112c0184579810615e2869c6430b29423e21b90d29b6f058c09f4db39b6e36cc3d8508ba11e3c44295908aac6b0aa492982e0ac67144c2c356318552494c9e9562f80f20342b16c4130a450c5618a83aaac5700b4aa956298eae144c45d5627870a0d22b12c07f0492048c1a456238bb2544c105562185f6465ab0fc6650d0e124494084eb1b52548c26551e78d2a479ab0ec26d07e60eaab0dc4910cca4a046d484cc8c67122431988ab241e22148845619a3424c2628b930911d5499e34186b124ce495299bc265266d45d61369174ac2f042c09f54e1a9c2050c0ae834697931c3c38d8bc8ac2b12542c851ad8dca0c4c8d68594ac27163c2c88521094200c2b08c51f093e164ab07c495233d2a3e5478344abdb00c402995ecac1b00bc20895ecac1707fc0f6560982e62252b03c267054958162fa9200abc7236431595e2ac07098c33386508b1305dc3c187810c5618a435e8588ac0311d422755ff8ece202c9f051db8cce126c8ed55fd813e0eec72b55fb8166024c1d3531da63a466a9edd4ad240e4f6aafcc30707624da2afbc3670e2a1cda001c04700054ef63b093bc839f05440e7433382ce0cca002c04b00091f3e0a987cea75b1c849d652a18ec24a82951c053254557c638d95f0a6a31bd49a847b5830e1ed200bc0df002d04de0398136a753042c9d454bf8cfa52faa30c62528c14b5e37c92d6abdf0c2caf755ed8d1657b2918c04f246112fe25e84be9b87119c6e14cfb829e33ea6d6c0df1b59523611b948c8c1311ec304543b875e50eaa15c3bd28554bc638892f0abab058caea413384a204caae6c4752b9956a624b95a8a48303b492055278496549aafac72b279551061189440884318dc21045c7830e171aa1fc24d287d50d606f9434a85b03aca1645e18e2e1782462c149118922c63ac88b09b5302446d4552388de548aacbc0ed2b2d57ce23c954ea90f1ca4a43535b8e124d6a98bc46f262d4a662389298a30707848c1518188de46028b6c03f22d957c61f08839232157be12f83e1072157b6394930aabd7068475d55b9862656e2af4d47b096a0a9a08ec1550239579e17d93d4abcb483c4728768abc744dc1c844278c2a109aaf0c1750b09577ea3585eaabbb1614aedd12f2335576630e862328911376161863109b9575e24a921ea453094c91455d58a9a0502ac2c8bb10460d7a19fc16702520cfc8e255538852561421650ef81f202d2099c47b2aa5000e877800500061f5c09955d3808e053c3d653b984164ee410655d1846e170c0ef81f4a54f1c042e94c8781e2034464392a6ab9f09bc16e92a6ab9b179422855cb8d0e1ac431d84f0ab93199c358401b824604a4012801b040a453a9fbc6450c9e13d2031d3f700c5571e07e81dcab8b0b6432855c38c6a191415255c1881610a2adfc7270ab956f607e9284ab7703cc06844bb81f212eaabac0f92ae956e61888030ab6f00bc106406583c20192adac68709221994328523182be48c29a4c761269156ce3328491250256c669295af81e244d2255c487095556b62de85bb0dc21b542a995ab88e21142174c16503a50b86174864505c154b6334952c897f1d7c25f91a51bc5569ead384c6aa0f1b94a8355a98152026e134809a91af098446b50d79d92435c26a90d2ab4f19cc8a784c8ab4b1a0c3585593a1da4a6a439c4370bea21ca0bfc17f0fba1f1aac7c6610ba5563633085d4897712ec058558780fe15d270bc44f1c2e114a044c0892b0d54ce03f9532ab0f036405155858cd6174aabfc28d0ca155e6a3880aea2e7061c01980e9029645caabac4bb015d07ce07c81f2aae31f0405f42ad82da15f2151c2a30c7a0ab2ab1c4810af95586279843caaa7173c30d553d8cc2447aa9cc025229d549e2f28228aa3f05bc1c2551983165162a76c47b0859529623a8452a923082ca93820ea8ff1304057547daafe0732a3bc0f5015d2146a8f8850a8e703d48a7546b881211bc21454598116028aa2bc72b1a8150de12b808483b703bc0ed482d905a1f629c6c24906f94e1ea50813ea4b3)) (q (ReplayFast.packedGroup 6 0x2dd41bf836702323c2c0938dd5862e0e926d2cc530a261d5c5d787150dde1cbcba58c6725ba36942b98c470ac6375445388ed10e2226c45e93ab06a258f296ec72f18a65d2c63385130b925ce45d78715135a26ac37783eb166a293c9e392dd075a0f243ba8b7506fe0d9c08c9664a5bb198c3ad92dd0da21b8cb8396ed2432166a9e3c303060a4b741e48b749b4b314c2e49739175e3694181830516ea0f241d24da58e5e5d2c63385130eae1724b9c8baf0e2a26b44d586ef2bca318439693c716ea0dfc1b38da52b0a58a410a88c924aa17ccafb52e1825a05cc8f992e10b05597624a8597243d58c6243965ca27319fc33b867d166a318461480cb089a126c89c45c98e5e5d2cba88c5317e22ebc63383e106161d64b9c87150dde485447688eb220a17242b98c470a22158c6ea88bc8b93293c3318baf135a26acba983ad07620ed45ba8b010e0e34dc2cb9631166a22c40c488af235a401432785c8aea742843ba8182aea32fc4ba5974f8a262ebc63387150dde0c2c3ac974da42a23b445e86252df14b6637792d8ae971e44b9c5745849608aa46ec1772e8a161c318862d22822372b9cc72f2e721e5aa6cd1fb29b15d263a988bb117a23ac46f945eae735d1c6238baf18ca5d2462992cf10de1c542b191f311921cbc2b9963d06aa5ce2ba4d74917e226ac4d69508ae932ebc1859747188e144463287530dde521c630939b11be5c9c52757478e56595aba2c3df061605dcb3651a1917e44bc8d053c78e0e0f249e356f98eae1df447696f911d5587e280961ea8871bbc2889442ad971444b6556ad9136219c37785352d5a1cd2b64c7b110c6231cb6456c18d0e1404b609523098d5bee33796faae871c4cba0544987ca19fc1309448aa8305c41f3954123355d0637785110ac61ec4917573fa25e160ab9ec67f2c315cee45e88830b01495e29892570b013b26764859109420352b94c51302321bbc183817507625ca42c386310c5a45041cb57398b3a42eab9bd111019a168ab9ac64505515cce33382a6a8bf517c3b257318cce0aa2b97c5f527c54d5e8d787a126ae58cab96c62b072d5cae4719394a5734ae43b45729860e1bbc4418889110e219c40c920f0a620cac1cb87310c5e22cab93c3b90ed14c6638985630a2221c444d853f263245529fec3b727f9232e1d988caae4b319462f933f11b2478c938964f1852033460b4483885e120a9e7d137279d5c8e07780ceac630becb185721a74a11ec10486ab005202bc151571f8cae4f22b8ec64f093e12845cb8030ae371c142e957198e561b9ab8bc7751f19422e020803d211510a6b218428acaf1a143c6455bacae156ab8ac5a322215c4e28c875f2d775aec4574f19830a3c629e4c365083e1bbc42688672792486c0f787330686045c29a561782ba585ab88c44d0e5a1a34985570f87565c3636c878cae171a0caef57098e5a4ef2b83c6630ef146a68d49152ae0b181c9f255df8c0e577c88f57038cae107c331875b0d120bec9e88263090a51d415481ef013a227c9e45701910e454ab7fc0f529015bf63ba9088adf7165c3bc56898d125a22b7cc8bd235e4edab7bc6870a021ac2363c7550d8d5bd60659280ad134694b448592ad831404b609668968b19fc5a254b3a9662362b79c7a10ed15bc63af868922b55bbe3ba8efeace320ccb3846c7a8c21b1c45e920f2ce323b4a6455e5a38e59c447554618c5e51825a2c67d1689232eaf288caaddb1a248f556038d12580ab75c4790af9146e2ab85550a361142b74c24706012d761838b5cadcf1d74349915aadcb531c46f56e3a57649c20d6c17103595adeb5b83aaacab0fdcb2a561b8a02586ab70c6070d615b7e39591d29d9302ec76456898a3e1484b448650acd319942809668a3d31a1428091e8819b140406656dd8a02124426552cba59604c2b6dc3f91a8138be0cb8e2eadb350c4a4056d7898a0aa28bdd28502da45eab6ad2c327995b4e1fa92dca9831c54a6056d18d1617aaa21c713288645529e8c671014e4f42b67c72b122d21fe27c887f22a5590e020803f0bb110a6b218428ad9b105cb665131a262454a48bc693122d4b5e28992d69b670c146d9566f8a2259bab66c8670a59531690d841f2989447633086b1223a174ab65c5632d934554b63d6ad0a595b163448400ad870a4c1a140cd89221a1c33284eb2502548c06684caad8336a427740cd815202ac06656bf9bc602ca9f9c8d923c6593c28988df10ce238442b93f2aceb01ec30d53f3acea4fcab5ed18b267d5aee8d696b98c8e1b9ab4fc30b0dea5a7ab5bc26707b146b618891acad6b56e437356738a2259cab4fc5112d3d5ace1d583a7061e0f62b58c5c3084552be36794aead5f1a5427856ad8be6105c88f56ab84da0fcc1d356a9861e5872b53c7250bd55a9636886d90ea15a8e33592a6ad43069c765569f8e42450a1cad13723c6144c0ba8394ad3b061429847fd80a2014c2f8421984321ff43eb54278e2a509ab4dc083044d5a66b4a88df0ed15a5e21985e2ad2b1c5418294c6ad271caca6f5691820a046a299c035007214ca42ec85d108e108ab47c709277959ce2d99672ad1b45dc093568b89361642b44c26f04d600c2b43c49b23cd5a1608b8530ad071c2421356818a5a21ac459567f8a321b9ab11c02f084a588a8aac6ef22a90e562c386310729) (q (ReplayFast.packedGroup 6 0x144cba65635831a4b1c28785309703062c0c284af2bba2e0234ac75b0d29577633e94aaaa831d6437785132cd951861fe81bca20f0e6431586312bb92206a308a568ad713e42b541f583be07d22b5c56b0959162644091070b1151860ba8c5a9327098c34482fb05c521f690788f3106e221c28b919b0c52161a43bc68905c9047608e8993075a310438a86eb284d1fce185944915ca0f84af8919b11d6096c882967d26f205d457f411d8fe6264c43e8993023a1bc45b747f3875a55022b5c1870b5507d63ff87f304364bc40fa411d875a1c544c9811d0ad618aca3091908ad70f848cd88eb220a4de45248175186d04761d6899310ee0d9c1f0830b0e2a59c440c811d0cc60cac18d86c70a1e1d6c1c483cf014e58d4315856aac6b0c2c1f095d9289257c48cd825b11de23ac42b910526f22cbcb78967d1492308c608818b095921de1d688772a835184af74877932621dc43ec3cd15f521de4c98b6e8ad71dd41d695f10cfa264c2c9849b184504761d6871507c20c2c36396711136209440c944913260d9cafb832b06521ce41b0835f046e040c0a4846d0a72077c2b5811d10fa21dc3ff87d1043604c433b9540a8c3483c47992149327264c89cc77b2ef5264e1d69461079a264c89c86ef07c21c5418585c90ace1b1cb3885130a22226c57f8c450e6a097c2f995f127ca19dc62b521f82ea58d289cc99309361bbc1d683e10e2a0c2c3ba86c70a1e164a4c7cc13131e2634bba8c1a932751841e686ef075a0f8438a830b0b92159c363850f0a2614444c98c272d022bfa4c9c3cd0e0e1d6c1d68775243e2be44c98995184a097caf885930cee191c250849f227230b290fc67d2be25a5412f8495243e2bf2b4ac3e12be2466c12f88f115f22bdc3d190faa8c31d6c37783ad07c21c5418585c90ace1b1ca24967128c2144c44d873516e62c6c2f986892d2a029cb0182fb093657245b684f70cfa44cc8cd569f8dde1c541858759103222f42888a4b2c9e2dc2b4ac389079d5a3e226855cad03097c33e95f0acf319f48cd564f8dde0c2cbb5542786160f84aec87672d825dda9eece6d1fda061c7d053bb84c60b929bfd25305c91ece2d987b324014d5e2d8841f2d0144e6adc93ba91af19fc46b4ec98dca07b275dcb990aad26b605d8eba935717245d748218dde5b2a336c2670601172633687150b920f6c37789ab075a26b41e48a4f16ea0d9c18281190656205440f90ed1042234c1af95f72c7a08542f98c471d920fd43c58789166a17b410b8c609d93319c8e3966318c126b633685c90dde1cbc632879707ee0fd456189ad182e4b0446c91e3149e168c7648c5302e6593a764cb3515861cbcaf285910ae6311c24d85631d9230a24d6c66d0b921cbc3cb83f715861e2c4d5839d0ec226b46298a4f0b3a05cc7e349ada2b212543708594935726ac3c889ab2272314c28987570cda1c542e486ef18ce198c4d68ac307e62cd4baa88ed11d646bc9388c2926ae166cb83952d0e0e317c5ba85b127bd4d5e343871518ce172433683f3166a5d5447788a5101219fc3b083db092214049ab8c5f0b72194412d9281016e0b0416182ed042e1ac43038c60a6af1a1c2e4866d07e62cd42e0960518c216ec8e0961e935b144c38a85c907b61e0447591af27ba293a4d5d13918a619b42e486ef0e5e31943cb83f707ea1e245618a4f0b3a05cc9ab886f26fe311cb3c89ab2eb2305a4d5c9ad1356509cb478c5eacf31cbc5ba837f06ce0efc84254278cca2b0c527817318ca170499f972511b259e48f19271185144e633689ad13565962214c709085119b689c87910cd944e66328bf10b920f6c3778a4f0772509cb4f8513188e5794629466d97e217241ff83fd2ef619b41d68c670e2a17241ed86ef2e9e51846298b75079a293c89c8b008cdb5dec3ad8c670e2a17241ed86ef2e9e1a2462991172e06293c89c8b0104c619b4b4a8b74a2730c2c89c57038b92445c60b830b0e2a0f6c3778c5f149e5c0c5809139876a097c36395f10a2244e4623577b8e5e1e5abbcc3b9149d5ddeaec931ca967144ca5956c191b218ac89b9190acf31244b60566dacda59e496e57758ebe46b4bb846958d2a4f42bb9c17126255dc62dd93baaedf08249ad84c105452b760ba8adcaedb1a0c39686070bd55dae1b3811907620caa458c26106161c543778511117a20cc4588391031a5d02bb4c76107521b8cada537f8e2a158c9bf568f861e5a3a46ec30b0eae2372bb3c11102895d263b68390a41b0edc3b6920ca9675d2430f862529661d92bb2c81906515d8e38496c8aec31a0c98c575f889617c2b37c6ef2cdd59d603e9674aebb18b48f19632aeb7094c8b8538b8b624e2c99f5759a582462cb27575782323cbabaac3eb28095b262b186ef2d915a561d89460a77714649dd546186ce0f84185870f0eb259c4a309694aea70ed4af7575184be57c2ba5c217106620941af573982c6558ab85c6630e0a5c2a9dbc8df11b222f48f193b6adfb52840a255e58a321654af28182accb04e4ab155e5892a168aac2c3b92d3d55660b08140a78f213c17153ab84c652d296ec1751e1755641cc4da584be0edc9fe9207072117266d285c9175e26b44d58f0b2e96319c1f683eb15862cd48fd961c9e171cbcb9c85c9175e3c2c1e48b7506fe0d9cb7e4f0b8e5e17245278baf2732) (ReplayFast.packedGroup 6 0x181c9d2911f1616105c04f852d261e12ba410d2cb24ba1994377811d0e2a0c2c3ac8a59102e2dfc4118c7b27165c9c4108c6e904704744118c5d092a1d7c92e8a59102e2dfc4e489c50cca1c5418587590e0e165cb7d83ad0b92225c41991072d122cfa965c179023a314292ec179023a158c6284805900a237a785c7091703159c37788bb1701369602580470a85208646f8709100b219c44d88208b6f16dc99f417982f220143c895e48cd319a4b2148cf80ea00fc01e8073070a0d0a402c8052ef512ae20f84aa9133181c2ea485991c2215c25548059b4a04742e4880507122b341ff81d707be05c40e28f84900b369438a811d02f217242b3881711325974610866316fe201430388cf18e920169d2971b161607bc12f83b52202201442c91fd21ea30ca467c75f0e2a17cc34b86a90d5648f44678857114a480459f96872bd230cc8fe8b0a9133597461089c5139231bc5bf870711325dd463a48998bea4b6444c923c9b4b047452c45b78bea16da46bc0b3094222ba255c4f9095505e637788d702f229343c88c5b07725c9c46c9137131e441c56096cf16652376903910682f31c5446b86850e560c2c0bc952f2a8105e638a86ef0a26235c2e488dd0d0a27bc0bc925c931f0c2c1ef9368902f1bbc38a83672c9e205c39c48d7823a3174411c5130dde047438a830b0eb22964aa0817507be0f745668b3f104631ec2e488971106592cb3d8c332dea308244bc6ef02f622f42d88c6e90bf198c344875b014e34dc17d8263079a5b5a411c1750a261d64b9388df11b25d7445e479da41e0e5a2dbd2f7247914e699f88972c0914ce980923c82f719a438285670dde219c44d898e82f31bbc38a85130eb20c2c9c5856722561cac29b96cf0f1a0f6c6d288230b66187c2da85b70eca237c46c8867104a226c8f191370a6614b429c923d0e723c2c233836902f605e4300888b0f39208e38a86ef0a2623742b3830b0eb258a445e87b110462324419888310c648f439c8f0b0a5a14c42f9836b06d205e423388d702360d8c3e6885f0c02085c58d8b37274a2b9292ec6850a261cac37796cf0f221e3459e85c907b6159c92e85b10b6631b463986612e0a181c92a8c3100ca49c42ea96cd110549762b387150dde144c46e853706161d64b1488bd0f62208c464888310c648f439c92710a6217cc1b583671862235c9f28363042e31ca89cc367163544ae38a83670766513c39c48dd87be2372883c30b24b92e063d888c910c6263eb63923c925731bc9ab8c2091af040ca0547f384c20e4228ac72d2d1d047608e921488f72094b384393a4961d920fac2fb2b9104761c988eb220a04743778514823b235c89c81f50e0e0e4c475910511da226c08e87150b925c1cb3685670e7211ec2cb87f325965d4c57b93c916051fce38a88eb220a0e4c46b85c92cda11ec476889b0ace1ce41b2923d0be644e40fa8707023a5c1c47887a310ce23bc334964310425ab4b8d911f022e080c20b83470a5a1b6418986c10fe511ee23d8a4c8fe719a42dc875b0eb2165cb8587f304be5d4c5228a4b0ad643d452347f387c20c2c503892b15ee2c1487d867715f21fcc414818d2655235e1c988eb220a1456524975315f511ee1f0830b2ea6441c57f41f5872623ac882847b140e07d4574447ba87657ba1c9d13911d644148d7811d07c21cbc185867107261ba435b86ed0dde1bc43bc8a4918762dbc96e8c370b2e11eca18972087272e041c9830b0e2a0f8447688250a72226c47788a5023a1d642e4966d247a159c2f9873906d60da446b93ab134629342d885f50bfa22f462b85150a2231149f29663184e085489548d797021c541c988ed1136172491e85f3274a159c39c91390e0e23c43d18867023a0c2c3ac96fb2596235c2d8971f0bea22f4288898e91af0c2c60c90fb1856126c34a8b3711ae58d4a2452cb94a25c7c5224b81872626ac1c9830b0e2a0f8447688250a72226c3ac923d0ace17cc39c836b06d20d9c50e893917022ddc2d885f50bfa22f4b4f8b790a2a1444b3193e5042a2db4895c3632bba072c0e292ca97032874b368b730e2a23b444d923d0be6159c89c8671014e1d6c47887a311d644144778857023a0f841858705223e5ab4b7d841716d644aca2495d923224de458d825b0c6259f45c0512b8326063489588d716da2c6c24d869487270c2c38a83e114920e4c8838c36872744e413b8a4903ea2dbc38388ed023a0f8438a830b0eb230e4b7d8c112bee0d9423d8c3b0b62195c45e83930a1e4b1c611447b84125c8423d834300f200b409155f79136209438a835f0e721cdc10a85650be630d49d2966318764bc461e41f591da226c41283e10e2a0c2c1b381f4a75731549d285f30c0e1aac62b93ab24022cca1b0c265044907d6afb836106be08dc0fa56cb881210aab60d105235e3c2ab18c5a32d1515ae33e9630872723bc42b84ad09f223c43d188eb220a15ac2d5819507254f2632b93c8a9b713e4a6d56958d065b82afcc6830c0e447c25c86b0a9af1ac426385f329ad517e46488c70f4243b4a2f53c991364f22414c687105114e6024804706c507d6476889b0e7223ac8828819076257e4a2483290d8e0cac0fa85390fb22312b36c7150dde59b29e4c56727921ce2b40c6f12bed441e0ba9129220d59b618587592cd955060ba9540acdb))))) (q (q (q (ReplayFast.packedGroup 6 0x159cad7831b0dd24d64967888f256603a404792c5038e05f49ac851327ae4ebc87f83c3110620f443387cb108e14c4296811b08c652620bec51311be236443391e30a5a4a34878846309fa123c42e408f8a2605f446f88d910ce478c29893cd02a20614047417d8a264f5c9d790ff1106219c298819302a207341e188410fd1023e28988df11b2219c8f18531279a43c4082811b011e05f43e355ef8cca4d8aaf4c7092bbe2fca594c7092bd22cda50bcb292656285aaf4d5e92bf257bab11c80b27ad57e637495af0e221c243668be1264219dc3be88eb0f424c149d795f796063154b788c1897c30da45f055ef8e1231a2af4c7090d922cdc5d8817927962fcaaefc1791761576e88885a32e6e587aad7c7090e0e31b2aaac67d0ef94c46aed88be9b6712346d94a3f947e05e451848ff89f2121c988460391fe180aa61d153298649e2993c6f50ace1c3c99354378ae6437aa0ec69109d5500e3938750a7a30bdc11f82410e6d4aee32d86bd0d664aec95451fda33a4f9c3c088870d7a4aa28b1c1731f1d43de23f94369b6719f4b0c4d0789f244824e3c70f0ef9234e93881190a26555245dc3050dfa22ea458c16d010a11cc23e84ec90f71ac43318796858b1a3436486cb0bda458c12381e7058a08923fdc7230f1908c6118887a802b1f543fd801490d30a446ee481f81e256bc34380d2903b050c09e872729411dde23c8041009a03c491445af89221404263436986d216bc4e489c5275659645fd43698b5e4f4463d83690eee205638397068eef0da452c8c430b5e4eac5fd872f06fe22c45bf908502320eec788941d16150da652c8c4318ba1d5c38a872f0eee31442b1836906fe22c45bf830502325d04683941b1b5d0da662e877718a220549e88c7b0e0e4eac5fd830f1886158c52c85af138e270c38a8c67103620748aa836506d60da41a381172cde218c43391e310da224493894630b4e16a423080e92459206e2b188c911a246bc43287a3279a59bc0c285a88eef16bc6218a5927a231ec9d58bfb0e5e1ddc08b811916fe0c3c383834b068e093c1c2936d02de310c40d8c670ace42ba40dca59031a064c63385671f151dde62e87150eee21ac468881b1886207637790f718cd206e43588d110c6478c43488a51886317428985af14b24eac5fd8715116220546108c670ace49c491e92c5186617cc5668687092214049f2917518ea2cfc27582170cf65a5a40ac4a50b351dde62185130dde14c42b38c668b5f310c3778a5927a231ec9d58bfb0ec21c5439783ad07920dfc4588b7f060a0464a018815103a21ac40d8c5d0eae144c3d8966f1b6616cc2d78d0718a21ddc63a872d2d19206e1d68c4327562fec9e88c7b07922dfc3778a5911620c14a01881d10d6206c42b811907962c2c40f8c212cde314487a8c3323fa319a40fc3ad18864eac5fd93d118f60f245bf86ef14b222c41829403103e234c2cb911b0a3258f4628554180f2049297cc757255a145c97c55318d36378aa4dc6652c3a1b8c90c93629b671c54397837f116236cc5bf544fa21a0ef40f8940baeca237a9a9c26d26a54fe628b928ca7c702cc6d490ef012a13c29e8c7632ef54f260ba9530a75704740bc8c42a6ff1a2413182fb26fe0aa29bcc489115516261f38588a6d31964b9753638ec25bb29a1c3f72a114cae37a9726a61f119cb58515b8ebe456a980c66b2c450c561388314a2b31d7c8ac401788ba005a09bc06b026d4bde3309694a5bb1c64b3c52cb8ebe5dc293cc6f927f1497633296dca4371d6c9e8520d8df2486a8b5c65927c544ae024949aa23f1bc49a14f0b8cae12aa4c7d279203d24ae185974b220d22c61b38b7e912f11f4286484b8a264edc3b3861f0c4222f444190f090471ca4b68462f9b52463cb6e45b59106222445e920f0c5e0e5a257c50109d5108e32e920c82f316d4211851102f212bc5b845b58b6a108c36086ef0eb20d9c1d996988b930194b1f44af8b6a1d8c2118511095e05e437787150712292cb9383b911be236444d9137220e263c5988abf0d260fe4a43878d18961b2436c85c90ace48f42db87390be631241b293a50cc20f549b196ac8ba7079c11645b582f2108c2888823095d108e0bc86ef0e2a1cbc18587590ba61d8c9c585b50b9215cc2b3912b08461bbc3ac88bd11be5c9c50e4817876628722dac6ef0e2a1d6418585d327161d8c0bc872f0b9215cc2b38817084716cc30f85b51bee1d942d188df094a219c44d852d247a1ce423383690846212c4458600902f1bbc3ac938b117a237cb9387650ca6292cbb18a508ba712bc0bc872f102e174c1bf85c90ae6159c6d78367112d174e40b84af02f21cbc2e485730ace174c3c884ae902f1d6438a830b0dde22ec46484af10421ce41b38817112f1e445be48178eb21c5418585c9112e12bc3c8881718d9225e3ac871506161bbc45d88c9095e208439a85f5112e17cc39c87910eb21c5418586ef117621bc9d68a5718e62b2c39496d10866150ca43835507f222c459e4897895e05e4411c791189d20862b389aa902f198478545d38d0a1d742d885b31bee31b463986610e121ca430395df2da217b42e9968322d657e48b782c500c912be0bc811d095e144462844af904205e4377811d0e2a0c2c3ac8c5114b230842b1881712562dfc33087092d9216cc30f862d18ea) (ReplayFast.packedGroup 6 0x478c46f831b0dd258fc429d27110a558fe9628423175a05e45f75499a44a1b249e59498a9f707145265499811e4b1421189ab1d42237c18d86e91666526442953438e0e2cf491292c508461c1c36493cb26572fe40bc8bb68463012411845fd883a17f42e25313819a20ea567cad10b6e2b3a429c5670a26219c296841d0a624b5c99f94fb259e23640a8888f23c64acc9e680e92d3a041408d87cd09fb214c27e52c597524d0c5f592c5011e1954374830b262609841ee932b1491434e869878ca6274c4c91286c9122e2cba995c3b92e914c4e9a18beb258a023c32a86e906162af41ef963f26564c4ab1fc171149158d690392748bbf1c4c21b86790bbd4d0e3838c412c6a4894211808f0e0e1b3c36686c918724f2c4cc899d165e1a149a1933f157a2ea4470853910b630f4a8291590b46150c88784db184558d691286850e0e30dc962808f0d92167499f88d923c658d4a7796df18464fe461a56359872292455e81d702e607147c6562987725dca901c7132405211e05d884724e157e623a8450abcf199caf3536b838a45549b593fa8b6f1c442db55f783c609d2a4cc6552dc54836a4c920cabd30ee452c55db8c9e131a981c7132605537607882cd2dd1499e1b48bb8a1e305e45d245439822150c2118ba502f22f9a2a1c707183e499c61094870a86304404786550dd20fdc1fa90f110ba5b8c607485d8d9e1b2442e50f18a863044345842321e2304a2a1cc110846023ca4383f72bb6304c55c8ba5025a14443898563267e238446f889d10e2226ca6e85432bbf17cc2198822abb73054ad7c7072bc94ca60e29328aaab0fb45db54dda41a4554609541187ca504228ad3e529ba5ce428a552f8ac64d4620f930526364d422efc5f50bbd53963838c4ea933492c982545f8e0e316aa13d1d1175950461f58b9aa78b43b48e84c01980204745e1539b8d0e13aa9c2cbe32ec22f423f3c7e709f94c8e8f19322a25f49c48979554a66b1c1c5db489f888e13aa32bc41f0cae199c36686cb2c060bec131848528ea0aa40f7809d113e49e2995c3b914914b163838c40a4ff19fca5552678ef648963819224a4c719fc3be489582ea2252211c703084648963838796a3971c6453c4ea18caa52a25ffc56128212ff61db942695cf0f943c149cfa0da3afc159905890831e0c3c0862b24fd194e2958f1488472ffc342808f139e195438186e90d92108c5648bb50f1a245c18583db1676098432944238e062ed43818c630332273c61f8bfd17fe0e24342808f0b621c2438386e90d9a1b2c4208423189a2c1c9b283fb2c065b9cb238c1d0b462b9a5fecbfd0e0631625ffcbfd0e061b3c62c8bff258e30ba5ffc70317fa316438395e50d921a145ff8bfd0e0631648e98c3f18c6023c2b98c4d0ac23a8447f8c1c9d43134c5648c630d9a199424a915926c629540eb933d1676071405d8ea097ff1c0c5fb4bfd97fa1c0c4e7808f0caa1ba4b718c3e97fb1c0c61f851317fe1c0c4e78753011e1ba436786c9267e237c5fe94ef176a2fdc185938b27361c84638848f18992ffe3818c2e97fb1c0c5648703139e023c5fe96bd187e05dc9e64bfd8e0630fc0cc89cf0e121c0c36686cb0d92595c8e58bff26b22ff4ada80cd05b24a028e5c199139e1c2438183f5185e03349ac8c1ca3231a14a975179a5a649c2066c0cd2c3d450638487072bb543fe20b8b518a222d425cfd26320792d462b0852c8fe31fc44154b418eaa0c2c8a0919095cf107c8674a178e362ed24eec7192641210628885611081273e381870718ed21063ac830b025a1c849c2483b8b46443a329d749077229521e1c4492615023e3818709011e31aa15fc71b284d071e3449158811f023c3848c3a811f0afc0e3870f2b5e4c8404787090dd21b3434183c3260a4ebc3298b5116822b9cb078a168ca756bc0e383c30dd24ebc98287090e1e4c8436695f68787071c38795af26421c2462a86e9038e1c3cad789ab0ace237c44d8739247a090c43387e911c61e8c46c90ed011e1c2434185db0d924c9c3be85a72632055c33e80e908d618044548067139e43d44ee42bfab5e071c4d5867f0e1e2e7c8cd88eb0f4252a4329862327ae1ba49d788f10f4623b443388ef1012159ca2f8739247a090c2f9808f06361b241e1817924ce495427b82150b5a0afc0ab80e710810f0e37487e9048617cc18d86c924ce495427b82150b5a0afc161815701ce0be4022880d246a20ec23383c3032614d25cfc1c707b60f941f581c70e1e56bc9908709173e31544d889af2a11071e0e389aaa1e31ba436492e52632188446f876497c312542ca4b2991b61da2473d3e50d524cd2247d3e529ba599428a41c7abd2239c1c4848f11ce0e240e348e78e122f8242ec68d29c9211e442885b278920f633f826107ca0ee4473932a811f023c3848c6f16521c24ad78c690cf61c444238bf307ca466c47587a11079211e3848b2918d2211c1f58bb0908f56bc37487090e0e472c1f19224908345e48ae47e9806a00e429a408f93561fa4047483da65629423f4c7092bbd1f1e2d485a702ae03a443c408f811e071e2b395af0e121c1c3668bf30d0a48242d48c55111e1e8498294a91832583c912408f8e12023c5f98709136226bc62a9343038d123e3848bf30e121b2434291d3038f2b140e28a5082fb1a148e9408f8a26)) (q (ReplayFast.packedGroup 6 0x1b6c36681b125394d5e2dd85bd2bf14d0e2dc85bf05224cd6126820ca65b191c2dc86370b7a11dc266842e994b318c4d58ca4a63f03ecb2d522b88fa48aa98ccfd11fd209ec72753139356318a986d6b7074923ee1de83c111f54c1e38786ef10424c8ca7c52fd90421ce2962c33b06f94aae57a809f147549e686d8ecb09aa4352925c72b0a32434a875c68700a6013424890eaa44b121ca5f51d98cfa271a8c3d0230bba403a8aad6112c25450630596a6a1a7013c029855c9d87468c3af808f0dce147ca5c8030933b595436c86e521a526664cc899d01093a8605780b50cce378a6d2c6710ef132de37c9356992f46042aa4c898ce20f2c13394170ef1320ea6a88d898ff06447384c7d833a3b0a43ec51710fa5b041cc88eb0c56466a571c47108a519e638e867895a3023c3af864709425ad2567c75f2d721652495c08f0ebe146439596ba8d8f144438c86c68853147c290863b085121ce38f892a90db144c996485d91b21daa3b6c76d072d214e2dd85b90c3521469e288d8908f4c149259278905f20bc42386b92889211e8cd86b3105d1fce38d94c88fd30edc32e825f106e238c0ba87670d720e5a3e5c5f10bda103cb0047c784a208323cdcde301591c2675e8ff503423d7a383c08f06960d1c127936c8cf319e48c347038dfa046419645ffa82a049a2fec65b260d17be3af967e8b931b1435e83e5107247622b1d5d92eee578c3b34543811e00fc01e83488a07140caaf4541811e01d401f803d00e6589a29fc179155912ae0478345067e0d2a214c4a1092a10a2211c2452c490d46394868b06a2208a1cac6070bde0d462e485ec858b481c3f9410787720e52047c31b0dd2023c21184ab258a1c4c28885630a821d5c1628655267e4e2c47088df11b2227443388711136478c2fe852d0a621ce439a92710832041c0a985f50a8614fc8f9843b06a213cc0974543a4e2144429f93cd087605cc42842c58a82108c96284ab0ac6144438985ff0e0e1ba44d58acb058a1cd446488c711a246bc43692aa858b4b142a08423244a023c255930d0e121b2438386850a8630c428086650be617d435882c518e5150e2b1851124e21e6c441931918e5150638187cb0e0e1b3c2a0883b0a851c263838c1e8a87150421192c50956158c389808f0e0e1ba42a1870926a231f42db89aa8e13325c63f85f5299a4b622a1c423258a12ac2b18713244a023c364868b263e150a2a0c423258a12ac2ff9225011e1c2438386cd0d921fa44d585410d16211c568931911221f1a423c68b1d424c6446f454188464b144d584ab011e1ba418d85410956108c962922513561c1c04786cd0e1217fc3f48acf192e17d49b58a668f8f1f1c53347e9819a5b9cb0f47cb8fd2176c0478423258a12ac2b1945f26a2320c3818c270caa489438987090e0e1ba43e584910dd21cd42f988230cca1404a91859d098d1fa63838c5718b6023c32a86e9084612ac38992c50ac617d4a7447cb91921e843b2470388464b14255808f0dd20c6c3818423258a12ac2b185ff011e1c1c37486c90bbe1fa457197610f951fa62558423258a1ba404785630bbe1c1c36487e90f9722443e585ff0e0e49da3f4c5110a6e21c49d693848f97108c96289ab0956158c2d447c7838a4fea3cdc67910e501663e5879b00b2046a2ffc5ff09564b14211808f06361ba4381c541135517fe36487070846489496287030956158c04786e90bfe4cac34591d28e0753bc99545ff98e6177c61845418a221c4c2b187530caa3a849c588e111be238c44e886710e2226c3d185fd0fd236942a091552c7a17fc1a887c68a672fd40bc8bb289bb05e45f444aba58a4894211808f0e061b3c3649313135614cc75085b711c2236442b91e3108e05e4255817d17ea123c5f48f0b24e2150ca698bee895712acad793128957214c211808f258a26ac2998ea111c2215c2db865526264d0c15784dd190612ac613885d18ad320e2a18c8289bb214c211808f258a26ac2998ea111be226c3748821108e1c5439a85f30b6e4d0c91286c91912309c470885b10122b0462b83e910464954219821509b932269a182af0e120332423c847011e108c96289ab0a663a8447187a31042556a429c08f08464b144d588530a65211e0478423258a26ac2998ea111b2478c47088570b6e4c4c38186cf108e123c5d38f0b24e25264a698bac908f023c21192c50a6626ac2db8bb2895f12442574533a66a4894364853302fa5392299c08f08464b149a189ab108e1c542fa85332c09211e644964308464b1441093132686489438386e918e65794565871518b649c442388830866226c97e88229913108c962882126264d0c157808f0e121c1c42e80cd2282322496b8cb6ac871c1c61854e5a58a108c383932aa2a3099c1e39150a627108c5d587150d924894a729343055e4b1404787090e0e1b3c99f853911c2237c404885b1136592cb2189ab247a312c55f85f307d2208c92a8433042a13749898c2489bb1a0405d84dcac873114b2194e4ac971b24912817d258a108cb1fd64b17d94d0e9628423268658fcb25c179175558fe9a192250d922fb49e58b30a68756bc9a1555b955a556c2d454998a862eea9a1d343293258fa593c179164d590e04792c5084626ac429cea111b2478c46f831b0dd2214ab1fc08f258a108c4d58ea111b2) (q (ReplayFast.packedGroup 6 0x6440e84913830e51623d5c035006e00cc66d8cc88eef376c3d5411f830a047a277c0d709de244c048947e843b57e46f0408b9bc238142dc85bd043a022c3bb95a319d1047e082811e8eef3784702821d01161b543668751011255342dc85bd085e130466f8cdd19aa1ccc2d28c62843b19242dc86370b7616fc117821d0482090c11e82371b2a35d46c4820d268645a210ec22f0b7616fc6de82350452364a045cd1101121ddc6f08e052a9a516c0458d19011203840198de10b72548c10e8dea9a3302240c38d50811702240458d19030e34ea68ccde11c0a55340458d1101120384019877728b657e46d5821d809648fa045cd110112038401986d50d9a1d443bb8de10b7216f410e842f2a4612946f380211a8e1edc0c3808a9a2302246f08e052a9a5642051cd8b10a5022e051808b1a8d336e667959f19a932566a481851a2d2e866a481891b95298e02796b48fff039c0708cd28f9305640a58d2a8f57012c0248d8c8eef05642fdc1571b6113be07487c8880f26ac5c3409d81de0772044cde109de02246f085b90b7a33bca76957d1926358c2dc85bd013a039466695a31acd08763998c62813b298c6a996971aaa077c07887772be635946b78d6308d608f401b804d0082192437185bf0b7a02746668091006204040858d21029e44ac1ad83571aba3564167825302ce4b14acd959707521e4c5d0409d9aaa01246b78d6308d6354c11e8037080e1eac3ff809d1ab235546b7823d0b72548c5cc95af043a348204ecd6f08d6354c11e8d55009200dc20387ab0ffe02740ef864904a645c42378d61291a17ec15792c52a220c02203d5f31aca053c20347779ade358c2358d01192a33340728c9319b6054c0aa8d590eee359266dca631aa65a5c6aa80491ade08f401b85b90b7a1ea491b8d352ae6546264ad2530982359a531cd6f14c63564121957d1ac611ac2dc85bf0b7a57cc6b2815b192650fc9a19335199a356c13b842f2a4634d407284a51ac2063c0259146992718fc31b86b094c735bcabe8d630b7216fc1278a852b3e083418d83391a0257cc6b2815514c6324c2609252992700d46ad827708d6192431b8ccd055203940cb8a5f2d1245246aa4a638c7e191c2dc86370b7e17ec266943f2b91298612b9170921716fc2de804d012200c437086e3035e0452044cde10b76022426991812a9e11dc6f444ef9952553a044cc931bc2242c04484ee8bef18fc32384f089df16e4a918d6081133784abe8de1011232546f040898c7e18dc044816522fe1ac2044d32d016e5b1c6888deb0b7216f40448ca90855022666d80351a3211ac323863f016e13bc06f80450b7216ec25280892be6298c53087b71bce17dc0aa87ac9a3302dc31f86470b765af46f2490b992602dc6f080410daa18fc32385b90c6e16ec36684331a32402c64a957d09de37d4af98a6314c2242c2fa8a650ea21ac465488c0a01755f46b14d199926191c219863f016e13dc2778a469927378468c8c931a1e359a67fc6550de64722649cd35008a02dc36a863f0c8e16e42de86cd199a00cc67f80d9031e57cc6b38d5b1aca5534b6494c92016358c2778d61085e53b46ac875109aa12946b7815b0e66324a68cc0b71bc218fc323969f245a57ccaa696c909de5b3468c8b992a6a37a46124d199a323532b68c06b03b9346668c818b19c95b36b6495f30daa1b842a956c9aa9a5b1e31f86470b765af2b60c6f3265d5af62789180ad3f3784996c6e30d9a1b543708acf01ea3814260969ea45b4cb4aa74de99be213546f443938de619541c94c958b7216f4a764c938b7216ec64a8c930bee48b2b5dc7750b39156636a86e1009e014c2ac53b1809a4ec2b5cc2a707b15ade25e85a2ad6b042c8d14d279a4e453ab58c4bd21dd5ab607c84bd2d3f02d4053859ead330594ae34ae38b7616f457141db835e076ab4bc24722930b348a45695814e168a08dc10502355a3e3c9959aad13012411b87a899631b8c3669343068e32c2952c10325495a0e22c8255071959fe14d8da8acfb0244a8b567b812202b208dc151023559e61f08b24ace3036c0738cf0a2d726bc8b58926ac9f593c0cd819d19d559be0d981d2acdb16ec2df82470451552eaa58d58accb1b8cb0e5655ac8631ea174c0ef05d1593e69081a719dd592e12f9748ac871e54a5f56278b7616fc12582288fc31f840e6554baa963552b12d2a309d5584e040808306f957e62dc9522abd305ac1be807b290156bead78d60a8b7516c236846b1bd9516ea2d8e00aa9b16e42de954cabc705ac8bf55af9aaa17746b75573894a10baaadc0812a9d4b160b392c4aa8705bc3a683849bb716ec2df951c9af3376c2e18d78a9f335fc2958d02a9cb1d34a66c16f070a020c2be54c9867655129c5d38b1add52fe9338c78a9732fecaf48c7aa9332fec1ee8bb8a8bf03f4a40526f8902095267fd26f0322061c67f425584aa214a99ac5b90b7e4cd2a22cd5704f2356aa0bc63f0c6e37163a586b09b83335c6e084a91b89505610683390551347e68f8ced034234d2426c84d11be44329fdcd531ab20c846ad526fa4de34029e6c07500e20c029e2c07d00f6214a6c5c6d50d9a1aa43a84d719ae2170c6c54da39b921ccc6d153ad838a29629c5d5731aa5171668b95431b690e4e1c985c4a70b37946ed84a919b54dae36a86e10dc6) (ReplayFast.packedGroup 6 0xda42f3866992ea05e44aa45e992de05e44c445e780e601c403a807713310da61b485e70ec646ec9e591e50db215041ec45e786d21e444df405987960162274c6550cba24ba237c6eb29d5112e4b7894f06ce27a21b4c97106d227aa175c65d2c95030e2d888ad10024a42052c7050cd101661318671172d015e028804d0c9e190c175405581c609ecae887f50fde21143db930f00260292005c00b0cca002c7b7866100aa030c7b980491eaa0164005866122da3d3402b8e2d095224b44e5827b0b863d5c3508f7c818701247aa8059001619848b68f4d00ae38b47b784710d4e1a7cb658f571efa3da413d85c312610166333800a80af002c33380451b523a5a02acf69001b11bcb65400b808a3a5c0248f551ede34c4697800b01e203cc00682d705ba030c3288cf50d6100360228e97001603cc078807b00923d547b7822b0bce1794358400b808a3a5c0248f551ede34c4697844b0bd234cc0f384e90449002602a800d001600240038057064e065c02c94ce89d33dbc0248f550fc6179469880451d2e112c2f484e909c6091c35847e39ede01247aa844b1a62011474b85e91a5e174c69945e981a200a40138097013245bcb4d84508897011474b80491eaa3dbc021804b1a6234bc16b82cd05b60b74ae78d331ece1944067848519ea103c35884f708e24a6422785e90442088ca43844b13a223e426c944b10b6157c44985a713cd112e7b787e312be23dc1f0844b0f5625fa3f1c0450086012c26c867d10b623bc3be91d90e3623d44b680850ae2512a3d5c3172c391ea627185a101a2179c24b8799812e19422d0c0f308e2138c65a845089ff023c3a3837e885f506c04791c4843b01fc04181290246023cb1542198336052ca3e41d58eb61d841e940b985124ce2046c5a317c2167200cc0890032348427f80d7011a34a406f8ceb24a636a40ee81650439023604480191a4213fc04684bd2d2a503a046cd2d0033006406b928509fe02340ea90ef097a36a42d080d7229e009405c80190b7216fcab3949315c60774040807f041a5574051821919ee10bc06e8d948b4313fc04681d521de12f406b914f004a02e400c85b90b7e50fc356966d250a559ca498ae3043210bc6da41d59c0a029c27f96b7011902e600c80d72901023600c84ff01ae02e4a40808c8173008420b86470c6e131c9298def01be33da046c01909fe191c370808d281e029c2ca85a0811b006406b81dd03aa16fc27f85b9287e023400c821d2cfa02e40b680810dc61b341a486d50dc21b6c2dd8acf0aae4a8ca9a81d72cc259941e78811171a288c0ba8b66843b01ac371803b0dc202a408a91a283ab023400c84ff0076035c36a863f0c8e1b8c36d85bb0d9a08743d4890b28ca07548ef816d026e58921b9c6d50dc21b8c3668acf0b3908761b98cf101be366205ccced01be3512046c0191a2613fa00cc4ff01121b8432486e30b7216fc3d58d35021200646b180df01d633bc6ab80912d2e1ea46d4943f2cf6045413b83a9043a55146ad93fb2a962d5c1dc8a188033022469a810909fe1f8c0448d3509fe00ec06b8021082e16e42df87a919de593c06e808d1aae50fc3568d53271659b400c805315c611c4ab381b92452552c5584019804202246b084051ade015c02e80391aaa56bc0ef80190f3221543fc8dc30172086a3d5c4ff01121eac3f287a919de03743578d568fcb1eac04484ff0fc700940f98d668f57022469a810909fe1b8432486e30b7216fc6b180df01d633bc6ab80912d2e1ea46d4943f2cf6045413b80a707521eac10ec0891aa65a5c6aa81df0dc61b3418d8345024251043f5821d1aba0b3cb4783fc8f575514aa593fb16c51ea601d85bf0b7a4ec227fcce509fe038c6ce44ff8d5e13fa217c6d50d9a1d442178021082e16e41ab8d8d1b2635c429e8733195d10be6d883571b21086601086cd0daa1d442dc85bb043253e43d49455085e380210cc6e30d9a0d242dc85bb178a2f1c5ad82192a911ea6010852b104233f45e744ff99ca03946f8442f8b862f7a179d5611189087602d805d01ae0d6ca45408981d202246f8408b80b6017c04542198042105c6bc85dd1ae1074638d830b10f9022635780888117022c09841cf843204ba045c7d7109210e2044c0e701d259c43ff8d99012207cc6cd4067845e0904121823d05e63652030c105033a073a010cde12be637842dc85bd29da022c01080611c0208dc6ed8d9080c30084045821d0042019c11b81d101163784702954d011210bc6c785a500c110be6ed808a85e719242dc86370b7e35cca0a8a8480c3018402e822f0b7216fc6ed8d0519a20bcc542820d063609dc0c884fe80cf0744010806100ba08bc0458de11c0a553404485b90b7e566468e8067150a083418d833904ee374c0c9842f19d213fe52f87e2885f022c010821d80ce16e42df943f03f3376c6c341d18042022cacf80679bb60bca010cde11c0a5534a2d80890b7216f40338ded0042568c66f8d4722e62e64695402180ce08746f38d1101123784702954d1bda03a470085b90b7a07e468a803500421f9421784c103a2337a033cd1100cd13be3d492371225019e6f085b90b7a55cc6f08e052a9a02242778e051bc25534a2d808b043a1ddc044815906ca33243d58ce50f52019c91b88611226553427f8d449993343c6f041d18112)))) (q (q (ReplayFast.packedGroup 6 0xee01d803f24e51fe6394882e8f631ffc4d7884700b2007403a87b10ff226d23d8c0591266007403a85db044e1ec2423c0591266007403a8729044e26d43d8c95506ce1ec2417c65500b224cc8c893da8fff00fc020958c8a2b14544df47f9844a49523f1c0a50fc51ec610b90248eff14443fc45158f221452319c71325f115ae08c85671e55145605289c489d3085c33c40c38eae18ca052c4e9137e030c3d88073007a00ec01f8075014a0eb413c827d0ffe1e5470d893b070e0c8c72a40a5814a26bc3d88515127607c4496803f0076395c01e8ef900e601c448281dd03223f3a28ac7b1014a26bc32c86630ad6097433f807300e200ec020807500ee1ffc1e48775120a25d41f2877f1332121428a926081871ec406183ad108e02943ff8795105e09dc02c8073007a00fc03a93cd135e0e1c0f8902906463bda417c0c3075a211c3ff893a894f0c1ca2440c389d226fc417856b0f62097433f87550cc6029413b8059007600fc02093cd127626bc32c81f1018640ac729902d090a1dd42539260905f15ac3d8867f108e1ffc1e489752ea225523d8c4e9105e26fc331887d0f62249a43ec56b105e13a443e89bf0ffe24ec4dc83070e1e51241d8890490fb13a43ca89be905f13a441789be908f13a44df482f905e249c3ca884690c30464779484787960eb44ba893b0ad60c1ca24870f137120be1d6856b0cfe0f341e4892304c257c449047ff8f2a233a3d8cb9704ce25d239bc71929e91bee34191408bcf0edc41744e989d2179a334c6610cd113a64aa805909d224ca334c03f008222622b5c059126513a633491d111d61e84982856b131a01042e886f50076125433284cb0d5e1d949eb84e9075a59aa2b5c6fb0ad621f237dd1d10e361cdc37d89b88e6f474447587a100821744a548655135d1bee476889b0dea0d9c97e46698cd21c6c37a80591266269449d83eb060a52ca334c669011e1c6c37a8059007a00fc499897507d6501489288eb075a5bca334c30b07c21c6c37a94b3134915ae08e89b88a871bd432d92d322a5149e31e84ca870744dc87683e710810da677a8f290b4a3cb2196c1f1298501668dd8059065a179c1b4892712aa149c1c189bf0cba150c4ba926d061e0eb4aff961d1235150e38d8bfc8a4f1be437a89af014a26fa28ac03b0082107c04f88928897195437a841f27e50cb602c8041127646ec19685d1135d0cb619689bf07071e5402c432d924e07c42d885e706d20ef493a88e111be236444e881921fa255437e87550e360c143d8852906590cae37d830525f101661b4805913721bac225832b0706258408e898110c2250c88683bd03e20d9c182940a87070cac02c844b06d226e41c1851512a2097c9fe88e111b243b42a1852712b5150e44e85b10eaa54bc90692d90ad6258c2f9896927ca2572293c03b008249748ec895c8a2b0e0c195844b06d201644dc870f04da218449b910d03e22384423889d12b64da44b485bb0d1e456499089648707112c02c807300e201d403b838311f60e0c430805908960f044dc8369023a24021c1c3690eaa01644dc870f065616c408e86eb24ea238446f88d9113a43b42938543117a143c288838310c2260c28a91d912f9145601d804124ba25ec28a92d917e90e0e02c89b906d21c3c19585b10eaa112c1c1893a8a8726e41b2832b00b20da493a88df10ce238444e87550e1e112c2d883830cba1bac01d80410d8a0c0c1a78543263a19f44a0925d298a24fa293c9b9065601641b4927511be226c3aa870f089616c41c185c10dd61d8c97887392c7a149c45e83030bd2150c385894b128a4b2c99089468bd301cc03a83848a4f01cc01e804100ea149c29283851e190e0e88683bd06ce0c14b72432b88960da402c89b90dd61c3c3aa8073008201d433488df11361ffc1c185e913ae259c4a48367077a0cac39c45e9807e01042f4958c865720641b38305298e0cac2958da68bd319a446f889b00b226e437583690e1e17cc39b85e912761ffe4dc803f008221843ff86611fa91ffe4eb896702f22612334c059089619744dc86eb0ece0eb4467805913721bac225865d0ece01cc038807500ee23ea225d1bb124d01664dc83690e1e26fc334844b0eaa01cc038807500ee1ffc49d8999131a249c47a8059134a2414b9489748fff26fc3348369119e0f241e687ff124519a64df844b11ee26e447c81f1125a01d4039831b070e07c403880770cd22662496c07300e200f401f807500ee266448281192ddd23e62d8836911f227644e6894d0df2233c1e483ad130e097c47a89e50a2625ac38d8b4091eb19bc01d804111e923e647c88cf127523e647c893b079225d247cc369023a255247bc0a5135d23d624a8597099d19a6039803d007e01dc2be88211dfa40fc19190368897112c05289af0cd226e2449c7751d0121f649d886112e919a68dd89270bce21f4430866890fb107c03a8073070a24ec01f804103e240d42f4c36712a9112e4ed89e9094a01cc03a85e910c20e0c225807300ee15f42d1908a86530d9c182832890c30c3c2a04845a1f6444c8ec47ff823a24822ecc6610bb11fe62d892388fdf07c4afe47e5838a458a0d3c1a71e950c9e7e683271fd90da61b487e38f2627123efc673054d1c1694490208d4f055c78746a18e561f7a1b4c36913711a7e21b918c86d3) (ReplayFast.packedGroup 6 0x2f7673c8f1d03223ffa28ac51507ce2f725fec27f17cb170c5814be384f639d24a8c9511d5209ec70940c3876a030a5eecbdd07be302a5f0c039006e00cc72c4bdf8e360d7a5e8cf3b03423a6a32fc0832b0d030e12f865f01852f1e2e1846728a12f1616c925b0ca12f063e383448b03188435b8580972f1a1ca904b638dee0ecc15f44a78762129a469c6fd11a52d6e63f8f1496af0c441064b418a322532571c08f07925c1a4d2c49f134916ae2d588db0ed52b8603c837c95b72084b6a4ad7a2624aca56acf1d064a4102569ceeb032a387a568c3670e2a1ce2511d16d1446213a558c25104ae0d22557c3ad14c7196ca5e92ac94bf17446374a238c0e54f21b0c26306c127ae1a28311044927a607c828d13cf378cabc43178752525437183171051233e1d988ce8e6b03a439c8735109a4d024f2c6290c4a5cea4ecd4112cf22c7a4a5c63b0c8612dc6f194768d7b16e438086e6839f46f43b240bdae021d9200ac6b30d7a252a008c7650f021e0c44393ea801f08cc00a87c1017a003c00881ce939b0f94a0249c5849a0d1245dc71b0eca221c3aa85130b0218a4316919b117623aa3b2d3e711e21e0c4ec8765139a23c433e8781114e1c644e249d9939a23c48e388a717c51d964e6876487330c2c0ba83988ecb23c49f888e30ec9273647888a70f2a4fc45da47658f021e0c45386b30c3a1d945f249c597a2482c5e049c38f26318a4dec17511a926a63ad86830cc61942283c5072abd267e3ab93788cd719ac3b08651233e09cc9808030932300cc01b8039006a3bfc70d84c11df5262e39e8374920726cc4db89bd1352267c4e1890329a6262a481c65b1206271487a89909387268c3c989c30e2e4c844cb49bd8f2a26f2481c85711c2240a4d4c9a913b226f44e6878f138527364e6899693b71224b0c49cd8ac2273401c8035070d27664d480350f26270c8ff89d911d9240e32d890293b3219c4cb86f517fd240e481876a8b9700dc01c86550b95275e30993a493a3093c1be490392060efc1dc83c1127225cc1f18924939b535443149cba2ee58da451c3eb1145271601980392cbd172e37985ca937f06a40a68355025e20b48ae401d803a298a4dcc01d245526d600e936a92170074485492b803a24aa4d7c01d1d85269600e8ad0933b00748aa4999803a526a458c01d116120a600e8828932b0074baf498d803a59624c4c01d29b1261e00e9708930b0074b894983803a54224c0c01d235925fe00e95ec92fb0074918497b803a56e24bac01d2a0d25c600e950492df0074a58496d803a47ea4b5c01d225925a600e93bc92cf0074a254965803a4a7a4b1c01d2541258600e929c91830074460495f803a48624aec01d21d1256e00e91cc92ab00748d541d9803a0762018c01d0061021600e8084927f19fc49f48a3842e228a407c14d101e0be24a8c27d04f2383a4a7c6852d8925363ae9718914719e445192dc92974afc2c149498dc21b5c36e86cf2df9251e28f851908ad251633e87190efa444c6834943803a11f4908412f829a04ba10ec21d00fe020c0918129005a081c21643958d060e52425c753109521b63ab886c8433042410c4231806e08c22efc6ed0bbd25064d58c00927f1c64988493b8dee513a49bc6f522f124ce37a96e29263199c9bf491b8e42246a211c08f084501860c28060925f1b741ba447f8ec24d4a051c47f01451f2e32187ca8b9319fc2e445038922140a439c3dd10e50f1608283c48237061408d404188e60102004c27f001124b61fb899c924f023c9b34923811e4d221a2c08f06890d2e047834a868f023c1a3470b811e1c2a005c0470015248633294d69237145c97049138eae4eda482c08f29c1240634395b291971bdc46548fb8c765c7247cc6f1298123de37893de91eb023ca654869868221a221cc43907820efc57448d587724ae2467c7a1220a0c1ca5686230721214642892c091331bf4a094843809a014c276884291271bfc3bc47fd8e5a1ff243ec2b31d9921360ac81570e712126029804f108f1464adf4843932a014c0269278905f4ab495a88d48fff0bec6d447f9a7562b221e2c18d07890d2604783488fc71d1c39f94a08f871f0c4108c630ac22b6a3e1cad515a6159456b47bb803a43da277c03309dd1ece0cd813080c3036c0304439a8562872009c7c3109202fc009843887e304bc42183f08f6310dca3147a78dd61bdc8f64669a1663b0426a90b6885f0384489437582d210ba09ac375105a04d22f4c2b70566416a2a0ceb71d5e0ac47604535803a1b7c90c91ea8a5f03cc3dd452981ba038c70a451595c22abc1f08ab4871f053c09843878a6a1adc297420f8ce201de15182a903c6083a03ac6610c264a9a02cc01d009e4922020c54b28da00b4229403f86aa0e3a01ec6f525a658ca00ec075003a01644998975007a1f8c2f4403d92aa1454020803d007e0d0c1d69635220d010600e803f008201dc7ea89ae814b441c90390f280ef19844d74075803a0c3c3f1854080e709741da82830f4e441a038cea705663f8201dc64f0995007649d80a5138a01d403987e3070e0164038801d00ee14543a986f7126626e43d885f3007626bc3348999044e26d44aa8711007a010418283670f66085c82885291e0100ee4dc87b10be601d403b85c10c361fe44ba86ab0d3a00ec493884d22d5)) (q (ReplayFast.packedGroup 6 0x38360738e0c9cab062c0c68e7696af2d5cad4897a9c6f395471b46938d26034a7c1c2cf236d3df67c18f7d1ff9412e037806b0af527de36c81148bd32af45658543158115063088084857717a42a082bb20e127ceb5983d493db3f1c0cd8f7888df11bc4f6865d13fd11be4fe89f713e611bc4ff5047824a4394012914f2059410624d84910b313b3e5b28b6f16b205e45bd4e019c023b3a81dc065069140e60a6800e807718f401d42e785ce54ac01d4f839f0639dc0c38fac9f0706247c15037909e07a41a45035830a064471c50338c6e191c263502d8c6e191c2674d8796ae0d1a4afd5151baa361a293c3a512be149c1d34b5796ae0d0a815c9bf20d90aee15d904aa0534cac620502584ca2672805c26503b13fb60c68f8c9b971b8c48a8dca9fcf25ec1a345338a6630f27f0c06f00d615d27abc34706861b8c14f400f86ae003a7a2ca3b142a28744658a568a7f14fc564447988f2570275cc31106913abe02580471e8915e60b785792a8533560d38cd51e7138be7ab819b1f3d355614b926897bb3abc75c9029047a419a466c8cd17ba35547178ed89fb727bc7eacab307722b2a7e6cab3038a2fc27ddc08329053e2e52a954714393e0e0ca8e3c9efb393c0c78f8c9ee73d2480181a91f1917a62f485409edf0ec41df8bf89ed70d0415342ab8c6e19241554e4b9c96063c7c44f6985120a643284f558c6e19241544f51ab4e02ba78bcf17030a3ea27a6c63b26f93a5e31a97349cb3396474b4f2982c6528a6b1c47308a90a76145829c9ac3062c7254cefa90e1a4c9e347bd804256bc6778d631ac21ef46664ee79dce2c1a787c3e724a13b9e57793ab15e93b8e92283af16113ade1de8aee853f0a7cabf4eada4f630c2193c3271dc63b9c1908ee8814b2d945ac8b7d16f62c6c0528b6a823f054408f4e21809601240228eac9c2300d401c80331c410796a4881e51d6d367e7088d9e9d2f3a5c768814d1dcd3c3602580471ed53abe75c8eae9c23039c7084d9f9c2203ac0718e4a9b2f3f240cd8f7c9ae713b42398efa99a700841518cd31b2e367c5fe8d729d033a047f54f0186aa0d6c8294eff8c7a576a77ec1a91f05384e07680911c26519277dc6911df313c477bc4ed0932114a754c0471d5139560738e549daf521c34992e69c6f38dc72a4ed38336068c7db4e5982a23962740ce811ead3b0e3ae87891d830e6c3734e3781d638da75cc241047208fc75a903a9d5f3ad47574eb78b7e1b9a75ac22f2a523662757c23b048640ca754c04b00923d42193c32706460c947e74e95808a3a52753c5a520f93a7e31e826b04c64ee274ec24301411a9e67886a69d2f054c0a881491e7d2b760268adc9ccb01440424e43a2be57141fd4e119c2203840748e649c23390c0728fe681b3384474e80d91c8507f60fe83489d03068475c4e5982ae052c7694e578bba2d1a72ad435285a3ad2729c24d04a60d22708c0e101b6384231cc6390c961332726caf715fe298c57e47bf82a21efa71bc0dd1d3d386e127834a839b05440e647e180a21f8270cc27b16052f9613d8be49c1b03740718e0c9c27245c0684e0f84721eba700c1a11ef91f864bd803103c20d2a3dfc15502923d1a05fc0bf0f7e1f826fac14b02b23b5a660c5bf0c6e1b8c9dc8348814311b46604007a46e001c05049bf821226fa6f6c9d9167d16be33285ae9bd31d7c3ad859d1c0d379e3ad85991c0d3796a8186b09bc31b74369815f02da155a6edc3e107ca2c8a6e5cd351ab234041a38d5b0646063450e4dc38c6e191c2654db1836a4ea26d5ce4d031e3e2a6d3ce511f1e063c7ff4337811e0cdc3734d9b9b36419411c90389b3708ec11f90309b3336646cd8241046641526cdcd99208e08dc8334d99846a090c11f904c9b2b06c4a794d919fba08d47f8454f8a9e25226c7d471016110fe29e8cfb09e610fa6c6c2cd048e0892416c82d06e1361e9cb80309af315949bd4d758a264c1a0e7c513039d23365ee8195119935c69e189c69abb50e450e4d55831a063c70c400f8566003a0d3cd45034e066c74b4d47947627bc0bb8a4c9a8b3e3c0d38ea49a772aa45ba81c5143934c665392849a5f1a4444f4d159a2a28b2696c51313ca5be268ac7910f2a34549d58a549a5703e47504d298cba09743a9848d0d0234a4455888511c24a3435b93ae9a531b0435a94f09a33102480b43df87be28e268ac30f1475344628b92e327f1343eb32847e9a0f25548cf4d05a9de1a4436a91c08f7705ac07e87ba8a6b1b8c29a47839a0a144c96793d711d623643c191e327d134161f693d711b2478cb048a2c8bcf097c2f347f3a26e43b418583e10fe533f69d091d0937301344dc4cf7851a078c1054cf182aa05640ad8ee694c300d4a37485580a611d453047bd88b6101426a8dad087621543de4ced82da15d2675c08f26a9337e39a85a8834f06740d348bf82ea0e5c90b88be99bb3b6c7c281911c6d336e8018f21030a3ed20f4c1e9045133560958fbb0336068474c4cd19d3e3f6c1598fe6979b1c6c38b87191799300e0c581871dd52b760788084948329044fb8add156929066688a4102e6300a668c17102ee29fa664ce8d1f8e062c7974cb5aa1607040dd80ef010932be0f58275004a0c6263fc88d0b512d6e1f088ba95a72b4c7248ff5032e3baa569cb5b03262b4a600c3eb1429) (q (ReplayFast.packedGroup 6 0x236487693e117590d760df81cd075a112c3c185af06ba482c8b38c732282307a2d7d271110e23c48a28bb688972b2c2258a8722ce0d720e6cc43075a1e540e6458182323bd20e6cc5d0abe31ec0e686f5126e248432a841714bd152e5f392d717e5112e2f48ab886bb30c43c18aba86b3157c2d741cd98f63174619854322ce30820dfc727039a06fc424896d0fcd06fe0e6844b037e1e541ac835c886b1dac2c0876886bb2ea461b8c231882465c8b38b2f18220fac8fe435b8dee2e1a1acc3ad03ab30dc5438c40837f1e540e6844b037e0d641d681d52416465c1ad86f527ae2364876835d182a2eb44288b3286bb4d648ff8c1a86b72edc62d8c1f167a0fac05e4359a2ce07565d38c31273a309a0dfc44b039a0eb40df84d306ba0f8c2f041bf86b6112c0e6835909a61c9c1d683c7086a1bec341860b0a961514ae4874503aa225c07981be86b3112c1ad8599039a0664393855f06b249ac37d860b0a8a51ac49185d1219e3774ac0928b0dfa31b498a8c1886b7112c0e683ad0f520d6c1e384348bc32ebc6328c5316ea1c6c182884a886b1ff462d8c5719064f5a1adc1cd06b6112a1aed04d16021974632435b8f5206641acc67d0eaa1d84393872f075a14dc436851324e21ff44428883110e248c45288e30eca16741ba8f2f20fe151c2a293d71c063de486a8bb718e60d74462835906b610d43ec88bd0bc2222c37c82410c0921b662d8c5722922bfa3fed2711106221c47193d7176e31cc5be871b0b660c14436444b8896310a23cc8db2729112e3ca8cbb0ffa07342af844b0cce0f1c61986872416459c8b284790ba22ee462e8b7f184231d463783050a261c7c65b444b8e4e15bc1d683d912463b0499885d108953c0e343966709d5112e52c8c7b18ba3084637844b1e053b068b38c328ffb07342af87fd07923b023fec1cd0abe1ff41e38ec194b231744698b7e8ffb0eb476047a98cca1d84393926b0df61a0c30587fd0a96151435889990e8a1b9c28587a907360702760cc7b18ba3b0458551418cee45028b5d19d23fd45a6341860b0d61459e3a491198cca5bda7d9c3790109272632a89329243144c9329270839b1e540e6487f87c22e9a0e6c9c9075a0f4c1ea89d7039a31045f58c3b0de60afc5d441cdabca0f4c1ea89d7075a16740e68c65149e314c5f88c5f0dea05d432a92750896413401e88e1182e1a1c242889d0a0224820e6c3d50cce27241d6855f039a1d2488c91670d0e1ac427b8fb30d6e21fa8b3cc31184e2fa499081750029446688c8c5b17de20f478f8b3309ee1a243585119950e21fa4e4c55f0f2a16be5fd89c90e4e0eb41e983d518f6275c637927511b244dc2d7875f0a3226945dc9603220e2cfa2d7c8d923c6237c4338c4318f61bd452c859d18ba144c22593c90a5a308461984170b5d2a1e8d891190ed11f9e3a285ee839b06641d6855f0e923ecc289887f0dea4f5c35b85432412237c46c80e910ce478c298852d24e2073423187e690ff21fc6188687241631cc33b87172352307c28094fc90ff21fc8978a87183e1c5c27b86652b4a31ca7d9cc5b17de1bd415f8bac9f2b4c8c4464f1fa55e4f5a781d3ff24ea2c0a381c5310d8a1c0a594c65516051ade2d38b29111a1adc35993229d83197449b4b299652169a73dd2951a4920fe41f8c668993132426641d583aa3b041e944c989261322168c6430c6a167426642c7858e0b4432841bfab7a06fa6f6cfb31cf6062c78f4c8198c626ac6404a65a1ea166a51eca6914ca28f408e8a2e93b3095ca8f443d93b252646f64405880a116c21e4ed988c608c26a2cf03030a3e525e8c8c50262042476c41a7834e2f446a24cf99ada353c0ce8cf8a2bb1dd42d151559b5207023d9c1090f65454e248941ca2931c5c2bb49f593ea35b2889c77521171674a6985a29beb318c6ecc9ab187126d60d989b49a5f4dc484546a782a21a9a283c6870a0d280607d94d08f67052c3d949ff812e444a24cc4991a5d252e0a88df48c97192c4a549a98b7626a2257c687095d24be36b892e9257492c49544ef81c213ba4c2c08f13092656396899493eb37640cf8d4e93e327d44fd8a0113fe27c438b9320a28f061c67051418e2e46a2828cde320a144c62b8881ca25b039c0749076a2572e640dc4eb58e92558a4a0cc63128232925eeceb517b94496a0481e71c2d3d4e1aa83531ea54146828914ea2270b5c8b3510da8ca30349298da909221a52882c41700420b7c16c84b4a1fb38148598e07293d43de87b80e901ce41e287bcfeb01d64052874d51b03714396a3c8cc89d8f03a406d8ec69fdb42c47e38189203d3b7e8728fed1de6062476f4feda1ca064c7f650e59e363ff40c28faca16f3f1c7978185203d42ce7468fc7030e407a845c065045a0c441a242139b0e084a70ace8f1c2a062c74c507d804e079c7f149ed93da407a65ed245197940d61ea83d305360d22700ce012045388e5e291349b2f365c8114e0d9c1a05bc1a34e0d868e4bd41a540d99c1a03626b0cd611dba40d47c44d619ac240d40c38e229ac335847774e2f9c5e3faa838c2532ad9419e1da83b916114196aab8a8c86571c841954ee3a48a3b8c5be48ff96062bdc57c8afb15fa23fc5805055ac1a148a829c1e704494146339828f0ca141366328c2918a624dc61c484b8dea212a68fd64f1a3d) (ReplayFast.packedGroup 6 0x4b5a196c8150bbe54b41c58c4518922bf46098b71065a30d21c5d52d0f2a5c1c374838a8bbf54b46d28d370dd21bfc1c58c451892304c61a8c4d0ace4b5a1c5c7191dfe177c2f592ad1bee221c97c8765071642b22f5c75918aa2dcc61b830712f1177e3ac8c15182221245b543af875e31445fd85df161642c41da8a588bbf1d64a968c6f0b62369469b86c90d9e1ba437f8c4316fe443c63c8cab0a220c1c61987130bbe22cca218c7510ea17cc34185eb08664c0a1d7d117075d23fe77f8c350ace313232bd43928762ba21d7c8150cae23fc5f68afd16e20ebc85848ff8cae23fc5b29439216123fe32b88fe92f3144465b48ffaa5a1e54b8386cf1dfe443c47f90ad075e2dbc5b5894516d9195ea968da51a6e1bfc88b86cf221e195c6098c35189a30943bfc5671089195e367910f1dfe195c4bc8bf68caf3bfc367910f0cae1dfc85646578e324a6c4e68c0f184630ac32b8b2c8eff3bfc38c910f0eaa23b447887a30efe35a487d83b116d91dfe5b5830718221dfc60c4fb397de4ab45f34cab8aca15846554f73989a3cbeb1f8c349dff15942b08c3e93f30f8451649f193f225744f84ec198ca293c1df8b748403080403a4e6b8ebe126c81289b095bb1bd4a7a49f195ba27c48584add93f2257456e4e4f86f63eca712c43914ae2c241dd8b7c95bb2b748588e039c06419c57a83c117f1380e51d8a07076e295a6f5c37b06f2363e285850901092f1e040946695bb2b74858423d847a2f1a56ec9f90ebe363c24a8adc9b1f27e43af899d04ca1ea46364d69949229145258945148d338e1328030997715849a84c6da37e437a5c3c75f23e12d6e0ff84aa93f342c45ad89f913f7319458083c1149d27e65ad89f913f6314c6338c65182e46d461449fb93f6199c3b08267062d2d6e85889f913f61d8456ed0df203e05642d290db0d5e1aa434c907f21c609042368add1a563a3256ec03304fa0654483956893f327e486f901f0b4a436c2808fed149a292c52b8a4714b227f68d8932e93f727ec4fe8bf894bf221c3b249fd93f642c462d8c4f2972220491981d1176d27ee4fd8bed17de2fec4ee8bea93f742c41dc8a59077229343cb89fb0772292c1dc83b7265e1bcc50389d714a127ee1d98b7113ba2dba4fccc4718a6319c63289dd187127c65f8977918c927064fc89fd0bea27ea3d4c6990f5126c633391ce9097212c54c497997d221145f349379f6e3c8c0c58e7e926b03cc25895ef01a124866b4818719c507f618881fc8f0b1c3c3c247f9955a1fe455948c5869a5db44274897a97e2fbc5d6811d18b1222e7908fb5031639f2436c86d1dea39440c58f8e910b090411c8233204d21b64368ee1030e3892436c191030a38fa425c84b14e52186332864f04e63bfc267850b229d212e52181791471210e26686990ca11ff6a5f87551d9e1ff438786f110862e6c5d68ba910930c1c6964843a7560d9c5f78d7517d51ff65fb8c59176a2d6c61f47e79ef25a847e347a98d461942306c0f91b1d003600692f7230117a6341860d0bd517867b985e10346066c7da45e19e72067c7b245af895e501c27a458188ba118c86044f58d0e13d22b8c0e701c239aa2a5c54b1fd2038c727454b81ce0384734447982d25baa22dc02108ce116c6f5444b8e1e1bc49f0836727210e1e5d3836716d90e0e32388ae835b1e54af281ad0b3a38120e6c04d00a613b20d6c795039a06b42b887270ade0e0c28c8923109206fc1ec43838f2616740e687610e4e0dd41c181ad0ae215bc3a286af0d361a94a81838710861e6c0df83d912460c3c729854515ba1bec66a898f13e10fbe2899256870f1d848984383839a1d840d685710e4e15bc1ba950307060f6417e81bf15ba013c0dc43838ae21c9c2b78923061e394c2a38add03710d7634296de839b1e4c3ca81cc86b3152c5f741cd835a15c42b783ad06b20f5417d8291037e01d44e08979126a46244d841bf85fa0bfc04241ad8f261e540d681cd037e157c1ae8c390e4e14644918abd188229245b781c508f216a21aec1ad037e310c55e8beb188223a452441ad8f2a06b20eac3ed07de2c7a0d6c1ad039a06fc1d68c6718ca2b0c37a81d5182e5c5432d8c290ece23648769145175d07560df81ad1586319463381cd0a321c9c1d6855f092a07545f889232bde2dd41ec8a4f166a583c08c83ef0d0631848e388ed11d6219c3d0838724ea105c2e88c5e83ab0f9c8818171149d06b60ea81cd0a3206fc39383ad0abe0d740d697150706112c37a93d711c61e8c2d481c5148a4c54523444b92461d7c5be85a303ae0dd493b886114ad0e0e22593d711c22364471885b21da0e0c3d18be926962f9a225cbf91862307c27c85a7070622320d6c1d5037e07341ae85190e4e0eb424a9167035a248caf783d92c1e1a0c22593d711b243b49ec91ff1671112e0e687270a32248c3af8375037e075c5be92770b02295a0d6c3ad0abe06b49eb88d911c60e0c3d185a9038a28ea0d6c3ad17f230c493b8a5707aa06b4b788b3c86bb0eb42af8acb27ae238c3d1835d15725c5487d8aba86bb4f5c46c90ed0abe199478f91ff09ee45a456341d58e4e073428c835912462dfc0df8acd0ebe075c1ba8a59038a16020e6c1cd06ba1e5461b83ad18820754611920b22ce30f48b58c1086bb1e540df81cd06ba0eb45608c5b27ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc5b7476d91b2478c46f87530a2e487a374c1192e851b1e92e918f095d07460e885b58f2637d21c5c51707164a3229ac76711b2478c0ba85850b0618c4362876c83a30744527438b910e5caa0e8c1d118cd0d36212803083a30d640e8834d07c60c3cb0e838b1e52319459a8b011872197433f8adc88173a343ba8e7886b719fc4ed434d86b207441a683d908160d6c02bd6650f560fccaf7951500ae25521adc34d03a20d6c6328ec10b69102e1a681d107b25aac0e8834d06b629e4760840b195a2d5433f8a6c88170d340e8835b1d82102a1adc3d91d825aac1c5853506b643ac4c6453587b25aac76096310d8e23ac3d088bf284231921a6c34d0dd2074476085350b6a319229ac66704ce0fcc34482fb252614d498645b5988e1c6454588d90ed64e5430e8b90869b1ba40e88ec1069a102c6568b5519661c6433f85b488172c4458988d8869b199c13387612cca0fcc17d96032c42488c4c9809924a6102c15387970ba20d32589ca8b188d1ba60e88ec107162bb418a835b8d8e23ac3d08c6506b61da2363cb450d8e466a18ac7612cca1eac1f99603062a1ba2588d3ed272a2e12576d1db0dc24b1a545c71921da1df433f8b4f0a2e4c8a53ccb19162e2c4c3178aec94db1c643be85b511d632cc3d09420917f2c649ca8aec8df30fcc30446e98942127c02b80308d8f0f6c304462f8dee4cba304d50b130516d68c98a7883a30d640e8456382ea22fc31591a088f71d642da42818cca4a0431784ae83a32fc423d8cad19861c64651931317b60f8418581d10ebe2a2ca2487f30d8e57645aa88010dd21bf437c8689172632fc2dc80750c26275c0f78b192ea2097c88e867d22020a045a48c91190a0bb4304447b98ce0ee45368563128211ec7ac86f5193e2f0c65089d70cee2c4223dc941011e0e2c1dc926b0c161c9410a8751107e0d945d7830b08f62f7a2b1c38b077220fc1ad82bf16ba158a7acc2bf175d2c46ba88b1086b71bd41ad4c9f8dea1bcc64f4f47811a163a263c3d3119912d605a914f1692131425a8665012a131a677c66705f6098c67782a68cdb09b43364f3f89621ea2536ca6d0ae53ca676083e313f522f6390830b11793a168098fbf030e3a12784c30f0691325664a8d669c9324546ad4e1f931e1dd44664cdd8db2528a5c8d19317212a2e63283b917e129b63c98a4f0f2a2a2c5368d31194e16748598fed216e0a540b48d2695ab2b548434a8b949e329c7f08a6d1a622a2c3ca8f08980733746018e49030a387a545c58f234a24bc5454f098b460234370892f0d3612543af915912e23c241ea933911993c261438f6911993bfe1e983d5062207fc1a44a6d9a623bfc3ca8a6d0f2a167485b8e071c0a262a545d1a515153bfe527875f0e8a3b4c4c58ca71a622a2c3af87451da6262c3ca873d0e9234c42d191670cca21b425e86b10d12565c79481b8875f00842dc83ae9def165cb0a4ed38dc21b547694a8b931e2a2c2c84ed5ad862332769c6e3159d3b3606e9038973f2e7c8344e6d9f4e3c540c58e70971b39b4784818b1f412a2e3af863b0c861254b2641a983522a2c8024b6796ce05dc5c64ec592961efc77843c5806a4d741e24dc38042105c6e14eb19eaa0cdc1514e9d983e316c9568c4e8417093c1054e9b8dc64cd41a54e67989e2fb41d98b709cb709441094e198d9a1b543a84609a23212bc304925c973f2e7c81e8e191ce1185630b8615010936966118561184932de80d819f21792f3665b8bcd2b9535a631d86430d6132de34384f12b96182c77b4cab81fa452a63ec04b008a3b120d4ca8b035131be236846921b931560a781551da9308637d8796983301240228eb0981f37a42624c099812067c63e4c099f6e069474d4a8b95163b4c79d4be39d2e57220bfc63d0c8a1ac2082c10502fe5a42545c19f03363d9a544c75f0936402c4d8412f86aa04ba53fc0e901ce41d253ac981068d29b65448a8b14ea29fc4ee8a6c979b11d42764ab58466416253cc9db190907466598cad18122f6c0ba81d08a2b14546058ab507da2e722b3c5670ac229e2538cbcd14e12f2e0a78bca979b15945354b4981f22d248774bcb82b63cfa5a6c15702963d6206dc0db207e2f8c8354b4b9ed236a25a4d33928e106a67c781a91e95086607482188d971b2c3698750897f12fc8a747438e861cec3734b4788c2434206dc0db1cce09fc81740db84fa09e472d40bf81b602fa594c15b1d3927c60a68f4692f325e42b38561169925e65a58565169106865e68780801f4084840909520c63b347bd81a1001d2576a989516912757dc13a81eb0689105623b84710829212632e8b288ffb19446f195f68dff1df48ff867d0cfe2d1a2f5c24920a5177e31e82e4875f317c61c841f182d0c76702831c87171c6438d8bca863b0c744f883598f2a37d2195c50101a10c764f8831d0cde224c1958c35189a159c86f432b8cde224c77f90de863b27c418e895d2a5a0cac6228c49186a304c1ac92d6865727c418e895d2a5a1e543318eff19d640648568df7065606247e1432b94a228b450e8a4d065629121acc567065b1e54626431d93e20ebca96832d17de2fb45fd8bf30eae145c38c8beb0ac21be41ac90ad0cde1de4449808f17ee2d94696831d260d0cb6196866f0ef2224c04787fc865b54b41968c5118de31746108c430ac2) (ReplayFast.packedGroup 6 0x3dcc27a835b03a214d67b783d306fe15cc47f8a6d21064e5429a8cbe8bfb15942bbc6f115a113d600a83e58d220fdc133970e86b71e4c00ac01503a213d447f835b186a31446228c4d16e2144c37e81190e1e4c8c917435b802a074427a857711fe1294269835b0e320f9449e8b7316f624e45b7851710361bbc991888d19be4aca1f2c1d106b61c6400a8577094a134c1f285172646218c44688c7113223fc61f8997133616a430885a687cb07441ad87190eaa15dc28084a5002a0f9427a879709a62bfc4d189a718b20eec2b286f10bfa15cc61b8dc72152144444c911f10d622444688cde8bfb1c642488663079e343c599867f0efa17f4476457783a2005427a8577182631145b884890c67313437888ff16ba30d22bbc1d1002a0f9427a8797297e198c3ad86870aed184637887348aef1c642b988ff0b3637e4b5f8e890aee145c991888d0b52061c7e1457795fe027c60a44f58d0e0f9400a81d1093613d42bb86630ae623fc3af8dfd0ca225c41e790af0b0f50e432b8b64894f447c47643e58aee029c3ad835b0d0e00540e884a709221f148cf861107ca12440538687233e1d6c3e287190c66161c053875b0f8a1244343919f0e3218cc28b932310c62222319cb3517dd184687580a70b2e39aa253c57706b600540e886110c66129c6098bed188a31345b88489060e0ec40ba870f22525cb46b844a78e32129c0658695244612141ed87812612225a253c4a716e6161e5b28b131635129e2538b33164a0ec42c344a78e3219fc2538be713b62fba319c577014e126c5c384f504d22a22308c0a70eb6199c3438aed04ce58841e591650c22121431989a1062d18ce41e863316e65cf458d46338aca1bc443286250cfe2ccc5958b1f060a18ca432c6f10efa58644768bad11362b4241ecc592e7a2cea3f4c193215d1ae643388988aef00543cb43e5989a0f945b844278a021a1c13391c11b860a54bb443e58e1e2c521add4bf002b0744760835b07ca109c2bb86b917da31145b887951dc605d400a8c4e8d731e5435c8ae916e62d945be87e9110e225235cce251ef64e5437b88df265e17f64338899186d15de21386650922343c3ca8577188a2dc45e18c4e8aef1c6433284911a1e1e5471285fd15d22df42bb8b1a8bfb1c642b18c5b0a2e4c8c43188808ac71c649ca86f711b24cbc87692631665109e332850121d612443af8b97095e587c06385b90e02109c980861303b238d489243e586b63b040e8879507ca20f42b18c4516e22fb46278e6702ea005600a90f88ac717f45b98b6516fa0ee42b186b9265d17f67b785fc907b140434384910f2a47040108dc3082e3ca4055859d1ea10f96280968715da12bc21983e5186a2cc45f6883d0f2a313a1f2c71916aa44ec437887110ca23b444c878116360f945b245778cfe15da52fc56116dd222644c8b54910322646204535a63622621adcec106b61e544408f6715d6167c6278c4516e2304c57e83d90dee47f432d809f07b614d473b95fb17d922063ca8f67189e31145b88c1317061bdc32d92bb232614d433f8bed2c422cc21adc79506b51e761f58bac8b0f161c52f8b248b0f1c6433f912713b62f9a1adcec11ece0d6c7128bdb1f3e38942c38e9d17f22c244448881060e1e722c3c7190dee3934997865d17de161c9e04f9f9c4a0f642cf8fbf1f3e2dcc5318b6a9f7f167c60f8e9d1612027c4438e770eca0f6cafd4f9f8e321bdc726932f0cba30549e0809f07b657ec73b435b9d823d9c1ad8f9f1f433dbc5b283b916f93e7e5ed85fd8bfa3dee62d8bf914bf0c1c2b145fd8e324e5437b88d9265e43b45f78781166a0f6c065922286b73d9cb1085fd14be0efc5b98b6b06b62c6a2fecf670bfa2f6e5b98b6b14c62df22fed6211ece17f252fce9d1722297a2fec5fd18b6307c1ad8b3c8bfb2f0c2fe8bda962b2fb42538b3095d72bac58a4f678f2a58c25aacb5517d53b063ca8ec09eb341b4766905889eb013402984f49e53031cad44ec196fe074463d8c511c634e5446f88671132310a5c9cb9318f5330e28b8513186932fe5b78c3f06ce2ea2659d06f1fd606247cf4cad9fd23e740c38e68994736a40dc4c9fac8206240ca8e30992306ec89f8e1e991f1a1c6d4928127c5267e2d9867b133d321647b88ec988f2dcc5d6836718b1184638c861097871bdc9ca932f17852f7e34392810d8e47046d44bdb97b647445994bdba84e2c8a5e1c8d921da2efe5d591d116612e4e1df8b7e97232cf41f58bb695d70efc1e08aea97070efc5b84af78cb62bda2fec8eb0f4217f49f68b828bfb17f460a4b0fa84250049f68b0e950f31ec317cc4f1b6630c21c5c62f18662dfc1c58c508c5f2a1c5b6862f18492e3e34796a6970b0094b174b15971e0eec58a4b5d82320fba58ccbad163230da400c25f050620048f19137221111ee9d58ba88187122406183b508f52d5659784a716dd2d3e431969c968b0ed457f4b3596e6129c5994b1982f2316258bcc8f02f22efa3cec25f0f392c465888c1c8c231c3c38d8bce88f71ad423d44458d1a111430796a684430884308964496270f940ba893e962343c46084add82c2528a35dc7190e3a31d22c3c3e1175911ee36086bb0d8611ec2c34a8b976e228c63948518dd6214253cd1d910165002374c3070dd129b68148c76917f0afc5d547ab8dea)) (q (ReplayFast.packedGroup 6 0x276a353d3d323060b820a9c6a719e2054a4b5c96512d627dc018491392263fea53cc159179523467fd88d11f5509d606882751a65297e5f48c2f27562e9a0a9cfef02a6055c77849db88c611ac86645418a8259124d3c46508da431a4d1c03500723c9a022c047008a3a4a4d0c3fd03810d362c3834c93373fd47d381851e2915063078540932f565ca304947917622ce1dd88b2927b18cc2d290ae869b0ff4446409b855201dc7a6809b04ca0d3401d49399e2e3fe2489cf191f5523e62348e0e91a72e246ad48d1830e39d215bc2b71d5522464408890917f0634772456b8ad6392c0c481951c7115ae7398fa9030e15aa45dcb7f16da2dcc5ac8b6f0e3644ba459caef16162bfc45d8afa83c3078483e471798c2319c6148c5318721c5c8d885132df120f6053883c912b09248c248919e2e15aa446c43d1cd922261328964910322040c481931db922067c4818d1ddd21e600a87912bca21e243fc23323ed21e600a835d1f421e4c1bf83d30e56167409b8f1b210a3b3c08c8cbe90d73afc7ac8f60880f101c631486597ee0d9c5cd4845983a0d9c5d247af88d21eba1c3c387185d04de0948127283604da41ec2670ce23a5c7a68650903742bc29e8f628f574124759476d9f5e3c740c58e78817303dc05c84c48dff062c78d46e9a27e059404e81c08d73556c8194327919a0c9c76f8da9096e0a7a34fc07b15c101de33980768c6731b4317c7751ffd15ae80987751ff114d65e395c689eb01a4b68448d83163caa196d66122fd0c2638e869e83434c8c63f401583a20c240d080150f26313200ac015061230945b881a10e5e0cb44968632865b0c2479741a186120684196830918a200546128b710e5e4764476889b11fe15dc5d54415993a05e45eb430986121e440d04309891a074418481a1082a2dfc5bd867d23b2159447688eb108a219c8d78b6b27f22dcc2cb911b16de15cc28786ef29565a747e1447b987e11ec5f5441583a20c240d084150e5e15942b984f51bfe37ec29a93f911a6221ca7b8c428a6b15943898c5d186e4a6c28884a689eb159439784f50b2e0e2c88d856b297e0dfc2878cbf17521d5494d8daf190913d62b2872f297e4a6c42288ed0d72304220ac30903a2123463c8415187d12363ca81a0882b13d494d438b824e148488d430983a200541848c270a2e1d5c1c58c2f0aca2db43788c231132046443183ef0c5a23e45d34309802a0e2c184892d07e32fa46178c2302f22e9a1c5c3090f1e0682184c01503a22db40cc8c330e321d546d28c230a221bf444c838b23ae218c433886b086643b4448877d0f020d6c2d486fb0c4a19fc0e48c2f116623e4374830907e1068629a8b710a6a2df40e8862f0a6a12345bc871d086e06845b98a5f1a21068629a81a1002a074449683d316ca0ee48538d63128e115c22a90e7215e01f4040841503ba1aee85585a51ffd1236317853503421aec5b9848d0e521a2c3c98b7b25ca2dba35dc92d290e2d945ac83db2b0a2dba317c01516da14d600a8535184a074431786bb0c67311424686328d7714d431781a1125a3dca317c793034114d629a81d10c5e068435d83d31ede1e4c63b8bb706fe0d9c84346bb925a316c9fc888310e2226c3c98c770de21ec4a3192032bbe31ca29ac1a103a21aec3c985348d7718bc0e881a1272a237c433889911b2478c9fc892d186d18be00a8c31002a07449ca88df10ce226461141a183422dc40d0862f16f91a5612188788c5f068400a81d116fe2db494d88ed11d623c443387a10f464cfc5bb862f16f61bac2b28a7916de16a40c98bfe8c5f17445b787ab21fd18462468d7089eb4efc44c43f389f248920d0c1a1002a52fc1f98c25189e31345c18a7887e70684a5f801503a20fcc6188c7725361bc42b288ed11362b445db43f38dee4e5446f88d9113643b494d8c2f0aca2b445d3438b91324ecc89d435ba3fe4a6c61641a183423dbc1ad8c51189e2fb437b88be86b700540d081d106b60e2c618929b11da219c440438b8e324e5446c90ed25361e0443f8be886b707447188c7a834306841f9826d002a0d6c18a96b286b70d6c27a8c45189e2e0c1c544f589ea30c46d98c5a89eb1bdc9ca932f11b2564c613435b89ea31720d0c35b034231446278c4b19064e5227acb93071631ea0d0c01503a21aec0d084f5272a238446c88a521da1bfc6198bb9167e13a463a41a18c22068447587a1272a30c45458b3c8c2331ec308939486b70d6c1e98f6f0ac70ff421e90a086b70d6c2b1461191be236443390ed11324fbc621456398a2313ca0f8bbe89eb2e4463d435b802a30841ad84f50ac62e4c1df862e8ac700541c58a8689eb31742b18c5a86b7014c30586830e4a16ec4c683d90cce45947a3849f0d9e487492c96130ea1005600a879109ea2dc400a835b09ea206c1ec8e2516f62df45ac861128021c4c375869516ca1b5c185876d258e2dca40dc75d16f62df45ac87130dd61a5436c86d510362d941dc830b28021db446c8b73226e126c88396031635206e1fb892d1a0a4d345b98aaf16d51a565ac94ef2db62d9458d83b9220e481ca0046578a2e244a27ac4f506b60dfc1ec8e250cae31346278bab0ea64e5438a830506ce237c6d094c71869195e27a8e2507b20d6c0e885350c2300541fb892d29de521c85886d517be167a27ac35b09ea) (q (ReplayFast.packedGroup 6 0x3c6c07a8e54826b14dc0cc87972bd207743979085028e04e411f81351ec104c60cc81b103660ff47b08ebf055e042406e8b8b0f821f54098838f029a42b489e908480ef0f4c7d08fad10f2005429b8f7d1dbe3ff489f80e71ec21ecc3ec8813037206ec6d483fd04ee0abc16d8ab505e9015e8428fa3031e39ba02ac699169100ee631957716e900b600a805521ea22bc03b803b00ae1dd47a6802d1c3e13d44c68226805b190c31d9589005a04a45e38d68805b44fca0d81b90376155423a9357026e1b4c396929708a21944014802d05b25504068409b8136078472241338b4a3fd204dc189032a38ca03bc015222600ecad08879002a01dc02a898d16aa22bc1c190f5093e51d43258997126257344624077802a015445784a103e635a202ac59b0077015435486970cca21e400a807709ea54cc654815321161e543ba9589055a00ec09d81af0362026c0998b13044f161c3b6403b80aa01dc27a95331952054c00a908b0f2a1dd4156803b0aaa1794a939745005e5bd4ae6413385ce089a01dd58929121aa443c80150aaa00eca9192f723025bd494081b3026500ee2aa86650996497401d84971e9a4a5c39686070aae259c1098ec88267186c099842505460d32113c4cb0a4e3d3417b415380aa01dc654953309ea005434b866528f213046af908b02721d6c3ca877110a6378c262947304ca054c4b2946880ef01dc114913f044d08a61078014844f01dc00a908b192201dc00a887900aa422c3ba87950ee21aa46e1875b1c3e5a34396941b0ad617cc1ed8555151610cc6529313118632820f0c18f1f0101de02a86970cca005425b80770496589c845875b0ca2414c16a82d7037901de25b80550d521a5c3328879002a015c3ad87950eea1dc403b804f027604e489f837f1d6a22446e586511bc607844a08227127a486c2c341e1a92a26540f042278f2a0dfc6e5875b10f225041fe89f7037a0c9c76741e19726525499c866b2ce901de02b84b700aa1a5c03b921b194501de02b87750eb612dc02a86970cca21e403b415399ee176430d4077837206ec6d4893907f9015e845801480ab01dc654953300aa446400a94d302a6078427b850b096256f44be96992902559c845875b0f52079ca998051044a266402b41e18cca1ac434486830455054ea99866501ea12f435886890d061674113877503c101de03b801502a644fc107ce1f2115054e03b8055002a422c3ad87711c3e506c0938129005601fcab3968d0e5a08a203bc665097a1ac4341868902fe0054a698055223221e42ce877523320ea44cb405590f2005402a804f027244fc03b9533195206bc0d88d8f1abe0b84889817f074e2f8c17b407780aa44fc027866500ee1a244cc86b1097a387c2634077802a040400a94d300aa44fcb3191190cca21e429b879706fe1d6c3ba87711c3e12f4260959702fe1ac49648675037a265c1ed83a906061b643728077271207948d3884680ef38dc440837f1b32054c4d3820f00ee0eec45d420f9102244c35d87ae80ef0dfc0a98c190e2d015688c8665002a01dc34486b109ee142c25e84b100aa56f4b4c94812ace4d8c02bc68910f20054a69810103861e5c665921b1282161c5c68c47197e0e1c909927080ab0054845866500ee1a243588509096212e425e82af002a598c88c84a50eea1dc470f921b00ae049c09495452836161c016802b00fe051c6cc8f9911a21144a488b731d522f8496d805480ef0054b3191190cca21e416886990a1612f425c850900ee54ccade969929020774ad6855515d64a1c6f0879908a254f43cb8ccb005e083cb2e949110f207041ed8847917622cc56a4077802a534c03b42f78b0e223203bc01500ee04063ca908a80ef0b4428484b9097a0054b319119094a21e429b81990f2e1dd43b892c91c3e049c0949545283600b40158025020201fc0a38d9908a25244add80771d522f840db80d907b6251c7cc88d100aa2dcc3cf82f7246a1f444a8956f05663d3a168c0152cc6446443c817f117e211c33286b12232252c8c0855505a205b43ca8bbe908f32a4a3c9597250e146c0e08ccb0db20ea41fe42d18f2e211c16848bf8cca1ac488c801529a606e4acb88bf1c3e0b4245fc127170a04a238bc717117e2cd445f92350b4a062401c8fb8977f1994358894b0d062efa15bc2b1056d2efeb758c968f33446425887992b752e4e3b089399272581a5c8d05720d20acc75e4b8385c2264c6d440559fee01548004b7388da119485246bb8d7642ba59ac5a503123e6a49cd557053d22fe59a88bf127248d25aad4d311ad2cd67f28ee9006a48d202acfd71f9e0154723496b88ba118c861494b8cca35a426547bf92961efa4afc28f054219421a6c95f0699111e22380c71a6609944b54b1b9d963de4830907f1d9a424a58acca92a6613d409c8d5f19912c4e1d28d1912bd2bae36486cf0aad1bfe73b86ff1f592b868428f11031a3e8a43ec87d20c52b46637846b21c12abe79c8e991f3a3b347cb4a17963e44e459d46a784c61a9c15349d58e1e285a09ac35502690df609c837c93a7400c0c38e7c8f5f318c4d589d313aa1eba2a4c54924bd2a2e49e89f7150f3e3c0c78e5093ef24f42d289db83123f123dfc7bf1d8a053c76849a793b6269c86c8467218924e601a80391dd922fe45f8f7e9103220449c49db88d2) (ReplayFast.packedGroup 6 0x191c31b84cb0b7237046bb8a5b143e07c45044159aa6a2442055c7c90fa901be0ac85fb1ac900762ba80ab003a1b8c2dc85bf0e9a540c32f83450ade3d54037465f815616f600a81d68aeb00740d68d31015515be0559479003902ae2b787b30ade02ac14d87fc8adf00743ed8169015611f40d6857481f71dd41b940ab803a16f40d687fd003a16f40d687db0f6605a4094856f01f6008420b86e30c6e16fc3a68345003601ec9dc80a70156168a2dec5bd0f6616f401084170c8e18dc265915d0d7116f63ed80fb003a1b5437086e30d9a2b3c2de874d0ffa008420b86e30c6e16fca0d859d0cbe0d1405393b88b7b00743ed86370c7e03ec358816901ee0a54693415b9da6167a07dc749003b056c00e9699003a1b5436685bd0ea2520407d94168b7b007401084170c8e18dc3a581d7002a16f426588008bef1b8c2dc85bf0bed200670287ff8dc616e42df85a30bef029c3ba8bc08b7b0074689815a803b007437086b90f661dd4046401d82b61ffc70c86a90daa1b846b585bd03a2154c2ab9357003a031c2fb45bd8daa1b842de801d2c2e02442a985f726ad16f66b586d50c7e191c37085bb0b7a155ca5284eb2a6a51940d38ad88fff1b8c36686e10daa2b3c3ff96ad1002056c36a86e11ad620a475d81d09053192437183a90d9a1b8436a8acf14823532400d4c902b51ffe0ad94c90ffb2e846b347af8c7e18dca4080fd01f637120adc15b0fb6008420b86d50c8e1b8437186370d9a2b3c3fe8e1903ae005455880a30996166c3d747fd8dc61b3437086d5159e056c3ed8021082e191c31b948126ea166c66447ef936a1e320adc7db0dc616e42df80f5290238640eb801515620d240ad83468fb71b5437086e30d9a2b3c3e096bb19290a6eb5b80a72d61056e14d820c82b3056c0ac8d588fab35940a78d208f83392448a8d35031a34023d9cb8911a633340c78d348d731ae46b347af9a9233840c58d168f5700540e94799876a2002374c6e91f611db614f87fc8e5b55ec63144bd81f212f47504717897205fa374ce41032a3e42369d6ff0dc616e42df8349053601bea99820c80db01bc03688528d73451c6a446a78d4e35640a68d208d4f052c0ab8d228cd7019475c82248c9700ac091460784d60c022f2c17302e22fba1c7c7d7071d173656488211579161e2238aac89bb1374617404b8096011c7868eaf0b4a3db22b5c66122d9149e30d817e8a17023c66e448d9d1212347e14447888e0d541a98e271e66061c79e4447888e0d5c72f8fd9030e3e4a263cc9f1f31026e04d93dc897f2aa456483671559111e7a18e29030e3cda1bec5cd24b9065eaca8ccd1ab6065c68041a386fa068c77e8f40803f009c00f802504d220a2213c175158110960ba8ab688431a6c6aa43cf8ac22f3a0d1c1a3033e3cd21becff51ebe066c7d3434d88ca5212016c02d20310bde125905285eb12fc87742d594f22d344f88fee844f089c55b42b791a236ac0ca81891c75089e0ba8ade841f0adc3d541e193aa52fa0dfc0d10371054e4228b6a820331dc5be8367176d0256a9586a6805b061c7444015805a0254af1801510f200b404a810104a60df41bf834d02a6263a09ac74d20e10406080837e812b025401681e1037e2d846644095805a078407d8015012a04e40ee4095802a00b40df81e12a061aac43c8aeb280603ec35286af0d3607746f08797012a0bd409a41e1837e42cc0df802d10f20d3489f90b6837f005401681bf01f6540ca9984f51952021409c887921161dd40f0869b0d5e1a945b08de10aaa083c16a81c1044e108422382f683c319b4a5b81e085ab0ff417d8226841f01dc2de85bb121617dc22841bf884a0054107802d10f200541a6804f02720f3c0de82d51b52494c0df8443095d0f3e01684250d4a1a6c1e7876100ee1b3476996bb1b9501de07b8076879f109401686a50d3621e400a83fd05f60f3c5aa95171b9616743ad8de2869b448c0dd834d0371109600a8879005a44fc89181bb0372506c2aa86a50d3649341fe81370daa321c69982672cc204a21c1cc1716ea2c043f78c5e869b0b546d49253084e0ff2193c2fb014e321a17bd5e70842321a17ac6b90f350b563ff9596826b1d6c07b9649014e3a8203bc0b92c9900b601680771992562485940958ef245ec575407780ee00b443c801505aa198c07a81dd027251e457587790aaa059427a87950eb602540e0915512160a3c22381352b2e1a245c1960319ea21ea04ac66301ea077409c947915d61de42aa8ca903660bd4644839d191e51cc01480951352114217ac7950cc61d6c1e783fd014e0a3c34493bb2c0604d443d964d09261f6a16ac02d216e44fc03b82d50f2a1d6c0168879037206ec6d492531912029c14783fd0d1251c4a0d8c6d12810b9e094812700f254e216ac0770cc600b400a87790d9204dc76f42d19e023d4c7ad422984ce5cc203bc22900ee00b443c80150f2e054c1688b152bd254cc43c8797005a00540d6872703322bac2ab87510dca182c986961d045606cc58d42d190f21e5c00a802d02a642da156c0f913cd08a603b802d10f200543cb81531dbe2c54016801510f21e5c0a98edf09ea1c9c87281e18aae2bac372896882a71c9c09b41358d32559ca388d2a82632abc7d1407787a63e840168879002a14dc8368fad00ee04c484f86e9026a)))) (q (q (ReplayFast.packedGroup 6 0x741b980a7000e008420b85b90c6e16fc01c80512d6220043ba801b2b3e4ee4108806f045e0c6c3d989070011014600e8c928073001c00c86d50dc215cc52e84731732157200ec00700320aac003837305d6006407d86a91b8616e440086d5014e16fc3e3838d004200e43708d6b18c626ac00e85f710aa1ddc2a981d12c2e36746f88dfd1b0602aca9a88f8803b16fc2dc87c70706293a00dc6490c6e0aa40284009804200e47058db9014237f2003c00700120dcc05393350c921b8caf183490eea0ea40eb80150035002600385b9003a0dcc053800900c2056466981f904fa1b8c0538062801318dc053863f2d620022031c159069616f4232401d800e006436a863f003a332c3f781d680c307c4003401d8c7e18dc14d800983e21ac2003c0070012018400e819700c6029c99a8e9b00ce204400c85b90b7628945138a29140609342fa827e80cf029c74d9335003216e42dd86af026a35ac3968a91080d018e00380090d5e1ff200ec007003a00243ba815b00c3006401084170daa18fc32386e10b7649bc35682551ad6370c23a8c6313563284640855309d64e1464d84371919007600386af014e1ff4004c0070b7216fca1f80090d561b8c1a580190042105c2dd801d2d6236a43e0968300c220445128a27145223f42fa808880c31f0432486e307520064129956d1aba018200ec0070b7216fca1f80090dc60d2c053801d10220cf43e08009800e03dc2dc85bf287e006436a86e3052a1dd43cb83d907aa0d249e5965a800f008401c86490b7218dc1e280fb08b60aa40cb880102b208dc66981f904fa2c0c004846700ce170c6678d0305f2054440680072ad1002613e80211b0a3474674943d047200240a88a61083a018a232c5b9160600642dd8a03141e28342fa943c88b70f1431f863705361ac21e2c6e10b7216fc1e287c7014e02321e2c0fb0c921b8c31b82a506960ea43e08d5d1ba10e3600c93c48113374c6b78dbd1b0a34746a880890f9208ec1e2433d803216e42dd8a2b145228945138a190a720bec509427f9b0a09fc674415b8042105c32486e307b227cc729815b19810bae05380190b7216ec17385f702ce387403e8d268557120452e41f1803207c211bc6490c6e0a9401084170b720aaa0acc6e30b7216fc0ac821080c3356c19e806083e332a4a99885282b7094c00c86d50dc21b8c36d86cd28a650cc4b041598cbe0d1a030c0211ab637246858d3d19e614ac0304157835e4ea208fc0192b39007600c837e80371b8c1a580191022286c5108a1902f228a200cc01d003601a4942801881470edc175401d80361564029804f003a056200dc019014656f400d40a38146362c00d40a38032517c00d40518146374200dc11f0032540c00d811f00321d3400e86490dc616e431b85bf28f2075ca9982a9041a0d140f8941b00a1047e3ea87950032047c70c801b003a008420b86470dc618dc0ab84cb1a2615d20abc6cd02b5028e01085b90145047e3d780188147382c6728bfd1b05014600d8019003a192437189b5074617ea00dc01900a256f400d40518036014400c863f0c6e3792028c7490037006436a86cd003603f402894810ea1014600c801b0f7654cc051401b80a21b54366801b0ea2578c00c40518c6e006c021c63f0d61006e01084170fb6006c00c874b00a2344c02140518da6010e6e187fe80371d2c00c955701f656240108417206600742e2856e8033006c357801b0d721b8c4148847068a4cd413b85b90b7e50fc00e811f0e92055c028823700a6116c021804f009a1ef4010803900321a9c68f91f8849b00846bb85c31ba5055e00d86b90dc620a44238345023e11940b4824d128616e42df943f108a1d2400e8021082e0e343238637099e359c7048db51bde33846a48157048612a448484ee908f1194a0d811e908b047c23286b9003620a44224237908e090c11b8d88908f36f411a8d92908b05a437185b90b7e506c1a2943f049a4cd44a180a70ffb370c2d1456f804216e45128a21083e287a232c6b9003620a400e8cb10add006e414811f0042105c37184650ffa40cc816847d01f21ae44228347068a05a400d48458b7216fc4228847163a0842423c7fd0042105c232902d108a047c0b4903301f220a431b86d50c921b6c1529046908b1ff46b387fd023e008420b85b90b7e211410882770d721b343a48bdd003a1f2401080390b72241c5288a49083a55aa422c01d10521ae4546427d84f209f4667482981f638123edd03308c91f5600e8021082e40cc3ed47c982a2055c68446b98e9a047e08f8d8b0f910aae6a9938b288a2c0a08fc2ab023e00743a5959f004216e46c088451c110aae35c811f2b3e16e414d87d505561d2c3578cd303f2192437183a90f2a380a3eac29b02ce0cec3ba92e90fa91ae635c811f2b3e007401084170b721d2c9c58a508d731d2c08f959f003a00842dc86b92b3220a4422c5c314a120a66bf85a51af5119600e87da83f300842dc8cd71aee2f946e9411f8ffa1f243578d670ffa1d2c044801d004237e468b8d4908ca14ac0fc890f023d20060448d5701c633323fec79506e51f6e01085b92b051f563248637150a5ae23e4cd6b0d730074527465f8042105c31b85bf049e4ee22fdc6490dc618dc1a582a51ab915d61a390648adf20443718347143907c61558021082e) (ReplayFast.packedGroup 6 0x26bc52b49b187ee521c34896df125a1abc0e8859f1df235cc6548c6c935f0fdc99d8691290e5b7c4968c8f0d8e167c4d78e8c845b08b4115802b084526be60f809f161126a68c784b922a5014e029823708ad269e37e9672925f3e844978a5693331a142ae47db8cce1d7c00387da925f3e8449786488eef54bc5f946499f422872054c497004a230c05487768aaf4ea43248556932b0dfc7f9498b98d62ddc1b38bb08b13296452685891475259e7b1819b1ffd25861e49424917f069c9d488be92bf3e3c7d78193032a3b8471f93a9087e069a3b3d35f281a1cac22f40b9817215349bb42c5858a1d9a4aec45f0a8e36da4a8c46923e906b68be81ad194d253625c859a928f0cd418b494382ce27424a0c14b28b924f604884b30ab214ba123d68b048d076e0af81da847b08f462e49398052103c7a84935a4a60fec6d44931837606e4acb82d905be0f12491d5d5124524be1d98a3a9247151c18b49158cce001a489c5a5212120e65628acb15762b044e48abc8c63005450e439987c21c6c3b288872bc218c43148839073124460ba955092171c6c9e04909802a2962483c7c70691234651b8a9b14f6299c4518a92902f205c52b457d835a500a123d21d0b1d02e622f923a80ef091c468406d80ee02e4036447d88fa15f2482c04f251d24067288e3f033e39fa47ec45f0289081e103807491f31c9c2f248f5802a293a42ec5130341207699e881d01a91fceaec87f310b9086644387a310ea55442d485a7043247ca469c1b118d9234603289ea826f04dc53e87131531231600a8a1488a7521ca2b8452905320a459748c384d2338a0cececb203e06747e348bf9dea3a440ce8ee08027037c26a8012917706e40dd83f901a122ce37594e8913f197457b4679957a19e45604891919a27ba14dca59149a0a6c524487b8d0e3be235ed3310d7921e621b8d1090c3023c54745338a6631c242ac66706e5214e76783b31735211e4ad889f0061211633f80089087197432d8b0c90532c9458f81791675207ea8d83468fff2c8c5938b528cf32b1c3ff8abb157e19e49239270807b05dc37a830707661d9c01e88d90c624f3a40ec099067920465888be6884b05cc212480187a606ac1ea47ff958e2ab410b8aa28ffb291c52588a314a513a653e8a3914d213a454a401fa56e0b7c3534007800e007a25ec00709790ab600382ac8a17001c28547ef800e3cfa210c00708411526003854884eb001c13a40b9800e02e203bc00700ed1f8e003895e80ab001c02a47e1800e2b7225ac00709691f6e0038a888fab001c6074337800e0cda0e3c007038d1f26003895c8e87001c3a147c5800e2d6a3e0c0071ed11ef60038b488f53001c3d447bb800e2e1a3d9c00713611ebe003950e8f3b001c5a5479b800e24d23b6c0070ed90b1e00382c68c1b001c3064777800e210a396c00720a11b9e00393868dc7001cb2646e1800e388a36dc0072d7d1b5600394a2853f001c14f429d800e0a72369c0071d85153e003854e8d9b001c68346b9800e390a353c0071789197e0038b408ca3001c4f44649800e272a323c007131518fe00387e288ff001c23f4637800e57ba313c007129917ee003892e86eb001c1ba45f7800e3a822f7c0070f35179e00395b08bcb001c2f744ab800e12aa2e2c007103916fe003881e8b7b001c8e045bb800e4d8a2dcc0072de115d6003915a8adf001c3e2455d800e45622acc0072c0514ae003960e89df001c643433f800e0cfa275c0072b6913760038900899f001c49144c5800e378a254c0071a85127e0038d248903001c8e24473800e34ca199c00706651196003901088bf001ca50445b800e23d221fc007293d109e00394a6880f001ca4743fb800e51ea1efc00709890f160039470875f001c89a438d800e45da1c1c007233d0dce0039164867b001c3284317800e1b9a175c3b917ed0b9e6008a2c85372774525427f96322fba13ec4dd174d0956bb786ab274909364638734818705d4061424b8d1207d211ec79d166508de014802f093e0762110c035290908462f28427156507e652a813f94764eac51640b58cc21ac2059d253016602d40d3802500f204fa0f8cafd0782313a0d5c66704c60bec7b595e682531f84b0540f1a36e001c0788e7a824f2e64094812700f2009429092c7019e069a0cbd3612035046661f811916f5056e24d96ae82b31bd45244021804240f20a8c24b206d04de38791ca826b04d46048f8f03563a9209acc092009047e52a8a4901f728b40bc8a3a815727bc1f68a2c814f466c8e3871b146502864b6898107a502261ef8a4280df2b2c1df8aa880db0a64b24406784ce2182031d7671209018627b8ad080a31a3c110404396ae0d1a01cc30f135d006e00d96f8804300dc11e401d8ec20c5a00dc62713c9006622f843e801319742f340079c0a001c00c806d00a6013c36a86e10b7216ec869904b2a6a278c4ef89e10bea382a003c009000e2d8400486af0012006c053933501f600e400386e31ad600741a282e71b860eba00ec009023e001a00dc0090d5e03ec00d80390012001c00c8d6b18c6047c00e89fb1b46374a00ec009007235ac003811f003a16e42df82fb004250fc3fe40218daa18fc3c680fb000e19243718345026e07441d483fa803b00643cb401b8d56002600380092d3218dc02181f10013)) (q (ReplayFast.packedGroup 6 0x1e440f8879314d900063c881f10f26000c0009107241e239440893810ede30fa000c89f00021e440f88af505e2097417780052e2a2fb2002c1f117ce1e4c5fb938111be226c470880911b21bac001871512ee25cc3a983f907b60664269856524061ce42bb85f306d60294047800517ea0d443bb8bea800b16cc33d82170bf222b416187ad091655c2000c79103e21e4c0018001000a2c3c46c91e3226e041a002cbf9183e316c8839217255900063c881f10006000463289c3000a236489b910717e1001644f8d3880030fe41ed879103e21e4c0018001000a2c3c536400583e2000c46c9137220e2fe45f68be72e0a4f945f985f3241a2faa000cc070332030c0008bf917ce2fdc5fa8af517de227c24493810b6619ec12e91b880030bb4269830b220e098441a8833106e483c40488a5104a1e8c472816d0e3e19ec900821710e60d8c2f982430bc60b0c0a6843308c203740028f030002073441584f7017e0c6c1bb87330b590736883920f11ca040444f876a82db31cca008c70818700542cf83d51a5e416410b82b517ea2c1462b80c31835041e8838fb2818303e4058408baa6606f2030c9bd12f612ac44495f680071e445db876300062c7c3c98bb500c207443b183f92db61ca48f4808b00c207c43488bab0196488c5cd80c1076e2bba060c6eb0196488c04787630182237c46c88e310e2226c8f187a3240658c402485f324460304470880315e62f5c421825f0bea2f54ac7911d109e1abc170408b80c21d8c3c981f1002a022cb6d83f9019647a436b870d2446491451a8b9b01821bac083830717564b1c32b8bac820f005450c40c18dd64b448798af0811700543b18003142901863b180032d9e2c7a024c56528c622e42d38433090a13dc9cd403f97360ee4516400397521e4c989803f28ae1cac13f86550f2607c4a5488df10ce000c354850127ca01240309111011616dc5fa841526b22eea045cbbd26b22f62024c3db0caa157c410890517462ef49ed935916f626145ec400384fe1954a5488d9007e515c1ed872b0f2607c4348875d039a1264001882117464f6c5bd898517b2041c51a4003839a1954a5488e1113a172c46f886707b6170438586f5055e000c15c82f70922127402480c1062d0126287852d083e2e92001c6552952238c3d188df10ce14dc2e086f5033216b402482cb0006176c9f288e7091e11342f995632082143c2a38581072605b429884191e920bcc80640038b820b2c9c4951f22fa1954a5488e30f4616b40e683db0a6e1c2c37a82af09a6066411582f7208207942768581036606d47f88d91200e3d248068f8d029a1064084808b0005079624e85c108861514273861b137a22c40f2870485ef07349cd84f10a8a152406380c1937a0c0c42982c517350126060804909e206cc15ed08b18d901262e084912c8e410402490c88183239c226904111a6155201fc2af04fe17043c9870b0caa07c4348875d0ae60f3c0e894a911c2238c44e87a30b9600fca4380c10b520ae62e084d30332070c6369041273613c415c9523036a03a47bb8fc52196250420e841f09fa1f5a15cc5c103324e6c2789523036a43147de8f71083a107c023894102961f4c3eb9237085e3a0c15c86650cce501a15cc33d0eda410c2e190d90d560bdc53f907510fe4172060c7290eba13dc35485ad24aa208c0e184df09c61ea4829807f0daa06e201fc27f0caa0744a5488df10ce00fc28089b0807f09fc32a879303a252a447187a311be219c47083cf0ae61d4c0e6803f18da01842ce87db0501018637a85991076143c2968049883e2ef42db8bba807f1e4c0e883cf0b8216c40e185ad039a1e4c2b982af0d2206643ae8ca92a6621ec060822b0c3602149b681b303b6051c0b28d410dae023485d905f00c2424c7ba8f2b007e012415c82b1046a0af43e888ab20f647d4242879d1d110f3e41083cf18c509fe0f88b9b0e6a0abc3c981f10d221d745d78bb504fe2ec424d8661067a16341ed878911963b3c0478395176616cc38885d9115e2eaa2ecc9590dea1d4c2888b8106060c5c28f852111862bbc1db880525a1163624d86910eba3504a4394570b1a1b2436b883b0d8e0a044d4829f0bb11cd637a879309a62ebc5da895712a620844d783db1a82515c3868bab25de4d64967888f11921cd489049af84c21bd44d748dd91ba1da24dac491136926f6047897b062d111633982650679087eb8891c3089a111410f8e65027249f24dac67306792226339833d04d222224d8cba517564b345d449af937a28b23fdc1f117f117f65138a330bfa29da0f8c9b1135e1a441fb87fb03e20dfc00a892d0b3e28ac51b8a9706ce424a4d8cd0507ee26d24d7c3f70d221fec0f880152dbe24b44e5499f96e22eac1b38c4c83e30fdca7786d90d221feca4396df125a4cec4d789c927c6167c4d8822d13ba277c4f081f1133e278c5d28c1b042e41824f1c09f15fe4af4583499f9cfa39a41588e6083e307c46098b0f0cb623847268c4b04ba267c62249e196762cc459592bd1665030607e80c110f527764d883f7267659848bf89dc936327248cb80cb1361277e49686912dbe0fdc3fd89af1392272a4eec92d13920fdc2cf86912dbe074499d87fb0d5e26c463680c11f760c024e5ca451496293495e8a5493930fdc99d89b5a90e1a44b6f8280935f) (q (ReplayFast.packedGroup 6 0x1e8c0458ab3265228ea247c6eb0aca4c52245c1732aa111d6376870f0a26217496b9323049a02921a7c6ef0e361d54696834f1ae911be14783c488c33e3c77a845b831a3ffa08bd0fd216e045c45f44539bea159c538444d9f0a063477543c38d1a0f0a061c0c31fe5112607986e0888b15c47f580e31ca1110e322863d01e60eba217c67f15cd0fee0b683fa885315cc636441d871a4b7a026c04d1379106602687da815301340544415809a230a206c04d108d028602680a0846f013411b43d1809a29d21e7c04d0a810ede0268614872b0134bad4393809a37aa1c1c04d1c9d0c76026831c86d701346c74351809a3f9a021c04d00850bde02686cc803b013400e4039809a00e2179c04d13490bc6026842885df01344c142eb809a2672170c04d12e10b16026898c857b013447d42b9809a262215ac04d130d0a0e026898484ff01344c04275809a25ea12fc04d1abd080e026897483fb01344b741f1809a25b20f5c04d12d10796026896483b301344b141d3809a23020d6c04d12b505b60268954810b01340ec4031809a00c2011c04d0109003e3c986650d0a1d7401191d3279605b40079431288e0ebc94081ad299a146c3c9800f00461d7404793cb072a1a1433291d3039a50c41d7928102da1e44a18914b034e20e20d6c04d0d0a008c0e691d30cca4f2c3ae8793001e50c41d792812296511c0b684cf0f2206b4b06844f0be217a441185eb00ca45c42f986ab22a212d40d3886d08dd073602689710ab906b63329431075e4a048a581a70cf1019e3ea83c518d9003e0b6802327961a143c691d30f221e4c3ae800f035a019c9408c0d0d8d019e02684cf011e199440e81d3071a07944b881cd081a167403341e58cca1574b16833c83a715cc49381d7073a069c2ae87c30b3a437a0d6c00f00464f2c342878d099e0c3c3ae960d039a13ac0d641cd809a0c3c047827304e20e74018838d068d06b604786650d0a1d742ae833d20aa1f2c1c6903a801f01340b6802327961a1426791d30f221e4c187808f0cca1d744b1865f0a3a13ac19e881d092e2554007839503ae16744f68838801f023c00783750a360204240400f9bea0c3c493834903fa0f1c0eb884f0406167472c8cd5039a06b4ab2914f0602263c2a589c1001d073628d855508e231b20b6c04d00464f2c34284cf23a61e443c9830f011e19943ae93a911fa044c2a7876712c6197c09e92f3095e0cf4040807f00f2249c1a4881d092e255433583c70b3a453c10185f12cc2263c30d907f142a21f40ce89c0820f3a9c83c40c392264232035d0bd0b4a42e2034cff306aa3d2a011c78926761e44b5987930e5637d42b980230f121b5c3c88665011a09cc32784cd18da4ceca3940238f221d74034804d09621fbc1398271004501a63c986af0a021ca43c4872b00d209cc13685d32b7615cc6fa82bb12f2437a034c7910f124cecb59404f83a22b0a026c0c300d201ac0e9804d009e069c48f40c3809a013c06140c78d0a0cf2061c4f5037102fe1e583a8814b3e542d340a3a2661df2030c67d0c2101263a594ba800f196c42c94a8800b3fcc7ae819b1f49000e3c890eb0eba1a442488001088a199c0038049000612bc875800109221a441c1875d088a26d42b78667000e0a7c14780050146463c204872b00c1028e3ae80010cce001c2b78691092211142578003053e26d414780050f82446423a879326b6387430d83451eae01fc189812280e729541758c76800b1d74394844908b625fa001c00109221a441c1875d136a000c039828f125e0012039d0eb00021244348875d088a199c0038049acd2008e0ec859c800700543c9800314aa0d9c50e40058f260dfc84340018f22000494080c7095e1d74275866523d21e4c348850303e209d401781eb000a0124b2d94472232114c0118330809357dc1ea8344800b001400082810e5207c400a800123d235041ed8f44800b000494080c7095e1d74275866523d21e4c34885030006515cb6f95010f220f6c4ff827503d600141e88cbd06fe29b44148ecf119621945fa8217209d001694081b3095e14040478549057a37d2000c00500021e443fd40018092126c00096532db5000600280010f22307c0018b09167a01cc52b40498f2200140008b09183e316c3cc8a56800b000c002830b00921bac0bc80a51a820f6c0518afa814b022c001800500921bac1858763113e1e4c0f886d70e5602fc1ee8e030589022eb6d96cf07f2032c04587290d5e3bec65481bc809300040028793183a2c1c1db825f161e2384401828314a900163b181f115ea1e4c5fb8be70002000c348875d17e24e044708809000a2fb4a2b96cf07b62c9412e8049014a2fd433d93a2814b1e4c247404997ce14645f7935917d500165f3938111c61e8c46c91e311be21c447088030ec601245f7849b15ea2f9c1ea8e0327c628ec95582831cc6096c352833c80031e4c3c881f10002515c6a086d7000a02945f38bf717e22fb49c088df11b2238c43891e30f4601249638bee814b00140008d410dae515c3c980a5183a2c1c62683b714c64b1c62c40a5800a000417686eb0116000c1858005113e00046a086d728ae1e4c05f80a507ba0b1205fd2c713c1022e065808b1dad00063c881f11c060002052c79103e2380a000c3f90f2207c43c988290f2600140008df4800b) (ReplayFast.packedGroup 6 0x4462231c86310ce43b446f932488bb023c3a88725206d10c635e843088b718d42ef4447939e111c0c98ea31fba0acc7f444479e0e3c141598e8e888705ac4e844258b460c72211c1bd026a2b0a063c75d018d10260cc8cf912be22fc0c2845a80d701ac80240899e1e02221fdc45709050f860238e94878729643fe8a14875f04d40de89ee8433237c44d88e30e2615942bb821886ab0f84185871b0fe50ca638c8517264623643b5861d0c425862193c5f12c0217b2069c0d30d0e0eba17ac7591179061e3ad818685a311344cd42cf8d4a1f22166c5010f350a8e0168e14842308446a342978d9e153a145c6f1065109663ae876680df005403742338ec220f2118c0f905e9089e3268442843f1b7c28541db85462e7a0c3c671064d055e3ab8d2c829b1f8c7ab414b8ca21ef20a0c2d106a904f699c84b48273023c3af842707a103b6113842502e23012065c13d028614740888626813b19842f392f6805b02740168e07087d0276703802d029636a40658015013a4cec0478b9901da074409c8da903b634dc92990351dfe0444285816d02c6053209cc1db1b520a3c92981610fc2050409c86430c7e511c2bd814d9b520a3c3d48c6c8273019c3a0857281db00b46d480cb002a052c0ed809d02ae2e6499d8d37051e59fc0489253027204ec0c3823304621b940f283492c1605341bc80ed2d9e0b74033883e81db03b4acb821f045508ce69b86d90e561c9c21e814d0d120fea118c02d019600540a5813924a602440c38da901da154c026893d0249061e6d4808f052a59fc9298673012203b42a3854d009a0c5c2499283065e1cb401181870d2e09620c3c02f05ba46641e1959682af052c0ed809d1732336a0a5c09d029642fa0a6c02b2c16048c21183852069052e04e81bb005a36a4065801506360a5407694811f8e15047bc412f84ea01343e281e4824b102449c40cb805a36a404e9419019610fc3af82111a95032e0168da9013a506409280cb029604bc3ae843d1bad052e01681250196565c6d4809d283203b4348843d1f6a427c0c68b5f1e4104be9299597092236a400a80ed03ba52040b28f5681971a240168e071b52494c3398015019603b41fd8b5f002a0c4c095d481068d049604e96771dbd032e99b82cd2c1502760168da924a602440768125002a06cc0da83e3013a0ff4016812503663fb401681250366494c0da8e07019624c488282cf05b60abc6d482772cfe41847bc8015063604ac7f4900720263f4423180eb046205340a48ff106763bca095c015063644b40a5812b04664534a209044825740c483b8ed920e504968ab843e813b000c45d402d9f8e00b4859407789ca1a9c22184a8805b00b466480ef02ca59ba016ccc9173201dc0928cc9013a04ac0168157025e3a320abc249258904ae0928077013a248466483750e7a04ac19d82492ad904ae0928077013a3324490856713a604ac6569651137e0c6ca0d412b859a537414b812b0b7d04be664812500ee0274b2881570ace04242f089d3025e1f440a6804712a23a14357812500ee027466489210ace011cb28814d021217844e9812f02ae061c3e889511d0a0a2c3ec8813195a152c98c82f885170d046ee8015051608ee92d87a882af08ec11f856f10d232b204ec09d199101de6648f7d01de05940ab87ab063611740928447059a01da22ecf7d01de5202223c0570a3611740c7902b213d0d561aa905a824b3324092809d82ca02721aac2d11eca0d5c8444125824a33240958b990acd04ae09581ba824b33240928f7d067659441a0856f04760c6c9d485e10ace0d542c04125999244fc2b8812502ce5944223913f0bc20054556412599920494664810d021e15c4490913f0b0a1ebc1bf45858bc200542c396508ae315c46644581999239f40c382e9200515c60b280ef0f5515be7e881871cb9159e71581871e91153e36b84808a8b1b5c213451b8a3638aa1aac10906aa0534416812e8a8341fc4df90928a37063c7b0450f9cc2062c78243718952565a11ac23503be0c8445b87f106e111767158e691c7a39f44df8e6e802711740094503a4a636a433984b3051212a424f959689fb0c4c1a24009946628e45028677001113ce0f1828b0f8d094612885cf2b6e377a202ccfb09e614f4202444d889a06240c98eda89eb194c84b442f885e1724b9f44ed93f228ea273c6910b7900e68f0803889c70f248ba4437948e10dc5294115822a00c2266c2fb04c65cca258c56f01991276a8681dc856b07040dd80ef01a1004661b84b1093a023c1e486630ef21e542669175061e4e641d483db09c60ad42cd808f165e004447788a504b630fc5d48c3d19fa085cb0285f30f0a30ec17687172a79138e61c876510ea1e545e48573187e30d466188ff165e292449f9463034247cc0c4812b1035127624e84cd949230dc61c81d72a7e458c55e44b18f22310a255c62f203d127600a8a4888ff124423f43a18742076205ac613016912669da87648193538c9bb901a81171e445fc8bf10932022c4108bea8117022cb678a3b1f9a12745f782370a322e6c24c938111c61e8c46f889b0dd61cac3ae93150b5a15dc5f484f716ca2e5c064804c893b12649c088d923c61274244858502e628ea045c08b17d912760458bed2d9e2aca045c08b09331e4c5fb408b97e24e0424788e317d2))))) (q (q (q (ReplayFast.packedGroup 6 0x26e3b0808f061e0c5c007807f124e043c291962d0822031c04d8bc70245026eb69822727ed01fe187808f00fe1cac0f5407f861e0ea403f826d08024e6203fc30f0ab6023c139863d00e201fc49396990135020e041859a80ff01c4b6c808f00e201fc31e8385061e093c1a5855b04e6026e3cb87790b362e64041c2cd037101fe173830f0d321aa4351808302ce0d2c04d83a902c201fc133827104da17ac9dc939f192d026e04786a300e21e5c3bc850114c9020e35186a90d3201fc173830f011e1d84493834502ba04840a5808301364f9406c81e30f524a642aa40d98d461aa434c807f035a21549dc946b0aa9020e35186990ec2052c35486af011e03643bc823301050366038879681371a8c35486af0d3201fc114855528d64ee4511802f273e56aa038c2e7011e01c41bd879301361aa4a01409b85ce01c41bd892702ca1e5404d85010849026e038837b124e0484187834505ce026c0ff869905ee2f1a04dc6a902ca01fc3b086a3178e0c74041c7ef097209c49dc40718f2a1cbc173830f011e0c6c07f8083045e0afc1bc82070c3209144938345280649ac10287930d32546c9d3827304da0c3488c84552b76388418482312d320b5418e80d909720e941ed8903069e0d6c15b84c701360ddc594882b0dd201c48fb818916e50d6e1e18a2c869f2cdc5728b3f167a2ce432c942e861303fc1bc82e7011e1864a01830f048a49ac15f830d22324e9c1368793068a08141038795061230c46128c33184e5b046154309861231146288c4f109246ca184c309069e2cfc63d8d2918b90d3e1ad88eb0f420e2c1a78b37267e2cf21c5cbb1267e2eda1a7c3eb114631cc63488490de6242a186c0ff06f2249c173808f0c32500c3c994af010601ec3ca850d258e0d3a07fc30f011e03fc39381ea81ff0c3c18680ff0cda0ea2186c79306d61e54173830f058a0c341a5834f8b3e5a6418e430d858a1e4c1b5879505ce0d3c01184770a0a1744186434f81fa167c18e430d8d321d84162830d041a17dc114430d805e009c0f184a30f510c265728aef16162be44518b0485cf0c3c17383470e9a0c3c70682e782d20b9c23e4245849209141a242e78e7a1d841ba42bf84a6271213ec0f50dc5090e2768a5883c30b9c52c41cb808e00d4952409d83f202743cb41798a264c8c46388630dde20840bc8d75247a055c2988243060e0c343e7409d88f652fc0f0809d112e144c0e5839902ea255c4a98bb500c2160c410888308ea05ec5d841cb8a262fdc5cd86ef069e208499181cf169e126204ec1cb1dce11eca5f809d1ee615cc47f90df0b2e204404f894514be323c74541cb802a023c23d94bf03c20f34b7d8811083209f43bf867d09f225143be80a31ee623bc2af885710b63c2ca6d8c6b08664e9410490170c2e218204ed65d102211ec0fc94bf1dce235c0e58bf70efe02720e5d65d1022064604f83b50815027687a8a5e80df01bc3c98191158e072c565809d15722af45668c83260906460378ac303962b2c04e8ab9157a1beca3585d1158a107c0c8800715750646037809d0df651ac2e88ac50c162b0c55e81cb15962ae49f28cbb157d01be04e8ab91586072c5658ac92702238442b8abd0cb60c2455d84ad11c61e8c2e684f90b5a038415f841f158a106c20b88df1136206443386f5123a2464330838b247a1ce442685f3048654f42ea91f9011e07bc03781910e062aa21c5cac90e2a2ab2184c09d15722af415f841f158a2b241848abf07161c44b828ac686130c2404e8ab903962b2c564938111b2478c956848315810e2e5648ac30396027455c8acb2702237c44d8abd247a17cc18482bf083e2b1420b85cd0ea64f9456384832a7a16cc560808f0a26447c554430983961e5a15fc09d15722b0c0e58acb15924e0446f88670b9a2af437a800716a214b455d8abf0a265c5456041cb9586027455e89ef0eb6075c0e58abf0ac20afc2cd90df0ae6191c85b42bf857e2af40e58abf0ac2075c04e89ef0eb60c2434387950ae6406c86f87750ee20e2c8578481032a01e42fb8e8a857f1b5c15f438b957a2afc2b085731e5a406c3ba87e8857f4b1c18441cb839643d418441cb8f222b340eb809d15722af44f7891d12322b042cd8513017a4aa42448795203e220c56485cd0392072c44d86ef0e1e2b5c6ba834f16ba48f427d8694813b2af415f84a9013a19bc2cb89ef19d60e2cbab8aa8813b10e456684a915862af456589ef013a2aec14095e5157d0a0637a93330e324a6c23188eb17fe1e840c993d6813b12a487a84a9092a0afc3b086870a02215431b9281019a027414044398f2612a424a88af0b9a12d456582bf095212542b98685001e21541ec8439215d12d6254965d0b2e1e3c3e1943689532af4254879315822b343ca8acb26421c6c55644a9957a2b042898ac3057e129448e89191592173437784a9159a1c3c0d080a5264644bc12644a995862b240078791155a12fc565871525d50afe15f8ab3157a1e4c29f42bf957a12a456586f5159a2acc7ed82bf155912a63ca87f886132aec3ca8791159a2af45648ac30b9a1dfc8ec8ab911da165c24a88712bae164c55f86d72ec20c2456344838f22126c3af8ac915961bac55e90f5157e1f0c389859508321b3c54f8ac30cba4ebc45988df0be6219c5a884172a7a2b14a978ab909ba) (ReplayFast.packedGroup 6 0x4fe18d8019002a055c09f81830eea0b120abc31b0032005439781f902de0c6c00c801514b2006418d801514961cbc524857302ae291c16287752d15055e28885650eaa0c6c00c801523b2055c476416f863623d400cc72f003237d20abc72f06360dfc7c58a2d1b5e23da00cc79124ce08a403781d7003208740e2901b02ae407a00cc019045201bc397831b0abe20843998f8b03ae0c6c0e290230d522fac1d8816e803308a4037831b00320f2c13381d72a8e07147ff83230bfe3bd200cc22906de0db403781d72a8e071400c822f20361ccc2b490230d561aa47f58633077624a44929234845f075c08b815786361dd4a0d81571ffd08a6037872f0636075c10e81c51329087e1088f8e843b01bc5248821089628b20abc3231de9006e38786f11aea20840ab831f003618a41f7421bacc20c041db9513043a394a109c89b10325a04b1d828a841f00ac012808483ef1c7443c417382e64b4caa841f38372448c27741df841a192c109416f802a075c35d863307a5055639382828117022c59241498622582c0ff83450492218209ec20f172103a60d4806e81c300547c540c18576050459040afa6e207b202fd473281e009c9b984c480b7069c10f404188d2574a01bc6890d6257242b5845a8033006406f814921ee00dc1498da8806f052400c80df012243dc020805f01ae35b47e98da9015a494c21f827705320a247ff80371fe60c8431884fd068a0c4413a8d8d02da100c7ef849f288203443f584d308e620c48079187087500de070801980323f7c0a480d71ada1abc7f580dd1d4a024401b80c101d20caa01bc6af1fd6037475280191fbe05246b692530966140420395968033006475280dd0d5e3faa00cc0190082461c0a480910a5e1a240a48091008200648c3852f0bb64a646b689348033052402d8d6d02aa00647f980af2b2e303427080371fd605bc13b829f0fc63f4c09e8ffe82df565c27080910a5e16ba057c1550292024406b8d6d015e05540a48d6d0c9e24d200cc019006f05246b6850280330524048821500823fac0ef900503e6565c606852f09a606640da900f1f1e3d2c0848019203605bc4dc824f006e3f4a0f9c1550292024406b8d6d05b202ba0efcfeb0292024410a80411ada0f6c01b8fd3049e077c4c991ef09763a7a0efc09122c2565c297837109c20a342d74155829235b431a86450d120dc20a4c4451ca20394357901481d3024416e82d70c1901060208ea501ba03a47f54041808203a4222809103e6407a09ec23506ae0d4c7a581b5200902be1e280ae81d31ab4020405d9b523942020c6ab21ed00de06e8ea505da111404890f7006e55d480440379fbe037475282ed088a00dc02082771b51010681185c3082e077c0f780dd1d4a0bb4222809121ee017c02e8d6d2ba21fac3fa87f71152523410d8605201e176c397837f253214bc04785d70ab22c0a01bd0230b86119c7ef823905da0abc1598ea501d257443fa87ed1152181430085db230e1684406872f21ee3f7c158900505663a94811803708ce03a4ae887ed2d1204f4020901a827b05540a78ef51b623d2a074c27b01d23942020c417047201047ff827905f1010611c90091fbe01041bf40e984ee0bb415782b31d4a565c88c94068083408c2e18467006e0c6c19d81f71dea1fd43f688a92d1218040a485db230e01047a540e1827a038480a80e51ca1038607480e11d0d04f609e80df2b2e1a1c11440df9d8e405406f8ea4845304f487b80d7045e03a47638df3045108be09e90f701ae35b480a80df1d4a08a6acb80912cb60a244da80ae827b43dc06b822901d2037c0728d6d1d4a3944169813c8453405476380e11d0e43dc1698df301ae04f617d813c843f06e44f7410b8216087a113c08f128d088e2fd808c843f248ca8d41d5811e0cbc18b41938c1e020403e868f171e0f3c22082230061041e0838fea81cf1aec44080e7032606347c74197832e07548af806a83ab1d6c636877502ce10fc1ed813500dd065e0cb81d5129e01aa0eac06f0f2a52fc34481d4832f191463687750f160e9a0b3c6bb056e065c0b3420783ae005457181d7002a0c3c06c9175058a54cc3b983a907c6193c139859b28e6132c3ca886104a228040bf41cb904206b6377870f02ae144c6ba830326460d941a388632d09006e378870f0eaa144c4e384a70d821b0c00d41978b4a06247e04167950e1aea0aec82110b9052e7db91d5214104ae25080308243087c40f410f8332075c8b140ff91b64ca2079cb3f238e2ce49f8878123ba2cec38c8b2d24162cc2073c4f706d1026e34b869d0679020e1a2825710c101fe0a481ca80e303fc35186a90d5e01fc03882e70636020c493809b2c2e034c03795eb032e38047408733137626dc59480e7021d034e3b0925b01e616ec069409b81360b9c07f807f02420c7428082c50b350486041830f00fe03fc4939175075209ccadd90e8821f0374752408381360c3c9a2809b021e0b9c07f807f063a0c3c16283a904e6546c041410f81360b9c07f807f063a01c43cb86a30d521abc34c830f0ec20d2c127814b04660b14a4a894d277103fe18780d981fa5a64095409b81361e249cc409b858a026c1fb939881370c3c04d863d0751026e03f808f0ec2026c06c81610dcd036604d8791001e16643b086851956595c2248cd500dd)) (q (ReplayFast.packedGroup 6 0x75c00a807703861cbc6fa870f013a2fbc0ae8bea80c3004400c81d7002a01dc0308083281e0474397801901063b9c0c88ba480c3004408e870f0032075c0e1872f010602740308b45017a30dcaee80d91bb602fca02944911da1b140bd961f184d0366b7a8b16817f00640eb801500ee0044397809d0ffd02f604e8bd280c300640ba81d7038600443978df515b610bc0308b2f2dea308a008c0110f2a1e4463c407781b20062008c795003201dc05f83b517ee0eb410380bd003201dc05f83b517ee0eb49cc801900ee02fc1da8bf7013a316404183db13aa00440e7912f0312063c6178c8f1ca102fe631809d18b2006405e808f00ee1d6c06d84ab038a01bc05f8bf7061e0f24271807116761aec07483db13aa0e0460e80110ae644bc2a484af185d03a685083eb1769036e00c80bf17ee03661e48206817f027462c801907322ed205ec10f0f2a2dea03bc0830f2a2c1a00cc0190106281a00cca490f2a01dc5258a550032287405f80bd13de036406d83c901d1036e00c8a1d01b60eb4074c1cb14b1036652a8019143a036407d40db813a162205eca55104203a400c8a1d011e02f433780830eb6345452384910a02586c25791e72c3e323c28387750a92086c92e80db04a24462074ca55017e49c444388f123b21e4452c40d98e56023c1e4830f03d502f605f8795148a08c405e80d90f22212a05ec77b017a090c06cc31b013a28742cd8ae280ef01dc3ca8a5480ef1e4452c8719013a29340878a1d149e159452481ad02f20f2451d401f80ee007a05fc09d149902961fe8cb4814706ec07440838f2a029452a80a50032287404180a2814b020c051801501e2020c04e859b1911020e04180a501b20f341e5801503ae08cc6fa80bf2e2e005404e80ed003215945b38aaa81e308cc0eb809d043d03660528083013a37d406c81c303ae005410388ff01e2046461b8c590f22217c62e927f166504660ba96d5186a4b0c48840f191fe02745f58bf717de06b43c88bfa81b337d404188ff014a0364041857313b642ba06cc083017f15cc80d40a594aa006450e8d37079a095404e8a4d0106295400c8a1d0f2204dc22983cd149e129405281ad14b10296535890d121e29cc53785171b6602940d086ed26460932041c08301b2020c11880bf010608cc36886d90dca046407881d708c104663ad855681e30f2c0eb80bf0dca1b6436880830eb61dd43c881190aae0ffc66d40bf8f22020c05f80d9821e18c205fc0bf0106075c1ff8233150602741088f84817f099c05f4083827619c41e6812f0f22020c3ad8029004a24540fe80f101b104ee1e6812f2bce1e44041813b01aa036209dc083079a1d6c04e8d370b361374bb784b0825f020c8868791079a03660eb896107fe2a0c1d78fb7214206248024083879a34dc338875b0f2a04bc1f18197067a486c13482650f2203643b687c1097a05fc0418313081a565ca309533030d036669b809d01b204ec280859a827704bc06c88e70eb619c40cb833d04ca09a490d83e30f220ff43ca840d02760c4c0dd83cd195254cc9b6870725aa2d8429340d98eb619c40978197067a09a490d83e30f220ff41e6814b2b76079436c80d90379052e3ad8671025e065c19e826924360f8c3c88795079a07941fe843d056a15342a8814b149e28f403581af2169052e1fe843d029507963ad8671025e065c19e826504d2079490d83e30f220ff421e83cd011e0c5c0a58d14832f19141f1812f0f2a0f343ad87910ab21ecc3d4809b0d360ff45f195c32b2e08140de8187995251e4689825f0e0e057ca26412f87c604ba0a4c16d0b3504be32187951a6e0f3409786d90e560524051849102da12dc42f813b1e9a0ff40c381970e0e06f20cbcb61036d056e9299460825f34dc04e815b013a1d6c1e68d37025e124c2cd415b892e166a051cd370b3602763ca80a307120d64114877b013a065a051c229021e08743ca8bf70e1e056c5f4867d06b22fac3bf882129562f9c05181c309ee08e210ec21d032d08e62cb965d085108a63c89642832f1e546fa8ef7021e056c3c8819704522db45bd8b6b0efe2dba0cbcdf50f22075c77b806f032e056ca5f8239038a40144b083fe8473291c52a8a490efe291211ac58b05e508c60878a1c832f065c1628234832f08c411a83c90f2201bc0cb94be846b1e445414233821e34ea118c78f15060f243c7806f032e08a60878b7e832f0fb40878b5882b75a2c3ba815b173208a40eb8791032e01ba0adc79502b643d42b9415b8f2a056a0fcd4290559056e0fc968b0452075c0ad86870eb612f446641f982b61e440878a1d00e207e20add0f502b608c411481d7221a2332118c22903ae1e440878a1d13de018c0cbc2c507fe06a20adc79502b608a43c8840103ae065c0f08230832f08a46fa81d70936065c278423180d6293a114c795045108be0b186d4845308a46fa8791013908a6087821d8c620f24162416f813a37d20abd3831459049e10784148233043c0378b7f07ce2d9206ec3dd061609843d28827058646541af836301ba08fc407410f80321e54631831b14aa005403781c503ae046400c879518c6295418d801500de07140878c588233049c08c8ef4827f0f9400040198f22006200dc5170e2616cc97f87b08033055c09f831b00320054526801b1491055e18d89090031) (q (ReplayFast.packedGroup 6 0x4493b40fb80221e5a078c01107a903b60088bb681d7004459e40e980222a5a073c0111915038e0088c9881bf004454040db8022284206cc011146d03560088a5681a7004454940cf8022299a065c0110b3903160088cb8817f004463940b180222a6a057c011198902260088c4e80b300442d140258022310200cc0110b3d002e3a3873f0ebe01f40108089073610742f287af003201bc3a6874b03ae00441ec82770ebe1efc0d38d97087e01d401980af0b46162c295867305be007c2688aed0842002c98b80d51c5e0094043886d04820162057c5912d16128434f80ce81130bbc03ec01107a6008203ace511c5a066c71f405981c6490a023c01107a501162109732806b0bac2c782470b221b94411864f015d004e29e801280633e1c5e8402588d611b45a34021858a1d7c39f80210e8e1d2c03a874d0f2601f429087af0e5e0e3422f8025006235a4107403180221d7c22f802b125e584c34d86a503a60cf405f849b03e5009634f875f004a1a6c2ae85f6804b0044012802b125e1a7c6b4906f00620ff421e909b214642747af8f1508d203ac1208c55008e00d4a2885c12a763f8a018c75f038e1564058402180fa1a7c03a874b00421a240e38031004e01140fa80b0808b004402c8031004201f449780750f261d3404495e7038e1a2403a80b5293a0b8ca7f824903d20112044d6130d3e0e540e988cd04860224527405980421a24b0980750f261d7c1ff968700b21a940e988b503e50166018807d0042071c34480750e9635a4ae480b529fe01143728594808b00443c9873f0e8e1d342f281ed271a05ac2124031802201f401081c70d1224bcb0980750f261d7c39f874b06321ebc218851f017a1744018833d2a761a9402283ff2d0e031490e82e50df65472022d221018a024454181da8043004403e892f2c2601d43c9875f0e7e1d1c3a6874b0e5e0ff421e909b2146427423480cb20d203ac120804506321ebc2f2851f0fc23d7c023814f00b21574ae480b50856082c010909680b31a1c3418895243a415c84c85dd1366180a022d0a32136584c34f802f004e011402c86870d0603449b884511d7a415c09e909909aa395a02cc55d016a02c421594ff03b5011601390a320d2090484d80eb213a11a4b09869f04ee199cae487bb054a07ec34180d10886250c4278059008a1efc78a813d0441032e008879307fa24bc3a6843d213a01d484d807d2c261a7c3af872f25d21a6c352839503a6596c0b0833d1e2a3fd43dd8f5f09420af408185a501a2080438492fb1586425c00a856c80fb1a7c03a874b02fe094c065807d04ca181a065c01100ea1d2c0bf92e902c2051cb0981d30c9e191449787930ebe1d3429087af01960ff421e8caf0346426c84e8fa71fea09dc3e085a50f6a39c2065c64f0c7a0b1c16481a3036e2b0c5418089a13604cc84e407d84a61a7c3af83190f5e147c20a803104de0c0203ac0db0d321a8c03e808901a603640cc87470e7e1d7c06587e1067a1abc3c9874d0e96037c290851f00ea078c0f3826b2aa6385c1fe843d212e428c84e8f5f20ae3e9c84c85dd0212101203ac4150062082c137809300ea554c1fe843d03b5037e044859481b71a6435180890ebe0cf413982710109036600880d881a7004435186990112034c06cc92f06e63892069c79301a62a0c1ff90a081a70044065879319561d1c39f875f0fc21a8c34c8089067a1abc1b283730b7609cc13880d3041610042f580751baa04f4018851f0f5e0c0c0d18aa1154a2a7449d8aa68197022445740bf86320ffc086811103462242044c07d0936125434f850c80fb1cfc3c9874d08e2537c3a6807d0102142400881dd0849018e05f81350352066406c8089011e018c065872b28ae01e4349878c811300444fa8135033210fc48080bf01b24e6418d81a92752233404490051f6e3c8c08d87cd0f72171c13b8e0281b327d409a8199087e06a49d488cd0022205c7129419147502fe8508faf033e3ffa056c011015a0a5404989f2817b104c290812a813b0044701408d802231da00bcdf51d9e0ecc28886fd27ae237c00b808d05ea158429b85731bf502361d993d711be219c44c8a34802f004476786fd07664f5c46f886717fe22642888753060e269c44d85370ae615843898219223e58f430f8625198e373c6fb83250e6e35f42d1884b147e17f41eb84950d160a72009c013002e0e3a041c01107b101de0088bed0772313a030c011011901765258a59149e291c52983f3148900660b085c480231e44008872f00ba37d400c801500c2020c3ad80bf00ee233404e837502d211e415593890db24b24a7281df10c10276008872f00ba37d405f807700c2006400a816700e20044397816f00b901de008872f00ba37d4041807700325ac403080bf017a039c00a809d29ca249a04ec75b00221cbc02e8df5017e018400c80831b5206f403b80bd2c860f6c9f888f10f465ac4073855f0b5206e4a92888102c65bac4b589a3039231f4476889b059e32cc06f8c8f0e1e02741fe889714be0abc8d893d0817b018402e8083017902fe3ba8076817b36a489540778032017400a808f00c2020c3ad8815216642dc6d48055066a06e40858c6c80bb0044397801900ba01bc0e28df480bb018400c808300de3e3c08b8775095610240c7805c80c3590c00880610032) (ReplayFast.packedGroup 6 0x1e4c0588a150c16033c125847100a249ac06a8243149e28ec06980af143a031406d86df01ba03e401183830d9605a408d40dd875a092c27b84cd03560ce422e855f0d6e3c7c61b40db811e092c23882630cce1a242ac82ad081e133422783390af9034e23882630cce1a2406940d98f262962069c75f243a156415682f3008e579a067c7930193035452c809d14760d5451640c58cce0bec13182a5040a023caf386890c161bec1258471055a03e436f838300462d0c1a340b181aa02c413b872f147628b406283b3021619fc38d91d111e6037410a821724d6294a062d107241e239447993d723a229ca058c2431476027405880c51472211450240c5a20e483c47991d114b102c605880db01b219fcba840af919e23ac1d98841240e442a052c0590b21027e00d93ca811b46bc3d0843480d3095c9b6401b8e4637d404f8729003601a405280af011a27bc519892d027e28c40fb8a2e811b01a4052808d125a0054007801921bd023600d8069014a0232057c1990119029600d809f0e460292010c02101d902962b28bb4811b28b40eb936f155901a636c80af00362bbc391809f00d202345568bb5145a03fca11408d8036157c04f8729125a04fc5d98bad03ee2e9a034c0ed0037027c00d85650e461cac04680a500d224b400c9436814b023404f801b0aca1ca439580a5125a04fc00c90df1ac610dc86a40a58e461cac052408d813e006c2b287230e56023406280a58ae60292062c09f00361594391872b125a032ca1b408d813e006c3958069001e0052034c56503ae01bc0e280c880370314046801b013e1c8c583942311b2478c034892d027e31649fc8c2e80d30314046801b0e462c1c1e0865d00d2027c564817318b21e2417740c58db202be1338789075502363918a5480d3006c39186eb14aa006c37587230dee2dec00787890f0e0234034872b0db21d741d5802d0c7a1b6c05781c12a363322057c1d72165023600d86eb0e461bdc1f18b7a80d3006c37587230dee2dec36b86c9001e006416286d305dd006e04f87290e461cac3c48069125a04fc04685650036003c00c90df1ac6047486a401b86fe18c400a8101060a1bc406980df019e36ec00d408d827e24b404f87290e4603a405780c501c60054417800f01cd01a60eb8103200a02342b2901b0af24ddc03440a58d9227bc0968f770f12096465b8fc4813f1cac36c809f27ea2cc204fc0a50e56048c57e865d0e463134375872918962eac364825d02520eb496888e111be200c45292012c0a17cc62486612b1e084c0f78b71050a003c609809f149504a63958bab0e52312c10b82af02462bf405286d90f120e8c2e9812900de24b409f8c451a523092094c3e920ae0f045254123814a1cac3918c4d0e52312c5d586d90d92048c598866702521e249a64129875a0f1c5b88a4b272a237c29c82131891048e395875d07ea4cec5258015244610fc67740a58e56022202ac00b0ea100c60168031131d013e6538b5e809703b475b8b58806306649d48cd480432c7c5d38bad1a522bba005c79300160084026875f0e7e1d1c3a6803103aa0ce41e385190a42147c3f084150f76012c11a85590f5201141fe843d00d6565c211404b8a3e148420a85190cce1d7c2c88643007231b435782ad2e6500e64f6804e80630134005873f0e9a00c418e851905e6164a018c00b004201341bc837b0ebe1cfc3a68235041e1564018803907fa10f42b1804b00d60dac02c404b887a0ff42268a4e80730c3c01c403180160dec091402180aa0164005837b0e7e1d7c2328235009a0de42bf87470e9a1d2c3c98393014a0cc40a78199050604a43f0807d0f7e0e242678637039a0b1428f86830d3606e419c822b08ae4904b5189910096252c6cf842d08b221b40108030829f0ffc31b840082530a0c0e840a580b20bbc078809d00fa30e452780a50a2a04240e840a595a6427426084f480fb03c404e86ba80b7259c7d740558e9a1d1c39f800b009a1e4c03e875f00aa060c2c8827f0b1e5a2c4c787e1063a193c25080bd149e016c19c811918da56ec16d81ec80ab1d7c3a582cf00aa35a42c8407d8ebe0cec1c683330a320c72015c027005604a2026c1d7009a002c1bd874b290245fc07e817e809b01f42c88793092a126c29a804d0e9635a2026c00b0e7e01f4b08875f05d6009c02682f1092a126c3a3837b06f2525c2f287e100561d343a581d30d5e0fec0c9931f056a0f8ca9b407d8e7e002c11a85950e961d1c39f800b06f601f43af85190fc20b141bc879300b2071c65480a4814f4d3c044407d8ebe075419c917f2dfe147ca408059195203f4aa9894a801757a400540219b3e041c44291f88017008403e800b02ce080c34f85190a4255641ed86e52c3a24b400a83ad010618c450a80a72d16164425081be814f14642c58aed10aa19d4341814f0dee1da447088d9114a43b405384e882cf01f43af81f10f5d00c675487bf1f961e7c3e887dd030200c479840118022088a0b1c0110c910576008892e829f00444684101802204020a5c011100104f60089554827700449134073802201ca050c011014104de008908a826b0044b18413380223bfa097c0111e8d04ae0088e24823b0044756411b802240d208cc01113e504460089028821f00447ea410d80224c32085c0112971042600895e48207)))) (q (q (ReplayFast.packedGroup 6 0x161f1804b002a075c1f1804b06fe001c00a806f1fe600147d2913f030a3c4a025c3e304ce012c07d84e70f76001c1bf80192125012e025808b816603ea025c1d700de0f8c1bf80070ec23fcc07d86670d0a027c025881d135a2852025ca47038a30a2023c6830a5500ee32680da8043011c01d815d1ffe012c010806f038a040c6fa87930042012c04586f700de0234183851502e258a431188d4811b01bc605941f27c22e72045c06f16d223a45ca404b801228ec50e80d50766011c1bf803d800e421a01dc02103ad0026004803480430054318815d147600d401d96cf142a0084516403b802a035451d863114b22d8c516402181aa1bdc46e40098e4e002200ecedf131e11bc15081f8802f1d2c0bf400781c2001c623801d01e60232003c0d907b6012c65f81010f4e00ec0108ecf02ba005c43293d7133e0c1c46c91370722096c4cc90f502a60e1c00393150a4a022c8a14021997e040401d804b0f4e1a14010899f11fe00f41c39315039a054a01ec6850eba040424d82e1039a0cf40a9866126a2262a010c0d900960fd450b8685007612fc65f81010a3207340a9930511c2216c26d838700b2443a00ec4bf188e007465f81011d9e00f4432401d997e311c080935902a6038c1ed804b07ea00841c3801d0199008650b8cbf188e040425f935902a6012c3328685259e201c3ae84d3014e24cc34080bb004220741d686230586099c16082151f16032c0eb85ff05da111a071d7470095036602597470096267c00b801b2cad005e65f81011d9e005c432404b8096038465f84bf297e2dec0808bb501d20362025d4bf197e04044d580e1097e4c9c0e28f8a803b5c14330868701f20eb407180ff297e012c0a980e704da0072073d4bf0202285c0758b7b10a22d62025c10b020216f423f804b01ce285c1f58ae90f4e493a07fc0f901c61d8439594572bea04fc07f928109d6137460683a106fa446207cc10f01f2054c0808543197d03e600180f8821f52fc0808cbf0f06038425f410b96f22ecc1b38c7081ff054c0809359197d03e625f803b1f16075c3f24021942e04042bf8387004234a45748367160d02360708101133e12fc01d808d10de03e45bd8d7916b103e628b87530dee4e4c46c91e31172122c316821929ce2ed2079c99f01d62dec5ac80e1097e00ec2b2891b1f1503ae08080e9877e3e2a073c101077a2c1c1b3804a81c704040b183b310c9022e080865b070e13e42d5876b11c61e8c2d388d921da038c24388e110b61acc35f870d0e62039c26b84d90c561a0450b8917097e06945da97490e42022cafa899e81cf157c219853b2d26267a071c387297e19f44ea877c81bf038c3c980eb167e285407488d921da03cc1ed80df15ca0f040738b3105722c7c11e939d165d03a60758a15002a508c1f18ae481cf038c3c98b3f01d60ca43048b3281cb1a1c07240e381c602cc59f40e5839a04d2071c77b01f5037e99d88c481bb1e2c29580dd010500961d280250219037601282c4805319cc01440a98dba0a5a014c0290151036e1138eb081b3588c9f0403d82ee00f41d983070c4618841cb92172c65013606c81bb0f261a149b2878d2a361b64026802382c250c41bf94471c36008a026c6850f1a1b6406c81bb26ca546c06d83470099036e00d92ec81b3018c03740d3a13e3c840c68fb4819f01840cc80cb0a4204dc06781450351033e0cc805900c21b7406584950d72016433980f080eb10fc02d88cd087e0eb417480cf2752034c0878075032a369a069c2c50195033e17483ad087e3df2064c8cd006903163f18da88167006c0be407f9f823f2479d8ee11c7e0394235807e81631d3c4ec40af85220d22055c7010c260152053d3d7231649c2044c0f1099e020a02ec15f0241013600a803580ba292a018c58f0dae05ac48b88a1009a0124a238034803f1a8c00f4025875a023c0cc8761061e075c01280cb006202244f680a7003623f40ce801b03ae1d8431381d90a8e08ec63640a7819606640eb901f02064eb4a7d8783149102260cc81d7022d00c60658199022e293a012c19903ae0f8c0558109004a37641778031092a270c0a740258112009405581c5021206640eb83e3075a00c40078c43268e3142018c19900b202cc0184089804a02ac0e2808f021206640eb87612caa022400d80ed11fa538a012c0ab038a0424057813d014e0092057c1c5061e0f8c04780af2846236487693e123fe02c45d59333175102c604792cb176502be57d932726662c1c47c8afc81570f8c1d680af01aa066405580c50cba29240588a2c818b282c57793d71016229a058c6f52bfd02be06a83ad149e0f8c50394211492296446f892b10e2055c525405d81aa056406a80af14b21c6402e8a151476273447587a101621ad49c740b180ba285451d80af14b21c644e688ed14921444058405d815e035429b805d053502c617a8a2c80bb02bc29b8a4f019216e413180b10f76295402e8725001102c606a85b904c629143dd848f148d02be3c9811e80a3199c09380c680131e4c51d824301aa014400480b1007e28e45198cff015e2ec44eb8a1c81631e4c06a8051001228ec06c8b63242a287447589d70f424cfc5284009848628ec04e800906aa2962028c7930162285430586fb019e0bec131824b00a21eec26f91191bce1562028c0d90df6) (ReplayFast.packedGroup 6 0x513403b8565091900ce07d801b01660fe400a8001001a03c404e80330073032c37f403381e24ce40499431112500c61ce83fd04c603c2003c64f0c8a193400680fb000e006cb2b80b3002a1b64078828f053a300cb6c8348800f001c00680118196034a006c01b0022003401880610dba0cfa018c0630019004601d8039002a00ec13f800100660034008808f05062b3c11a951b0146001ca5786a9006100ee065800c80670034065816522fe5a6400a808f001a000401982351ad21cec07d40338ebe15142ca4013974e03b45d48bb905022eaa006c00d1a26004c00d400da166059400d8015011e00343ae81dd01de12043c4872b2a360702006c00d003600540b2917f011e5a6424e80fb1ad218e439d8426801b006c0068013805a44aa006c165005a00548bf800d0152004c393803306820224113864d2e6500ce00a816501521c9c267803b013a00ca01dc03b2e6100ce3938165002a023c6e6848080270594a9980a922fe00540cc96d90026015c07d875d0d0a0d7439596cf26ca036c19b89eb036202744354013802a023c19a862701f5003601680152a36070400680131bd2022c0b2808f02960ff43c48480801b00b400a8199001a004e8588e8d031e3f1a006c04f2a3605948bf83410676366cb4c81dd20fe2f3406b8e8d1ef2436c86f8ecb208a00cc13d804100261edc86a8dad001a433a025d5331952097c0b28044808f032c016402f81963b7a015c02f00550116b7f811a8047008c078839d0f520164065801f1ac1008e00a83c7004500f63a48d68806b008c04e401f8036002400a801f092a00043af84f701f6002c01a860902120744022801100790116035807d0ab210f201ac00101f6002400a8155000203ec0058009002a007c24a84f70062004439e8035007b199424a827f046e0f4408d80f10996275c165403580120054047875f0df2039411781b92b2e21b2018c1d101f6002c3af803105c2026ca57812e806301f4011c55907f9007e004849500021d7ca6981d719520054676801f01f6002c13f812f07a20d2436b94af015613cc04d401f892a083ca49400f8cd20302004c0d50036003c52580090e32008c00f8a4c8047003c01a80e5006200245038a470cba008c94d403180121c6400780350ef600c407283e3062a078450e87810dee23ac3d092c1148a011c1ad4031801e00d413380090ec200c452387b32c42121450a867f2c322932018c00913fa2932007c00f02122932007c009145a4e745244009801e002408f400f94b200045268031001e29149ac8a48806329643c98a590002001404180cb025642c2011c8eb0f4252a4524400781f6000600d868500ea02cc3c9802300620004003892b2a360f42003c15d007900060188023000e1e4c6fa805b000200e636b812e800306e435083f900021a1405982370f261d7402586bb02ba09fc1a28065064e014c01c403180460fe400080070f2637d402d875d006206e4022804b809656ec04b87a8808b02cc11b879318da030c3c480e1046a0144078403991fe0fc47b9908f0a6500c600080b30f2637d402d875d036a04bc36786d70a321b54040921d0f2623fc1f88f73211e14cc86b86a91045008e1fc87930eba0dfc047892b004600c43c487e080631e4c342837f06760ce4a23892b046e0004227831b286206640038df500b615fc3ae81b9025e22ec3df95970dae009c0438099012e4c2c02287a901364dc4b2d836910da041c082888500fd008e3c9837f04fe24ac00080230061000620c80008063001c3c9812f0dae06e41bf892b01661d74709833f0191008ea8d8022800f1e4c04880392d16163c2c89615030614842508d9500de001c1fb803102d650c4a2380692b3614346b440318b1e1b5c09c8020800f024401c968b03061644250858f0a42365403786d7017a1b3c3ae80070062109c099406f80de5c8c3f34039800e08dc01c806101e2162c0284039825e1484a4986e50f261c1c01c40918d0a01d63c6920500c71b5c030405b8f2604242b940398042001e4968006804b42fc02c801b217e028c01c875f0c1212540108061011e1b5c2138609004209fc0128035014607040778937290202448aa834903fe021201cc0cb217d009609b90be803700e400380cb04223f1a003cde900ea10fc05b81d700b64ea401c806f01960a8c52780070e1a006c80f810329f64eb400fd3211491001e02d8de9275201d405b8039087e032c1518a4f004a075c03784cf000e31b400f925b021a018c1cf87a8800f016c6f480390196009400386d10171001e267831709fe1d140039092804b37a403a843f016e075c02d93a9007201bc36786e50dae009406582a3149e257400fc01f18d901d601c80cb03ae0674037405b807201bc0eb80cb13d900e601c85950a32252402d82c50072075c03780a3014a03740a7405b8072075c03781a70b2a14642c8875f006a033c03a40398212029c0eb80bb013e126c321863b046e1d7c03780a3034e10fc7c1881d05b6016c05080cd27ea03ec6b487430b1631b401c40cd8942193c31d802101e20a9cb058341017a045202dc05b058a4f5404e40bb83ae126c053810900de069c6539294813f126c92d809e814f029c089812e814f04240a2409f892a2f1c03792b1034e04240a1409580b2263a046c3f90129012e04c84e12b75)) (q (ReplayFast.packedGroup 6 0x130425c8dec800b0064002800b002613ac003800303ae00541f181992a6632a40088667001a003c154802b296a03d412f9597044a52040af804315c2124c43580c7006a10f4069400f8016004c003802900320014275800303ae00541f1953319520044333800d003619ac099802701ea097cacb804502be0c4c13a816d018e1ea41fe843d024a003a00dc3392dfe1f7a00cc00303ae0054003800d2bc6004c1f18ca90016199c002869b00521aac357833d274a124c264813b06a1005e0af80248027016401380070006075c00a83e32a6632a4008800b0cce097c13e925302be1a144d040118016001c2ac8003001a075c6549533002a0f8c0088497092609d4009825f009605ac1a34013800e00443448575001a032c66440118006075c00a80050d12001c17d8ca900161564333800d04fa5cc4153833904124454008928503ba051c0af80592c720034708800705f60abc13b802d091a3c94261852907c208fc1a64011800e199c17d8005054e000c0eb800b0ab203bc07e8877011a35a4427860b01f5002e3b080210eba1b7c3208003000e003400582fb01f600cc1a3804519ce346c0c58d4e80171d7436f87610006003421e83fd1a1a34fc0c6818b1b7e011466c400380061b7403080128007003400c8095000e006c00c80170cce0014008833d0016000c00a800d0bee0ab492980791ad221dc07d80490c16054200bc0190016001c00d801507c6056c00b40118016001c00d801507c61a2402c80108033002c003801b002a0f8c00284eb00321a244cb80168033002c0018007003600541f18667000a003419e8497092609d400c8edf131e046c01780fa803300142ae80ca8017000c0038667000a1d7400086850f26031c6fa800b0196006c00a8497092609d400383e3000a003476f898f003a019c08d80b11ad1002e00387931bea001433380c70d0a00043ae8003001a00644c7801d0bee35a463680792ac5000e003801b002a0f8c00682ff05f6002c3ae80010d0a000c00c85f7131d000e00280070cce006c00a83e305f6002c06387930d0a1d7417e800d0006125c24981f304ea514c0578ed48023003421e83fd19b5002e003800d2a6e005c21e80ad05a1001e002800d000e002c008801b01e204643b087930062263c0658059092a008a018c00d0036002c00a803102aa032c0088cc88063001c002801b01e21d8400a808f001634c4018806101961b5c2c5809b00a900c60088027801a3322008c01b1b52001c002800d033200540088031004e03d4b7f80f1023254ccac5830f2c3a19ac58d4031802a001c00680f702760c3cb0e804e804f0044009c00d216d0046006800700160044b5880151b520014078830f0f26587406f80cb00b20424072801f0aba0744341822d0026334407b804e802700346a28013042e30b461e8c7518960a0405f4011802a503ca3996ff0982009c2e880f12a660834784400b8076001e002800d00223b7c466800701f637a4000868507be0062003c011000e003476f800b0195001e0068011119a36a476f96b1000a001c9d3834706861b7c0188793059e00dc1fe843d05a100c63098e5a8023001c0069533002200c407a947929020d1c6c386132d4900c600887932a66001400393a7013a003437f804d0d1200c41a38d870dbe1984309833d2d4a540cade803c8063578ca40800b0e9603f4a7e8018802354cc0028007274e027400680fb2db21c1c3ae80010d0a0d0c6c383130622017c33086ff02920cf2003c01500350016006864d0c8a0014008800700623b7c466806d0f7a4ce40bf80b500f61d2c00d8d87002900c60038083000e0044002864f001a03c41388273061e00e4018898f010a032a018c6450c9a18f43de85ef02fd001e008864f0c8a193400688550ab2001c147898f002e00040654017801a0ff421e8c02800f193c322885500420044002864d001a3b7c4668289029a12f40034011800a193c322864d001a1e4c00b885504ca09a42ac83fd087a0214008801704ca193c1348085000a19342ac87930c8a215421e83fd001a0a3c065888a802f001400d9533195200543c986450c7a003400b80f1006209c4136830f05de0cb401c86b112fa011c0e040398e96184c4834017801a001400d8015007e01043c98039009a249c0388016809b00341fe809d111900e600d80150c9e0034b54826f04d602740428038807f578c1969503068e0d0c80e96a4806752043a580fd2b9100be1c980078e965722002c64f0c8a1934006802f000e00cc02680050ab2008421e80012db254cc9b2814d06c2014402e80cb0dfe0504039803f0221014600280210c9e1914326829d2e1a0d22026c03b0099013e7298300809b006c019802f001a005438386d90c8a1e3407d404181ea4ce2019c02f001a00cc02088cd1b5206f400d4041806600ee078808b003500ce01780070c9e1914326800d000a09a42ac8021087a000400d81bd2cae013406286d9053a263c1a480192862000c068402f801a03ec0008033007600bc000800d051e032c4c7403b8066006c00a80fb07f216d40cc80010c9e1914326800d036206ccb6c9533029a0d8401d829d050e0d24065917b001a513424684c3054604c44bc82b30a1d00ee326864f001a006c00a864500665b640a681b101f602cc2da80010e0e032c37f807322f6) (q (ReplayFast.packedGroup 1 0x140658013000e000c0eb801507c600443338001092a0ff421e800b26ea005c0ee400b800e000c0eb801507c60044000843d07fa0014009801f001a) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34573 : (runProg 6 (evenMask 217) (s34573,get4 s34573 0) p34573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6523 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h77 h78 h91 h96 h106 h111 h112 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,Z7451,(R u1 Z4 1)⟩,⟨Z897,(R Z4750 u78 78),Z897,Z897⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5544 u106 106) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2689 u56 56),Z6682,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z172 68),Z3735,(R Z7683 u46 46),(R u68 Z172 68)⟩,⟨Z1098,(R Z4881 u78 78),Z1098,Z1098⟩,⟨(R u68 Z1864 68),(R (R Z5665 u106 106) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2822 53),(R Z6859 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z387,(R Z3994 u78 78),Z387,Z387⟩,⟨(R Z1229 u96 96),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 Z2059 120),Z6110,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2974 121),Z7096,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z622,(R Z4382 u106 106),Z622,Z622⟩,⟨(R (R Z1443 u91 91) u96 96),Z5352,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6386 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7296 u77 77),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7484 u46 46),(R u65 Z25 65)⟩,⟨Z950,(R (R Z4789 u78 78) u106 106),Z950,Z950⟩,⟨Z1734,(R (R Z5597 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u53 Z2724 53),Z6740,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z249,Z3784,(R (R Z7738 u47 47) u111 111),Z249⟩,⟨Z1122,Z4921,Z1122,Z1122⟩,⟨(R u117 Z1917 117),(R (R Z5769 u106 106) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2898 120),Z6941,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z469,(R Z4130 u91 91),Z469,Z469⟩,⟨Z1299,(R Z5211 u91 91),Z1299,Z1299⟩,⟨(R u121 Z2128 121),Z6174,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),(R Z7141 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z710,(R (R Z4436 u32 32) u96 96),Z710,Z710⟩,⟨Z1484,(R Z5426 u91 91),Z1484,Z1484⟩,⟨(R (R Z2399 u78 78) u106 106),Z6493,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3331,(R Z7343 u77 77),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3603,(R (R Z7528 u47 47) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4819 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1794,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1794,Z1794⟩,⟨(R u117 Z2743 117),(R Z6777 u77 77),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z316,Z3840,(R Z7799 u46 46),Z316⟩,⟨Z1153,(R (R Z4983 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1968,(R Z5844 u112 112),Z1968,Z1968⟩,⟨(R u57 Z2926 57),(R Z7005 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4270,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1331,Z5252,Z1331,Z1331⟩,⟨(R Z2212 u47 47),(R Z6262 u77 77),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3088,Z7192,Z3088,Z3088⟩⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R (R Z4464 u32 32) u96 96),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1520,(R Z5462 u91 91),Z1520,Z1520⟩,⟨Z2560,Z6538,Z2560,Z2560⟩,⟨Z3385,(R (R (R Z7385 u47 47) u77 77) u111 111),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3696,(R (R (R Z7627 u46 46) u47 47) u111 111),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R Z4853 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6814 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R Z7844 u46 46),(R u4 Z345 4)⟩,⟨Z1176,(R Z5041 u112 112),Z1176,Z1176⟩,⟨Z2007,(R Z6014 u46 46),Z2007,Z2007⟩,⟨(R u121 Z2942 121),(R (R (R Z7065 u47 47) u77 77) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4330 u91 91) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1364,(R Z5324 u91 91),Z1364,Z1364⟩,⟨Z2243,Z6322,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7253 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4604,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,(R Z5498 u91 91),Z1566,Z1566⟩,⟨Z2635,(R (R Z6618 u47 47) u111 111),Z2635,Z2635⟩,⟨Z3469,Z7421,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R (R Z7465 u47 47) u111 111),(R u1 Z9 1)⟩,⟨Z908,(R Z4756 u78 78),Z908,Z908⟩,⟨(R u65 Z1689 65),(R Z5570 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2694,(R Z6694 u46 46),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z176 1),Z3741,(R Z7701 u46 46),(R u1 Z176 1)⟩,⟨Z1105,(R (R Z4887 u78 78) u112 112),Z1105,Z1105⟩,⟨(R u53 Z1879 53),Z5700,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6874 u46 46),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4003 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),(R (R Z5125 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2068 120),Z6126,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2981 121),Z7118,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z655,Z4414,Z655,Z655⟩,⟨Z1447,(R Z5376 u106 106),Z1447,Z1447⟩,⟨(R Z2321 u47 47),Z6406,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 Z3244 128),(R Z7301 u77 77),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3583,Z7501,(R u65 Z30 65)⟩,⟨(R Z967 u91 91),(R Z4796 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1760 u106 106),(R (R (R Z5601 u32 32) u96 96) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2728 53),Z6755,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z264,Z3799,Z7754,Z264⟩,⟨Z1126,(R (R Z4939 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1937,(R Z5780 u106 106),Z1937,Z1937⟩,⟨(R u128 (R u120 Z2902 120) 128),Z6949,(R u128 (R u120 Z2902 120) 128),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4139 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1310,Z5229,Z1310,Z1310⟩,⟨Z2145,Z6210,Z2145,Z2145⟩,⟨(R u121 Z3036 121),(R (R Z7160 u47 47) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z717,(R (R (R Z4441 u32 32) u96 96) u112 112),Z717,Z717⟩,⟨(R Z1498 u77 77),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6502,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3351,(R Z7356 u77 77),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3635,Z7568,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1803,(R (R Z5619 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u117 Z2748 117),Z6784,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z323,Z3859,(R Z7808 u46 46),Z323⟩,⟨Z1158,(R (R Z4988 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨(R u121 Z2930 121),(R (R Z7028 u47 47) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4290,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1338,(R Z5268 u106 106),Z1338,Z1338⟩,⟨Z2223,(R (R Z6278 u46 46) u77 77),Z2223,Z2223⟩,⟨(R u128 Z3095 128),(R Z7198 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z771,(R (R Z4468 u32 32) u96 96),Z771,Z771⟩,⟨Z1533,(R (R Z5470 u91 91) u106 106),Z1533,Z1533⟩,⟨Z2584,Z6550,Z2584,Z2584⟩,⟨Z3413,(R (R (R Z7395 u47 47) u77 77) u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3712,Z7643,(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R Z4858 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),(R (R Z5638 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2784 117),(R Z6825 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,(R (R Z5075 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2022,Z6022,Z2022,Z2022⟩,⟨Z2946,Z7072,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),(R Z4350 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1403,(R Z5333 u112 112),Z1403,Z1403⟩,⟨Z2259,(R Z6336 u46 46),Z2259,Z2259⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7269 u47 47) u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4722,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1570,(R (R Z5510 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2659,(R (R Z6642 u47 47) u111 111),Z2659,Z2659⟩,⟨Z3473,(R Z7430 u46 46),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3548,Z7474,(R u1 Z13 1)⟩,⟨Z915,(R Z4766 u78 78),Z915,Z915⟩,⟨(R u65 Z1700 65),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2701,Z6719,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z202 65),Z3760,(R (R Z7724 u47 47) u111 111),(R u65 Z202 65)⟩,⟨Z1113,(R Z4895 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1900 117),(R Z5736 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2846 117),(R (R Z6898 u47 47) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4016 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R (R Z5150 u106 106) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z6142,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3001 57),(R Z7124 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z663,(R (R Z4425 u32 32) u96 96),Z663,Z663⟩,⟨Z1469,(R Z5390 u112 112),Z1469,Z1469⟩,⟨(R (R Z2345 u77 77) u111 111),Z6430,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z7305 u77 77),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R Z7508 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z4805 u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1764 u106 106),(R (R Z5606 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2735 53),(R Z6767 u77 77),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z277,Z3806,(R (R (R Z7763 u46 46) u47 47) u111 111),Z277⟩,⟨Z1134,(R Z4960 u91 91),Z1134,Z1134⟩,⟨Z1952,Z5808,Z1952,Z1952⟩,⟨(R u120 Z2908 120),(R (R Z6968 u47 47) u111 111),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z515,Z4167,Z515,Z515⟩,⟨Z1316,(R (R Z5238 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2159 u46 46),(R (R Z6224 u47 47) u111 111),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3062,(R Z7173 u77 77),Z3062,Z3062⟩⟩,⟨⟨Z737,(R (R Z4448 u32 32) u96 96),Z737,Z737⟩,⟨Z1506,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1506,Z1506⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6514,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,(R Z7360 u77 77),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,Z7580,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1814,(R (R Z5624 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u117 Z2752 117),(R (R Z6790 u47 47) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z330,Z3863,Z7818,Z330⟩,⟨Z1164,Z5010,Z1164,Z1164⟩,⟨Z1976,Z5978,Z1976,Z1976⟩,⟨(R u121 Z2934 121),Z7038,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4314 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1344,Z5286,Z1344,Z1344⟩,⟨Z2235,(R Z6286 u77 77),Z2235,Z2235⟩,⟨Z3102,Z7220,Z3102,Z3102⟩⟩,⟨⟨(R Z784 u32 32),Z4551,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1548 u96 96),(R Z5479 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2607,(R (R Z6558 u47 47) u111 111),Z2607,Z2607⟩,⟨Z3422,(R Z7407 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3719,(R Z7656 u46 46),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R (R Z4865 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),(R (R Z5644 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2788 117),Z6839,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3885,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1185,(R Z5090 u91 91),Z1185,Z1185⟩,⟨(R Z2027 u111 111),Z6054,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2950 57),Z7077,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z602,(R Z4366 u91 91),Z602,Z602⟩,⟨(R Z1415 u32 32),(R (R Z5343 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2278,Z6350,Z2278,Z2278⟩,⟨(R u128 Z3196 128),Z7278,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z882,(R (R Z4741 u78 78) u106 106),Z882,Z882⟩,⟨(R Z1574 u32 32),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2665,(R (R Z6662 u47 47) u111 111),Z2665,Z2665⟩,⟨Z3493,(R Z7440 u46 46),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R Z7479 u46 46),(R u1 Z18 1)⟩,⟨Z938,(R (R Z4784 u78 78) u91 91),Z938,Z938⟩,⟨Z1720,(R (R Z5592 u32 32) u96 96),Z1720,Z1720⟩,⟨(R u120 Z2710 120),Z6733,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3776,Z7734,(R u65 Z214 65)⟩,⟨Z1118,(R Z4902 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1909 117),Z5750,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u128 (R u120 Z2893 120) 128),(R (R Z6928 u46 46) u77 77),(R u128 (R u120 Z2893 120) 128),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨Z459,(R (R Z4069 u32 32) u96 96),Z459,Z459⟩,⟨(R Z1282 u91 91),(R Z5176 u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2121 121),(R (R Z6158 u47 47) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),Z7132,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z705,(R (R (R Z4430 u32 32) u96 96) u106 106),Z705,Z705⟩,⟨Z1473,Z5409,Z1473,Z1473⟩,⟨(R (R Z2395 u106 106) u112 112),Z6470,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3319,(R Z7333 u77 77),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3596,(R Z7518 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4812 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1787,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1787,Z1787⟩,⟨(R u117 Z2739 117),(R Z6773 u77 77),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z291,Z3833,(R (R Z7784 u47 47) u111 111),Z291⟩,⟨Z1140,(R (R Z4979 u32 32) u96 96),Z1140,Z1140⟩,⟨Z1961,Z5835,Z1961,Z1961⟩,⟨(R u57 Z2918 57),(R (R Z6979 u47 47) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z526,(R (R Z4261 u32 32) u96 96),Z526,Z526⟩,⟨Z1325,(R (R Z5242 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2193,(R Z6246 u77 77),Z2193,Z2193⟩,⟨(R Z3075 u64 64),(R (R Z7184 u46 46) u77 77),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z4458 u32 32) u96 96),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨Z1510,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6522 u47 47) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3376,(R Z7372 u77 77),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3677,(R Z7593 u46 46),(R u4 Z145 4)⟩,⟨Z1018,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1018,Z1018⟩,⟨Z1818,(R (R Z5629 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2760 53),Z6798,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3873,Z7835,(R u4 Z335 4)⟩,⟨Z1169,(R Z5022 u112 112),Z1169,Z1169⟩,⟨(R Z1999 u47 47),Z5996,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u121 Z2938 121),(R Z7053 u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1353,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1353,Z1353⟩,⟨Z2239,Z6306,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7243,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4578 u106 106),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5485 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2611,(R (R Z6592 u47 47) u111 111),Z2611,Z2611⟩,⟨Z3428,Z7414,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3726,(R (R Z7675 u47 47) u111 111),(R u68 Z168 68)⟩,⟨Z1087,(R Z4873 u78 78),Z1087,Z1087⟩,⟨(R u68 Z1859 68),(R (R Z5651 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),(R (R Z6845 u47 47) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3971,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5116 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2032,(R (R Z6092 u47 47) u111 111),Z2032,Z2032⟩,⟨(R u57 Z2954 57),Z7085,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z618,(R (R Z4372 u32 32) u96 96),Z618,Z618⟩,⟨Z1435,(R (R Z5347 u32 32) u96 96),Z1435,Z1435⟩,⟨(R Z2292 u106 106),Z6374,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3209,(R (R (R Z7287 u46 46) u47 47) u111 111),Z3209,Z3209⟩⟩,⟨⟨Z890,(R Z4745 u78 78),Z890,Z890⟩,⟨Z1599,(R (R Z5519 u32 32) u96 96),Z1599,Z1599⟩,⟨Z2674,(R Z6674 u46 46),Z2674,Z2674⟩,⟨Z3500,Z7447,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R Z7457 u46 46),(R u1 Z5 1)⟩,⟨Z899,(R Z4752 u78 78),Z899,Z899⟩,⟨Z1659,(R Z5559 u112 112),Z1659,Z1659⟩,⟨(R Z2691 u56 56),(R (R (R Z6689 u46 46) u47 47) u111 111),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z173 68),Z3737,Z7692,(R u68 Z173 68)⟩,⟨Z1100,(R (R Z4883 u78 78) u112 112),Z1100,Z1100⟩,⟨Z1865,Z5682,Z1865,Z1865⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6869,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R Z5121 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2060,Z6114,Z2060,Z2060⟩,⟨(R u121 Z2976 121),Z7101,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z623,Z4386,Z623,Z623⟩,⟨(R Z1444 u91 91),Z5355,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6390 u47 47) u111 111),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7297 u77 77),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3574,(R (R Z7486 u47 47) u111 111),(R u65 Z26 65)⟩,⟨Z956,(R Z4790 u78 78),Z956,Z956⟩,⟨Z1735,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1735,Z1735⟩,⟨(R u53 Z2725 53),Z6742,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z250,Z3787,Z7739,Z250⟩,⟨Z1123,(R (R Z4924 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1919,(R (R Z5772 u106 106) u112 112),Z1919,Z1919⟩,⟨(R u128 (R u120 Z2899 120) 128),(R Z6942 u46 46),(R u128 (R u120 Z2899 120) 128),(R u128 (R u120 Z2899 120) 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4134,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1300,(R Z5214 u91 91),Z1300,Z1300⟩,⟨(R Z2131 u106 106),Z6190,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3026 121),(R (R Z7142 u47 47) u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z711,(R (R Z4437 u32 32) u96 96),Z711,Z711⟩,⟨Z1495,(R Z5428 u91 91),Z1495,Z1495⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6494,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3337,(R (R Z7349 u46 46) u77 77),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3611,Z7552,Z88⟩,⟨(R u4 Z990 4),(R Z4825 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1796,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1796,Z1796⟩,⟨(R u117 Z2744 117),Z6781,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z317,Z3841,(R (R Z7800 u47 47) u111 111),Z317⟩,⟨Z1155,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1155,Z1155⟩,⟨Z1969,(R Z5852 u112 112),Z1969,Z1969⟩,⟨(R u57 Z2927 57),(R (R Z7006 u47 47) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4274 u106 106),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1335,Z5255,Z1335,Z1335⟩,⟨Z2213,(R Z6266 u77 77),Z2213,Z2213⟩,⟨(R u128 Z3089 128),Z7193,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z758,(R (R Z4465 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1521 u32 32),(R (R (R Z5466 u91 91) u106 106) u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2576,Z6542,Z2576,Z2576⟩,⟨Z3386,(R (R Z7388 u46 46) u77 77),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3707,(R Z7628 u46 46),(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R Z4854 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6819,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R (R (R Z7849 u46 46) u47 47) u111 111),(R u4 Z346 4)⟩,⟨Z1177,Z5049,Z1177,Z1177⟩,⟨Z2010,(R Z6016 u46 46),Z2010,Z2010⟩,⟨(R u121 Z2943 121),Z7068,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4334 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1367,(R Z5325 u91 91),Z1367,Z1367⟩,⟨Z2245,Z6326,Z2245,Z2245⟩,⟨Z3158,(R (R Z7254 u47 47) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z843 65),Z4612,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1567,(R Z5501 u91 91),Z1567,Z1567⟩,⟨Z2639,Z6622,Z2639,Z2639⟩,⟨Z3470,Z7423,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3543,Z7468,(R u1 Z10 1)⟩,⟨Z911,(R (R Z4758 u78 78) u106 106),Z911,Z911⟩,⟨(R u65 Z1692 65),(R Z5571 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2697 120),(R (R Z6702 u47 47) u111 111),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3756,(R Z7708 u46 46),(R u1 Z180 1)⟩,⟨Z1107,(R (R Z4888 u78 78) u112 112),Z1107,Z1107⟩,⟨(R u53 Z1881 53),Z5705,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2843 117),(R (R Z6875 u47 47) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4008 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R (R Z5126 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2072 120),Z6130,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2998 u106 106),Z7119,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z657,(R (R Z4421 u32 32) u96 96),Z657,Z657⟩,⟨Z1448,(R Z5379 u106 106),Z1448,Z1448⟩,⟨Z2326,Z6418,Z2326,Z2326⟩,⟨(R u128 Z3246 128),(R Z7302 u77 77),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7502,(R u65 Z31 65)⟩,⟨(R Z968 u91 91),(R Z4797 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1761,(R (R Z5602 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u53 Z2729 53),(R Z6760 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z270,Z3800,(R (R Z7756 u47 47) u111 111),Z270⟩,⟨Z1127,Z4943,Z1127,Z1127⟩,⟨(R Z1945 u46 46),(R Z5787 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u128 (R u120 Z2903 120) 128),Z6961,(R u128 (R u120 Z2903 120) 128),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨Z493,(R (R Z4140 u32 32) u96 96),Z493,Z493⟩,⟨Z1311,(R (R Z5235 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2151,Z6214,Z2151,Z2151⟩,⟨(R u121 Z3037 121),(R Z7163 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z719,(R (R (R Z4442 u32 32) u96 96) u112 112),Z719,Z719⟩,⟨(R Z1499 u77 77),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6506,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3352,(R Z7357 u77 77),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3639,(R Z7574 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,(R (R Z5620 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u117 Z2749 117),Z6787,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z327,Z3860,(R (R Z7809 u47 47) u111 111),Z327⟩,⟨Z1160,(R (R Z4989 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1973,(R Z5966 u77 77),Z1973,Z1973⟩,⟨(R u121 Z2931 121),(R (R (R Z7031 u46 46) u47 47) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4294,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1339,(R Z5274 u106 106),Z1339,Z1339⟩,⟨Z2224,(R (R Z6280 u46 46) u77 77),Z2224,Z2224⟩,⟨(R u128 Z3096 128),(R (R Z7199 u47 47) u111 111),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z773,Z4491,Z773,Z773⟩,⟨Z1535,(R (R Z5474 u91 91) u112 112),Z1535,Z1535⟩,⟨Z2585,(R Z6554 u46 46),Z2585,Z2585⟩,⟨Z3415,Z7398,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3713,Z7647,(R u68 Z161 68)⟩,⟨(R u117 Z1062 117),(R (R Z4859 u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),(R (R Z5640 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2785 117),(R (R Z6826 u47 47) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,Z5079,Z1181,Z1181⟩,⟨(R Z2024 u111 111),Z6034,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2947 57),Z7073,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4358 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1404,(R (R Z5340 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2264,(R (R Z6338 u47 47) u111 111),Z2264,Z2264⟩,⟨(R (R Z3182 u46 46) u64 64),Z7272,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4726,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1571,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1571,Z1571⟩,⟨Z2660,Z6646,Z2660,Z2660⟩,⟨Z3488,(R (R Z7431 u47 47) u111 111),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,(R Z7475 u46 46),(R u1 Z14 1)⟩,⟨Z916,(R Z4768 u78 78),Z916,Z916⟩,⟨(R u65 Z1703 65),(R (R Z5589 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2703 120),Z6721,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3761,(R (R (R Z7727 u46 46) u47 47) u111 111),(R u65 Z207 65)⟩,⟨Z1114,(R Z4896 u78 78),Z1114,Z1114⟩,⟨(R u117 Z1903 117),Z5740,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),Z6907,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4027 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5158 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z6146,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3002 57),(R (R Z7125 u47 47) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z664,(R (R Z4426 u32 32) u96 96),Z664,Z664⟩,⟨Z1470,(R Z5401 u112 112),Z1470,Z1470⟩,⟨(R Z2346 u77 77),Z6442,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u128 (R u120 Z3295 120) 128),(R Z7323 u77 77),(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3593,Z7510,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4808 u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,(R (R Z5607 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u53 Z2736 53),(R Z6768 u77 77),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3809,(R Z7778 u46 46),(R Z279 u78 78)⟩,⟨Z1135,(R (R Z4966 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1954,(R Z5821 u112 112),Z1954,Z1954⟩,⟨(R u57 Z2914 57),Z6972,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z517,(R (R Z4202 u32 32) u96 96),Z517,Z517⟩,⟨Z1317,(R (R Z5239 u32 32) u96 96),Z1317,Z1317⟩,⟨(R Z2161 u46 46),Z6226,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3072,(R Z7175 u77 77),Z3072,Z3072⟩⟩,⟨⟨Z739,(R (R Z4449 u32 32) u96 96),Z739,Z739⟩,⟨Z1507,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6517 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,(R Z7364 u77 77),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,(R Z7584 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1815,Z1815⟩,⟨Z2753,Z6794,Z2753,Z2753⟩⟩,⟨⟨Z332,Z3864,(R (R Z7824 u47 47) u111 111),Z332⟩,⟨Z1165,(R Z5012 u106 106),Z1165,Z1165⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨(R u121 Z2935 121),Z7042,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1346,Z5289,Z1346,Z1346⟩,⟨(R Z2236 u111 111),Z6294,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7223 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4561 u106 106) u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5481 u91 91) u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2608,Z6562,Z2608,Z2608⟩,⟨Z3424,(R (R Z7408 u47 47) u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3721,(R Z7663 u46 46),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R (R Z4867 u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R (R Z5645 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2789 117),Z6842,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3886,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),(R Z5094 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2028 u111 111),Z6062,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2951 57),(R Z7078 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z603,(R (R Z4369 u32 32) u96 96),Z603,Z603⟩,⟨Z1418,(R (R Z5344 u32 32) u96 96),Z1418,Z1418⟩,⟨(R (R Z2289 u106 106) u112 112),Z6354,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u128 Z3198 128),(R (R Z7280 u47 47) u111 111),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z885,(R Z4742 u78 78),Z885,Z885⟩,⟨Z1593,(R (R Z5515 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2666,(R (R Z6664 u47 47) u111 111),Z2666,Z2666⟩,⟨Z3495,(R (R Z7441 u47 47) u111 111),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R (R Z7480 u47 47) u111 111),(R u65 Z21 65)⟩,⟨Z940,(R Z4785 u78 78),Z940,Z940⟩,⟨Z1723,(R (R Z5593 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2716,Z6734,Z2716,Z2716⟩⟩,⟨⟨(R Z225 u77 77),Z3778,Z7735,(R Z225 u77 77)⟩,⟨Z1119,(R Z4903 u78 78),Z1119,Z1119⟩,⟨(R u117 Z1911 117),(R (R Z5754 u106 106) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u128 (R u120 Z2894 120) 128),(R (R (R Z6929 u47 47) u77 77) u111 111),(R u128 (R u120 Z2894 120) 128),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨Z461,(R (R Z4070 u32 32) u96 96),Z461,Z461⟩,⟨Z1288,(R (R Z5195 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R (R Z6160 u47 47) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R Z7133 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z706,(R (R (R Z4431 u32 32) u96 96) u106 106),Z706,Z706⟩,⟨Z1474,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1474,Z1474⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6478 u46 46),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3321,(R Z7338 u77 77),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3599,Z7520,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1788,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1788,Z1788⟩,⟨(R u117 Z2740 117),(R Z6774 u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z301,Z3835,(R Z7787 u46 46),Z301⟩,⟨Z1146,(R (R Z4980 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1963,Z5837,Z1963,Z1963⟩,⟨(R u57 Z2920 57),(R (R Z6989 u47 47) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z532,(R (R Z4262 u32 32) u96 96),Z532,Z532⟩,⟨Z1326,(R (R Z5244 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2197,(R Z6250 u77 77),Z2197,Z2197⟩,⟨(R u128 Z3083 128),(R (R (R Z7185 u47 47) u77 77) u111 111),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z4459 u32 32) u96 96),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1517,(R Z5449 u91 91),Z1517,Z1517⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6523 u47 47) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3378,(R (R Z7373 u46 46) u77 77),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3684,(R Z7601 u46 46),(R u4 Z152 4)⟩,⟨Z1023,(R Z4843 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R (R Z5630 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),Z6801,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3874,(R (R (R Z7837 u46 46) u47 47) u111 111),(R u4 Z339 4)⟩,⟨Z1172,Z5026,Z1172,Z1172⟩,⟨(R Z2001 u47 47),Z6002,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2939 121),(R Z7059 u77 77),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4322 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1358,(R (R Z5317 u91 91) u106 106),Z1358,Z1358⟩,⟨(R Z2240 u111 111),Z6310,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7244 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4582 u106 106),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1553,(R (R Z5492 u91 91) u112 112),Z1553,Z1553⟩,⟨Z2613,Z6602,Z2613,Z2613⟩,⟨Z3430,Z7417,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3729,(R Z7678 u46 46),(R u68 Z169 68)⟩,⟨Z1088,(R Z4874 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1860 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),Z6850,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3986 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1212 120),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2041,Z6094,Z2041,Z2041⟩,⟨(R u57 Z2955 57),Z7087,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z619,Z4374,Z619,Z619⟩,⟨Z1436,(R (R Z5349 u32 32) u96 96),Z1436,Z1436⟩,⟨(R Z2293 u112 112),Z6378,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3211,(R Z7288 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z891,(R Z4746 u78 78),Z891,Z891⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5520 u32 32) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2675,(R (R Z6677 u47 47) u111 111),Z2675,Z2675⟩,⟨Z3501,Z7448,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3533,(R (R Z7458 u47 47) u111 111),(R u1 Z7 1)⟩,⟨Z901,(R (R Z4753 u78 78) u91 91),Z901,Z901⟩,⟨(R u1 Z1663 1),Z5563,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2692 u56 56),(R (R (R Z6690 u46 46) u47 47) u111 111),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z174 68),Z3738,(R Z7693 u46 46),(R u68 Z174 68)⟩,⟨Z1101,(R (R Z4884 u78 78) u112 112),Z1101,Z1101⟩,⟨Z1871,(R Z5691 u112 112),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6870 u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R (R Z5122 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2062 120),Z6118,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2977 121),(R Z7103 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z653,Z4398,Z653,Z653⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5356 u112 112),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6394,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3237 u47 47),(R Z7298 u77 77),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,Z7490,(R u65 Z28 65)⟩,⟨(R Z964 u91 91),(R Z4793 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1744,(R (R Z5599 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u53 Z2726 53),(R (R Z6745 u47 47) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z251,Z3789,Z7746,Z251⟩,⟨Z1124,Z4931,Z1124,Z1124⟩,⟨Z1924,(R (R Z5773 u106 106) u112 112),Z1924,Z1924⟩,⟨(R u128 (R u120 Z2900 120) 128),(R (R Z6943 u47 47) u111 111),(R u128 (R u120 Z2900 120) 128),(R u128 (R u120 Z2900 120) 128)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4137 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1302,(R (R Z5222 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2138,Z6194,Z2138,Z2138⟩,⟨(R u121 Z3027 121),(R Z7148 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z713,(R (R Z4438 u32 32) u96 96),Z713,Z713⟩,⟨(R Z1496 u77 77),(R (R (R Z5431 u32 32) u91 91) u96 96),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2472,Z6497,Z2472,Z2472⟩,⟨Z3339,(R (R (R Z7350 u47 47) u77 77) u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,(R (R (R Z7561 u46 46) u47 47) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1797,(R (R Z5617 u32 32) u96 96),Z1797,Z1797⟩,⟨(R u117 Z2745 117),Z6782,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z321,Z3854,Z7803,Z321⟩,⟨Z1156,(R (R Z4985 u32 32) u96 96),Z1156,Z1156⟩,⟨Z1970,Z5866,Z1970,Z1970⟩,⟨(R u57 Z2928 57),(R (R Z7019 u47 47) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4278,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1336,(R Z5261 u112 112),Z1336,Z1336⟩,⟨Z2217,(R Z6270 u77 77),Z2217,Z2217⟩,⟨(R u128 Z3090 128),Z7195,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z762,(R (R Z4466 u32 32) u96 96),Z762,Z762⟩,⟨(R Z1526 u32 32),(R (R Z5467 u91 91) u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2581,Z6546,Z2581,Z2581⟩,⟨Z3390,(R (R (R Z7389 u47 47) u77 77) u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3708,(R Z7639 u46 46),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),(R Z4856 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6823,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1178,(R (R Z5060 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2013,(R (R Z6018 u47 47) u111 111),Z2013,Z2013⟩,⟨(R u121 Z2944 121),Z7070,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4338 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,(R (R Z5327 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2248,Z6330,Z2248,Z2248⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7261 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4638,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1568,(R Z5506 u91 91),Z1568,Z1568⟩,⟨Z2649,Z6630,Z2649,Z2649⟩,⟨Z3471,Z7424,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,(R Z7470 u46 46),(R u1 Z11 1)⟩,⟨Z913,(R Z4763 u78 78),Z913,Z913⟩,⟨(R u65 Z1694 65),Z5574,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2699 120),Z6716,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3758,(R (R Z7720 u47 47) u111 111),(R u1 Z186 1)⟩,⟨Z1108,(R Z4889 u78 78),Z1108,Z1108⟩,⟨(R u53 Z1885 53),(R (R Z5710 u106 106) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2844 117),(R (R (R Z6878 u46 46) u47 47) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4009 u78 78) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),Z5130,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2078 u112 112),Z6136,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z2999,Z7120,Z2999,Z2999⟩⟩,⟨⟨Z658,(R (R Z4422 u32 32) u96 96),Z658,Z658⟩,⟨Z1450,Z5382,Z1450,Z1450⟩,⟨(R Z2342 u111 111),Z6422,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3263 u111 111),(R (R Z7303 u46 46) u77 77),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,Z7504,(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1762 u106 106),(R (R Z5603 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2731 53),(R (R Z6761 u47 47) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3801,(R Z7759 u46 46),(R Z275 u78 78)⟩,⟨Z1128,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1128,Z1128⟩,⟨(R Z1948 u46 46),(R Z5800 u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2904 120),Z6964,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,⟨Z1313,(R (R Z5236 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2157 u46 46),(R Z6218 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3039 121),(R (R Z7164 u47 47) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1500,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1500,Z1500⟩,⟨(R (R Z2480 u46 46) u64 64),Z6510,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3353,(R (R Z7358 u46 46) u77 77),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3641,Z7576,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1808,(R (R Z5622 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u117 Z2750 117),Z6788,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z328,Z3861,Z7810,Z328⟩,⟨Z1161,(R (R Z4990 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1974,Z5970,Z1974,Z1974⟩,⟨(R u121 Z2932 121),(R Z7032 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4302,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1340,Z5282,Z1340,Z1340⟩,⟨Z2225,(R (R (R Z6282 u47 47) u77 77) u111 111),Z2225,Z2225⟩,⟨(R u128 Z3097 128),(R (R Z7212 u47 47) u111 111),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z779 u32 32),Z4502,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1544,(R Z5476 u91 91),Z1544,Z1544⟩,⟨Z2600,(R Z6556 u46 46),Z2600,Z2600⟩,⟨Z3417,Z7400,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3716,(R Z7648 u46 46),(R u68 Z162 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),(R (R Z5641 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2786 117),Z6829,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,(R Z5081 u112 112),Z1182,Z1182⟩,⟨(R Z2025 u111 111),(R Z6038 u77 77),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2948 57),Z7074,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4359 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1409,(R (R Z5341 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2268,(R (R Z6340 u47 47) u111 111),Z2268,Z2268⟩,⟨(R Z3183 u46 46),Z7273,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z859,(R Z4733 u78 78),Z859,Z859⟩,⟨Z1572,(R (R Z5512 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2661,Z6654,Z2661,Z2661⟩,⟨Z3489,Z7434,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R (R Z7476 u47 47) u111 111),(R u1 Z15 1)⟩,⟨Z917,(R (R (R Z4771 u32 32) u78 78) u96 96),Z917,Z917⟩,⟨Z1706,(R (R Z5590 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u120 Z2704 120),(R Z6727 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3762,(R Z7728 u46 46),(R u65 Z208 65)⟩,⟨Z1116,(R Z4897 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1905 117),Z5744,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2848 117),(R Z6913 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z436 u77 77),(R Z4031 u78 78),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u121 Z1279 121),Z5163,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),Z6150,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3003 57),Z7128,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z666,(R (R Z4428 u32 32) u96 96),Z666,Z666⟩,⟨Z1471,(R Z5402 u112 112),Z1471,Z1471⟩,⟨(R (R Z2347 u77 77) u111 111),Z6450,(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨(R u128 (R u120 Z3301 120) 128),(R Z7326 u77 77),(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3594,Z7514,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4810 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1771,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1771,Z1771⟩,⟨(R u117 Z2737 117),(R Z6769 u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3823,(R (R Z7779 u47 47) u111 111),(R Z280 u78 78)⟩,⟨Z1136,(R Z4972 u112 112),Z1136,Z1136⟩,⟨Z1957,Z5825,Z1957,Z1957⟩,⟨(R u57 Z2916 57),Z6976,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z518,(R (R Z4204 u32 32) u96 96),Z518,Z518⟩,⟨Z1320,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1320,Z1320⟩,⟨(R Z2162 u46 46),(R Z6234 u77 77),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3073 u64 64),(R Z7178 u77 77),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z748,(R (R Z4450 u32 32) u96 96),Z748,Z748⟩,⟨Z1508,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1508,Z1508⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6518 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3373,(R (R Z7366 u46 46) u77 77),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3651,Z7586,(R u4 Z143 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1816,(R (R Z5626 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u53 Z2758 53),Z6795,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z333,Z3866,(R (R (R Z7827 u46 46) u47 47) u111 111),Z333⟩,⟨Z1166,(R (R Z5014 u106 106) u112 112),Z1166,Z1166⟩,⟨Z1984,Z5986,Z1984,Z1984⟩,⟨(R u121 Z2936 121),Z7044,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1347,(R Z5296 u112 112),Z1347,Z1347⟩,⟨(R Z2237 u111 111),Z6298,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7224 u47 47) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4563 u106 106) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5482 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2609,Z6581,Z2609,Z2609⟩,⟨Z3425,Z7409,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3722,Z7673,(R u68 Z166 68)⟩,⟨Z1070,(R (R Z4869 u78 78) u112 112),Z1070,Z1070⟩,⟨(R u68 Z1854 68),(R (R Z5646 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2806,Z6843,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z371 68),(R Z3915 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1205 u56 56),(R (R Z5102 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2029 u111 111),Z6078,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2952 57),(R (R Z7079 u47 47) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z609,(R (R Z4370 u32 32) u96 96),Z609,Z609⟩,⟨(R Z1419 u32 32),(R (R (R Z5345 u32 32) u96 96) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6358,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u128 Z3200 128),(R Z7283 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z887,(R Z4743 u78 78),Z887,Z887⟩,⟨Z1594,(R (R Z5516 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2668,Z6666,Z2668,Z2668⟩,⟨Z3496,Z7444,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,Z7481,(R u65 Z22 65)⟩,⟨Z941,(R (R (R Z4786 u32 32) u78 78) u96 96),Z941,Z941⟩,⟨Z1726,(R (R Z5595 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u53 Z2721 53),Z6738,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,Z3780,Z7736,Z228⟩,⟨Z1120,Z4904,Z1120,Z1120⟩,⟨(R u117 Z1913 117),(R Z5763 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u128 (R u120 Z2896 120) 128),Z6934,(R u128 (R u120 Z2896 120) 128),(R u128 (R u120 Z2896 120) 128)⟩⟩,⟨⟨Z462,(R (R Z4071 u32 32) u96 96),Z462,Z462⟩,⟨Z1289,Z5205,Z1289,Z1289⟩,⟨(R u121 Z2125 121),Z6162,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),(R (R Z7134 u47 47) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z707,(R (R (R Z4432 u32 32) u96 96) u106 106),Z707,Z707⟩,⟨Z1475,(R (R Z5424 u91 91) u112 112),Z1475,Z1475⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R Z6482 u47 47) u111 111),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3325,(R (R Z7339 u46 46) u77 77),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3601,Z7522,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R Z4815 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1789,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1789,Z1789⟩,⟨(R u117 Z2741 117),(R (R Z6775 u46 46) u77 77),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z302,Z3837,(R (R Z7788 u47 47) u111 111),Z302⟩,⟨Z1147,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1147,Z1147⟩,⟨Z1965,(R Z5840 u112 112),Z1965,Z1965⟩,⟨(R u57 Z2921 57),Z6992,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4263 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1328,(R (R Z5245 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2198,(R Z6254 u77 77),Z2198,Z2198⟩,⟨(R u128 Z3084 128),Z7189,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R (R Z755 u77 77) u111 111),(R (R Z4461 u32 32) u96 96),(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨Z1518,(R Z5451 u91 91),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6526,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3380,(R Z7383 u77 77),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3691,Z7618,(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R Z4844 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),(R (R Z5631 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),(R Z6802 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,(R Z7838 u46 46),(R u4 Z340 4)⟩,⟨Z1174,(R Z5029 u112 112),Z1174,Z1174⟩,⟨(R Z2003 u47 47),Z6006,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2940 121),(R Z7062 u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4326 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1360,(R (R Z5320 u91 91) u112 112),Z1360,Z1360⟩,⟨(R Z2241 u111 111),Z6314,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7245 u47 47) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4599,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1564,(R (R Z5493 u91 91) u112 112),Z1564,Z1564⟩,⟨Z2623,Z6606,Z2623,Z2623⟩,⟨Z3441,(R Z7419 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3730,(R (R Z7679 u47 47) u111 111),(R u68 Z170 68)⟩,⟨Z1090,(R Z4875 u78 78),Z1090,Z1090⟩,⟨(R u68 Z1862 68),Z5658,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2820 53),(R Z6852 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3987 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u120 Z1221 120),(R (R Z5118 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2053 u56 56),Z6102,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2956 57),Z7090,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z620,Z4378,Z620,Z620⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5350 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6381,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7290 u47 47) u111 111),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z892,(R Z4748 u78 78),Z892,Z892⟩,⟨(R (R Z1601 u91 91) u96 96),Z5529,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2680,(R (R Z6678 u47 47) u111 111),Z2680,Z2680⟩,⟨Z3503,(R Z7449 u46 46),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3538,(R Z7464 u46 46),(R u1 Z8 1)⟩,⟨Z905,(R (R (R Z4755 u32 32) u78 78) u96 96),Z905,Z905⟩,⟨(R u1 Z1668 1),Z5564,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2693 120),(R (R (R Z6692 u46 46) u47 47) u111 111),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z175,Z3739,(R (R Z7694 u47 47) u111 111),Z175⟩,⟨Z1104,(R (R Z4886 u78 78) u112 112),Z1104,Z1104⟩,⟨(R u53 Z1874 53),Z5699,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z6871 u47 47) u111 111),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),(R (R Z5124 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2066 120),Z6125,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2979 121),(R Z7114 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z654,Z4410,Z654,Z654⟩,⟨(R Z1446 u96 96),(R (R Z5375 u106 106) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2320 u46 46),Z6402,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3242 128),(R Z7300 u77 77),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7499,(R u65 Z29 65)⟩,⟨Z966,(R Z4794 u78 78),Z966,Z966⟩,⟨Z1750,(R (R Z5600 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u53 Z2727 53),Z6751,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z254,Z3797,(R (R Z7751 u47 47) u111 111),Z254⟩,⟨Z1125,Z4935,Z1125,Z1125⟩,⟨Z1931,(R Z5776 u106 106),Z1931,Z1931⟩,⟨(R u120 Z2901 120),Z6944,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4138 u32 32) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1305,Z5227,Z1305,Z1305⟩,⟨Z2140,Z6202,Z2140,Z2140⟩,⟨(R u121 Z3028 121),(R (R Z7149 u47 47) u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z716,(R (R Z4439 u32 32) u96 96),Z716,Z716⟩,⟨(R Z1497 u77 77),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6501,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3341,(R Z7353 u77 77),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,Z7567,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1802,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1802,Z1802⟩,⟨(R u117 Z2747 117),Z6783,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z322,Z3858,Z7806,Z322⟩,⟨Z1157,(R (R Z4986 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1971,Z5934,Z1971,Z1971⟩,⟨(R u57 Z2929 57),(R (R Z7024 u47 47) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z546,Z4282,Z546,Z546⟩,⟨Z1337,Z5263,Z1337,Z1337⟩,⟨Z2219,(R Z6274 u77 77),Z2219,Z2219⟩,⟨(R u128 Z3091 128),Z7197,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z765,(R (R Z4467 u32 32) u96 96),Z765,Z765⟩,⟨Z1531,(R (R Z5468 u91 91) u106 106),Z1531,Z1531⟩,⟨Z2582,Z6549,Z2582,Z2582⟩,⟨Z3412,(R (R (R (R Z7392 u46 46) u47 47) u77 77) u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3710,Z7641,(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),(R Z4857 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6824,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,Z5067,Z1179,Z1179⟩,⟨Z2016,(R (R Z6020 u47 47) u111 111),Z2016,Z2016⟩,⟨(R u121 Z2945 121),Z7071,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4346 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1398,Z5331,Z1398,Z1398⟩,⟨Z2254,(R Z6334 u46 46),Z2254,Z2254⟩,⟨(R Z3180 u64 64),(R (R Z7262 u47 47) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4671 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1569,(R (R Z5509 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2658,Z6634,Z2658,Z2658⟩,⟨Z3472,Z7428,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R (R Z7471 u47 47) u111 111),(R u1 Z12 1)⟩,⟨Z914,(R Z4765 u78 78),Z914,Z914⟩,⟨(R u65 Z1698 65),(R (R Z5587 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,Z6717,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z193 1),Z3759,(R Z7723 u46 46),(R u1 Z193 1)⟩,⟨Z1110,(R Z4891 u78 78),Z1110,Z1110⟩,⟨(R u53 Z1888 53),Z5729,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2845 117),(R Z6897 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4011 u78 78) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5135,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u57 Z3000 57),Z7123,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z660,(R (R Z4424 u32 32) u96 96),Z660,Z660⟩,⟨Z1453,Z5388,Z1453,Z1453⟩,⟨(R (R Z2344 u77 77) u111 111),Z6426,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨(R u128 Z3291 128),(R (R (R Z7304 u47 47) u77 77) u111 111),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,Z7507,(R u65 Z33 65)⟩,⟨Z970,(R (R Z4802 u78 78) u91 91),Z970,Z970⟩,⟨(R Z1763 u106 106),(R (R Z5605 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2732 53),(R Z6764 u77 77),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3803,(R (R Z7760 u47 47) u111 111),(R Z276 u78 78)⟩,⟨Z1129,(R (R Z4959 u91 91) u112 112),Z1129,Z1129⟩,⟨(R Z1949 u46 46),Z5804,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u128 (R u120 Z2905 120) 128),(R Z6967 u46 46),(R u128 (R u120 Z2905 120) 128),(R u128 (R u120 Z2905 120) 128)⟩⟩,⟨⟨Z514,Z4166,Z514,Z514⟩,⟨Z1315,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1315,Z1315⟩,⟨(R Z2158 u46 46),(R (R Z6222 u47 47) u111 111),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3052,(R (R (R Z7167 u46 46) u47 47) u111 111),Z3052,Z3052⟩⟩,⟨⟨Z736,(R (R Z4446 u32 32) u96 96),Z736,Z736⟩,⟨Z1505,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1505,Z1505⟩,⟨Z2507,Z6513,Z2507,Z2507⟩,⟨Z3355,(R (R (R Z7359 u47 47) u77 77) u111 111),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,Z7578,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1813,(R (R Z5623 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u117 Z2751 117),(R Z6789 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z329,Z3862,(R (R (R Z7812 u46 46) u47 47) u111 111),Z329⟩,⟨Z1163,Z5007,Z1163,Z1163⟩,⟨Z1975,Z5974,Z1975,Z1975⟩,⟨(R u121 Z2933 121),(R (R Z7034 u47 47) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4306,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1342,(R Z5285 u112 112),Z1342,Z1342⟩,⟨Z2230,(R (R (R Z6284 u47 47) u77 77) u111 111),Z2230,Z2230⟩,⟨Z3098,Z7217,Z3098,Z3098⟩⟩,⟨⟨Z780,Z4531,Z780,Z780⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5478 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2602,(R (R Z6557 u47 47) u111 111),Z2602,Z2602⟩,⟨Z3418,Z7401,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3718,(R (R Z7649 u47 47) u111 111),(R u68 Z163 68)⟩,⟨(R u117 Z1065 117),(R (R Z4862 u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),(R (R Z5642 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2787 117),(R Z6835 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3884,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1183,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1183,Z1183⟩,⟨Z2026,Z6042,Z2026,Z2026⟩,⟨(R u57 Z2949 57),Z7076,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4362 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1410,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1410,Z1410⟩,⟨Z2276,Z6342,Z2276,Z2276⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7275 u47 47) u111 111),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z864,(R (R (R Z4738 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨Z1573,(R (R Z5513 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2663,(R Z6658 u46 46),Z2663,Z2663⟩,⟨Z3491,Z7439,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,Z7477,(R u1 Z16 1)⟩,⟨Z935,(R Z4778 u78 78),Z935,Z935⟩,⟨Z1712,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1712,Z1712⟩,⟨(R u120 Z2705 120),(R Z6732 u77 77),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3763,Z7733,(R u65 Z213 65)⟩,⟨Z1117,(R Z4901 u78 78),Z1117,Z1117⟩,⟨(R u117 Z1907 117),Z5745,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u128 (R u120 Z2890 120) 128),(R (R Z6914 u47 47) u111 111),(R u128 (R u120 Z2890 120) 128),(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨Z440,(R Z4039 u78 78),Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5165 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z6154 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3010 57),Z7131,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z669,(R (R (R Z4429 u32 32) u96 96) u106 106),Z669,Z669⟩,⟨Z1472,Z5405,Z1472,Z1472⟩,⟨Z2382,Z6454,Z2382,Z2382⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),(R (R Z7328 u46 46) u77 77),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3595,Z7517,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4811 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1782,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1782,Z1782⟩,⟨(R u117 Z2738 117),(R Z6770 u77 77),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3830,(R Z7783 u46 46),Z281⟩,⟨Z1137,Z4976,Z1137,Z1137⟩,⟨Z1959,Z5830,Z1959,Z1959⟩,⟨(R u57 Z2917 57),(R Z6978 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z523,(R Z4254 u91 91),Z523,Z523⟩,⟨Z1322,(R (R Z5241 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2189,(R Z6238 u77 77),Z2189,Z2189⟩,⟨(R Z3074 u64 64),(R Z7179 u77 77),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z752 u77 77),(R (R Z4457 u32 32) u96 96),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1509,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6519 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3375,(R (R (R Z7367 u47 47) u77 77) u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3675,Z7588,(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1817,(R (R Z5627 u32 32) u96 96),Z1817,Z1817⟩,⟨(R u53 Z2759 53),Z6796,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z334,Z3868,(R (R Z7834 u47 47) u111 111),Z334⟩,⟨Z1167,(R Z5018 u106 106),Z1167,Z1167⟩,⟨(R Z1998 u47 47),Z5990,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2937 121),Z7048,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1349,(R Z5313 u91 91),Z1349,Z1349⟩,⟨(R Z2238 u111 111),Z6302,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7235 u47 47) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4566 u106 106),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R Z1551 u78 78),(R Z5483 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2610,(R Z6588 u46 46),Z2610,Z2610⟩,⟨Z3427,Z7413,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3725,(R Z7674 u46 46),(R u68 Z167 68)⟩,⟨Z1076,(R Z4871 u78 78),Z1076,Z1076⟩,⟨(R u68 Z1857 68),(R (R Z5650 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2817 53),(R Z6844 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3931,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5115 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2030,(R Z6086 u46 46),Z2030,Z2030⟩,⟨(R u57 Z2953 57),Z7083,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z615,(R (R Z4371 u32 32) u96 96),Z615,Z615⟩,⟨(R Z1420 u32 32),(R (R Z5346 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6362,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3203,(R (R Z7284 u47 47) u111 111),Z3203,Z3203⟩⟩,⟨⟨Z888,(R (R Z4744 u78 78) u112 112),Z888,Z888⟩,⟨Z1595,(R (R Z5518 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2670,(R Z6673 u46 46),Z2670,Z2670⟩,⟨Z3498,Z7445,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,(R (R (R Z7483 u46 46) u47 47) u111 111),(R u65 Z24 65)⟩,⟨Z947,(R Z4787 u78 78),Z947,Z947⟩,⟨Z1729,(R (R Z5596 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u53 Z2722 53),Z6739,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z248,Z3782,(R Z7737 u46 46),Z248⟩,⟨Z1121,(R (R Z4908 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u117 Z1914 117),(R (R Z5768 u106 106) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2897 120),Z6940,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z466,(R (R Z4072 u32 32) u96 96),Z466,Z466⟩,⟨Z1291,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1291,Z1291⟩,⟨(R u121 Z2126 121),(R Z6170 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),Z7139,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z708,(R (R Z4433 u32 32) u96 96),Z708,Z708⟩,⟨Z1478,(R Z5425 u91 91),Z1478,Z1478⟩,⟨(R (R Z2398 u78 78) u112 112),Z6486,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3327,(R (R (R Z7340 u47 47) u77 77) u111 111),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3602,Z7526,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R Z4818 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1790,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1790,Z1790⟩,⟨(R u117 Z2742 117),(R (R (R Z6776 u47 47) u77 77) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z303,Z3839,(R (R (R Z7791 u46 46) u47 47) u111 111),Z303⟩,⟨Z1151,(R (R Z4982 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1966,(R Z5841 u112 112),Z1966,Z1966⟩,⟨(R u57 Z2922 57),(R Z6997 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z541,Z4266,Z541,Z541⟩,⟨Z1330,(R (R Z5246 u32 32) u96 96),Z1330,Z1330⟩,⟨(R Z2210 u47 47),(R Z6260 u77 77),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u128 Z3085 128),Z7191,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4462 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1519,(R Z5456 u91 91),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6536,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R (R Z7384 u46 46) u77 77),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3692,(R Z7623 u46 46),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R Z4846 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),Z6809,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R (R (R Z7843 u46 46) u47 47) u111 111),(R u4 Z341 4)⟩,⟨Z1175,Z5033,Z1175,Z1175⟩,⟨Z2004,Z6010,Z2004,Z2004⟩,⟨(R u121 Z2941 121),(R (R Z7064 u46 46) u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4327 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1363,(R Z5321 u91 91),Z1363,Z1363⟩,⟨Z2242,Z6318,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7248,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4600,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1565,(R Z5494 u91 91),Z1565,Z1565⟩,⟨Z2634,Z6610,Z2634,Z2634⟩,⟨Z3462,(R (R Z7420 u47 47) u111 111),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3733,(R (R (R Z7682 u46 46) u47 47) u111 111),(R u68 Z171 68)⟩,⟨Z1093,(R (R Z4876 u78 78) u112 112),Z1093,Z1093⟩,⟨(R u68 Z1863 68),Z5661,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2821 53),(R (R Z6853 u47 47) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3988 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u120 Z1224 120),(R (R Z5119 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2056 u56 56),(R Z6106 u77 77),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2973 121),(R Z7091 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z621,Z4379,Z621,Z621⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5351 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2295,Z6382,Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R Z7295 u77 77),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z895,(R Z4749 u78 78),Z895,Z895⟩,⟨(R (R Z1602 u91 91) u96 96),Z5539,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2681,(R (R Z6679 u47 47) u111 111),Z2681,Z2681⟩,⟨Z3505,(R (R Z7450 u47 47) u111 111),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34573 ok34573)
