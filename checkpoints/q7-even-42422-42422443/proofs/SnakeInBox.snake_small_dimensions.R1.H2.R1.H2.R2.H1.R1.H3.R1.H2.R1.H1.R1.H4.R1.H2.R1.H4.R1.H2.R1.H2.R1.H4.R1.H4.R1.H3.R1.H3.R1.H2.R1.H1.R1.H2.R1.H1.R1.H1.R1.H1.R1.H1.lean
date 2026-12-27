import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s40415 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195163) (lf 140748226527264) (lf 90117)) (node (lf 88858040197222780681601030) (lf 1026940570734198874) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678058756990325784612) (lf 738667311011233804) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9597722763) (lf 3211601) (lf 972874282844225584) (lf 9597722763)) (node (lf 103915728511147) (lf 1135026963469008986) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047159881) (lf 14228062320) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 1153049057485979662) (lf 1958091) (lf 1958091))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409680) (lf 8265105211006091182126) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107619411) (lf 15235416144) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 108863462883376) (lf 2007219) (lf 2007219))) (node (node (lf 12617728140) (lf 963872583764852794) (lf 12617728140) (lf 12617728140)) (node (lf 135802505322647) (lf 963870383869182006) (lf 135802505322647) (lf 135802505322647)) (node (lf 52233044189211) (lf 96763667775536) (lf 52233044189211) (lf 52233044189211)) (node (lf 14020088513050138345532) (lf 7674674279463350894614) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1204359) (lf 3522861) (lf 1044925280483524644) (lf 1204359)) (node (lf 1384489) (lf 125353252028516) (lf 1384489) (lf 1384489)) (node (lf 1144019321196298398) (lf 983152) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 108203214782563297027211302) (lf 8560226075896518934540) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11610988683) (lf 3277149) (lf 101161378742328) (lf 11610988683)) (node (lf 8707709976289488486564) (lf 100067101294636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140421) (lf 9372081016405773746266) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 91269800181786) (lf 8389501005) (lf 8389501005))) (node (node (lf 118209782210711) (lf 117658348478550) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282388643) (lf 125356405981236) (lf 12282388643) (lf 12282388643)) (node (lf 118761551708356) (lf 124804636835862) (lf 118761551708356) (lf 118761551708356)) (node (lf 8389566565) (lf 114361826410556) (lf 8389566565) (lf 8389566565))) (node (node (lf 855771900802154638) (lf 15033475168) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11511308765289616048152) (lf 12483166266) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020317460381850) (lf 140752723673156) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 115457101795695841518534718) (lf 7674638252865355120666) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1613957) (lf 3424567) (lf 1044926379995152422) (lf 1613957)) (node (lf 12416524453) (lf 12080889908) (lf 12416524453) (lf 12416524453)) (node (lf 11953832472922519257092) (lf 981896877006602316) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642341) (lf 118756785979406) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 96217938911371) (lf 3359079) (lf 1153035866970128452) (lf 96217938911371)) (node (lf 91277957943849737030778894) (lf 138550008840236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062963875027697860) (lf 792710508485935116) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735087) (lf 108862389141536) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416458905) (lf 11678031918) (lf 12416458905) (lf 12416458905)) (node (lf 103916265447589) (lf 1144030865665278004) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 1022413883174158368) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 13959397456) (lf 8523800663) (lf 8523800663))) (node (node (lf 11208532131) (lf 17046683653) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559963) (lf 117661435084876) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018385) (lf 17180680284) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162371) (lf 1153012774809681952) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598057) (lf 3350935) (lf 7969849220534656024624) (lf 598057)) (node (lf 12550791339) (lf 17046945918) (lf 12550791339) (lf 12550791339)) (node (lf 12027736542807803314182) (lf 1008926177526284378) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 892971) (lf 7305658328797149446158) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3359091) (lf 140751447752784) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 954865387261345838) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130855844003982) (lf 124804099964942) (lf 130855844003982) (lf 130855844003982)) (node (lf 13577312604388730732592) (lf 11006623780) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14698111115) (lf 12214919222) (lf 14698111115) (lf 14698111115)) (node (lf 34638307581975) (lf 14228570166) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882073) (lf 1022421580024102948) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643491687329514818043960) (lf 7231844335302459260950) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 125905424130211) (lf 14228168816) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570810925) (lf 16913170556) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709555343520) (lf 90169349013516) (lf 123709555343520) (lf 123709555343520)) (node (lf 3260685) (lf 7674728328156437577760) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286727) (lf 3244321) (lf 6789194542823244169252) (lf 286727)) (node (lf 96218610196643) (lf 119855693889626) (lf 96218610196643) (lf 96218610196643)) (node (lf 105015911309487) (lf 15033368672) (lf 105015911309487) (lf 105015911309487)) (node (lf 134705812644005) (lf 7674638245168773726220) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403045515) (lf 3359063) (lf 140749300269104) (lf 10403045515)) (node (lf 103915460059277) (lf 1135030262003892320) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107521035) (lf 8486511197877514797142) (lf 6107521035) (lf 6107521035)) (node (lf 2056395) (lf 91269531746326) (lf 2056395) (lf 2056395))) (node (node (lf 1237015) (lf 3539325) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 981880384332185646) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 1859678) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 11811930160) (lf 2023603) (lf 2023603))) (node (node (lf 105014166282395) (lf 1736837) (lf 105014166282395) (lf 105014166282395)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 140752723509296) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304224653501) (lf 7674701301061115166742) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335435) (lf 3457327) (lf 8560081975002093977638) (lf 1335435)) (node (lf 7046766631) (lf 1144040758115811430) (lf 7046766631) (lf 7046766631)) (node (lf 4765294659) (lf 17046683768) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 76972122931212) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758505101) (lf 3375457) (lf 140749837156408) (lf 13758505101)) (node (lf 8707709976289488437388) (lf 8264961094718503436332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 1035951067114553440) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676941) (lf 114359544709146) (lf 15906676941) (lf 15906676941))) (node (node (lf 7896026205551489900678) (lf 10604306544) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 6863008549520194945170) (lf 138550545711156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 134154915848388) (lf 140754333909014) (lf 134154915848388) (lf 134154915848388)) (node (lf 16980549845) (lf 12751437886) (lf 16980549845) (lf 16980549845))) (node (node (lf 1297089471455625232) (lf 15301927012) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 101717040857256) (lf 954875283671449658) (lf 101717040857256) (lf 101717040857256)) (node (lf 68725987057741) (lf 1044959921408114758) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153061709118619886) (lf 8560226083593100328986) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 319495) (lf 3227961) (lf 7231952435987167510576) (lf 319495)) (node (lf 15637881001) (lf 12483543098) (lf 15637881001) (lf 15637881001)) (node (lf 117111747289283) (lf 8486529206778466173004) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642313) (lf 17181032462) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6420178585566483398790) (lf 3539303) (lf 1153049061109858372) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 918828889500385324) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062962225558880396) (lf 140754333827084) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089199) (lf 10738188320) (lf 2089199) (lf 2089199))) (node (node (lf 1269787) (lf 95666438078510) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 1008905280094470196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1022431475360464928) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 127557845188696) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013854883) (lf 963882479369502796) (lf 12013854883) (lf 12013854883)) (node (lf 105015911276715) (lf 126457528238156) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555800609) (lf 17181728862) (lf 53332555800609) (lf 53332555800609)) (node (lf 3514795) (lf 7674638256163890004000) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 3260741) (lf 7305793455477668479024) (lf 1384583)) (node (lf 6862972516324592599178) (lf 1135019266887614540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023044291) (lf 119860995489882) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 7969786151448175050766) (lf 909355) (lf 909355))) (node (node (lf 10805715085) (lf 3539315) (lf 118753564786776) (lf 10805715085)) (node (lf 62125695688749) (lf 117659421818926) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 140754333843470) (lf 62127843418185) (lf 62127843418185)) (node (lf 958515) (lf 101166210285606) (lf 958515) (lf 958515))) (node (node (lf 102815008776331) (lf 963870384875814966) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015777091763) (lf 125356540198966) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900407449987383320) (lf 140752723410980) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1040507) (lf 8560009908611962896406) (lf 1040507) (lf 1040507))) (node (node (lf 99517413531813) (lf 981902375571374166) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685107381) (lf 125358687682646) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 114358605185036) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 7674737335355692335136) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 1153018272636338212) (lf 286739)) (node (lf 127005338427555) (lf 1026943869403299936) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866543) (lf 15301738596) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229092) (lf 1153018271025725452) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624369291) (lf 3227993) (lf 846777891189915704) (lf 13624369291)) (node (lf 103915728511117) (lf 126454441377894) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 1144031961552912470) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 108861718052886) (lf 1941613) (lf 1941613))) (node (node (lf 10256777044238889312262) (lf 3441023) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3691405347) (lf 9371981913024715604014) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 1022401787874983958) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 108863999754296) (lf 1859795) (lf 1859795))) (node (node (lf 87421577519247) (lf 14362386518) (lf 87421577519247) (lf 87421577519247)) (node (lf 1515577) (lf 1135007169977974838) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 101163324899384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975676) (lf 1044917583902113814) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1597603) (lf 3260721) (lf 1153024869840420902) (lf 1597603)) (node (lf 3825606697) (lf 138547391594616) (lf 3825606697) (lf 3825606697)) (node (lf 13624713411) (lf 1008922878454530124) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 82472901722126) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1215980696489771014) (lf 3490145) (lf 140750105591868) (lf 1215980696489771014)) (node (lf 34637904994343) (lf 14228488236) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114897932) (lf 9298194966416557129828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 17181130778) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410071) (lf 11543085061) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286629) (lf 8412634130898297126964) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775720983) (lf 1022425977399590938) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443416757) (lf 114362363281476) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805829785) (lf 1089648) (lf 10805829785) (lf 10805829785)) (node (lf 1531963) (lf 1135023666813173818) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 1044959922079203408) (lf 69825498701911) (lf 69825498701911)) (node (lf 1148555360443678910) (lf 7231862355198526914592) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1368199) (lf 3391803) (lf 828759094633889840) (lf 1368199)) (node (lf 3959791659) (lf 14362591318) (lf 3959791659) (lf 3959791659)) (node (lf 954875284410613892) (lf 9298194953222417596492) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108541542568) (lf 675618015605342222) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3288473615) (lf 3457387) (lf 140750776664134) (lf 3288473615)) (node (lf 105015105904807) (lf 1026915280557473836) (lf 105015105904807) (lf 105015105904807)) (node (lf 16040730823) (lf 1022405085873045518) (lf 16040730823) (lf 16040730823)) (node (lf 62129722695729) (lf 96768029491236) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1270064574753816586) (lf 12080021511) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1098981675520925860) (lf 1035926877858742324) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076770979996205891734) (lf 87967574769696) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 2097244) (lf 16577781975) (lf 16577781975))) (node (node (lf 55528894308389) (lf 1035940073407561804) (lf 55528894308389) (lf 55528894308389)) (node (lf 9224227824150620029082) (lf 139651667968076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106389051217826615441096736) (lf 78074720927756) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3211529) (lf 8560081971703559094304) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253521) (lf 3227975) (lf 8560172052492199690288) (lf 1253521)) (node (lf 26941055082509) (lf 138552693473404) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 1135030265627770976) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 1153022669206519822) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027071633) (lf 3424633) (lf 127550328914012) (lf 14027071633)) (node (lf 62125695672337) (lf 126455514972206) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396644407632368042000) (lf 15235055652) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 811091) (lf 11140825126) (lf 811091) (lf 811091))) (node (node (lf 10805797005) (lf 100064484589622) (lf 10805797005) (lf 10805797005)) (node (lf 135802505339063) (lf 138550679928886) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622493337) (lf 1022431475763118118) (lf 123709622493337) (lf 123709622493337)) (node (lf 2089211) (lf 7674584207470803320854) (lf 2089211) (lf 2089211))) (node (node (lf 6641602578041397330052) (lf 117656670568534) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091067) (lf 138552827412566) (lf 16980091067) (lf 16980091067)) (node (lf 1876195) (lf 17181016076) (lf 1876195) (lf 1876195)) (node (lf 3326223) (lf 936836689732173856) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 7305793448880598712356) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1144037459580928096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551833759) (lf 15435956326) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 882782499087351820) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3391835) (lf 1153030368606601272) (lf 9887797105876965343236)) (node (lf 130304812884133) (lf 783720901215895596) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698504387) (lf 1026940569861783642) (lf 14698504387) (lf 14698504387)) (node (lf 7584194605) (lf 127553416003606) (lf 7584194605) (lf 7584194605))) (node (node (lf 118209782161559) (lf 1294341) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550840499) (lf 14228553780) (lf 12550840499) (lf 12550840499)) (node (lf 8043744303020015894674) (lf 1022413882503069718) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 12348801080) (lf 2007157) (lf 2007157))) (node (node (lf 7010483411371519295630) (lf 14630821978) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 66524279119913) (lf 119859250413626) (lf 66524279119913) (lf 66524279119913)) (node (lf 137453652033738) (lf 1022431477373730878) (lf 137453652033738) (lf 137453652033738)) (node (lf 14093884496544902529118) (lf 6789122479731647971354) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 303109) (lf 3424565) (lf 1153030367398641702) (lf 303109)) (node (lf 11879653543) (lf 1008900885134966828) (lf 11879653543) (lf 11879653543)) (node (lf 14161633475) (lf 1135023668021133388) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 96766553096206) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731956875) (lf 3424613) (lf 7674737355146901635140) (lf 9731956875)) (node (lf 91276186993368266130636814) (lf 125355869110316) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 1144052852273938552) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 101165807632416) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 1026915281966759980) (lf 5973155865) (lf 5973155865)) (node (lf 11363716799950764785700) (lf 9298077846437966217268) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038939215151174) (lf 140747823931418) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 118760544075846) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100813457) (lf 16912449541) (lf 15100813457) (lf 15100813457)) (node (lf 94905178124558541550600218) (lf 9371954898024021098554) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 124809066037336) (lf 1843297) (lf 1843297)) (node (lf 141304291885280) (lf 6789149504627947126816) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 204817) (lf 3522875) (lf 7010609521500759752752) (lf 204817)) (node (lf 11611234467) (lf 15436333158) (lf 11611234467) (lf 11611234467)) (node (lf 1026937276964839556) (lf 1035945576267300950) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 909421) (lf 720654011879129102) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 3441009) (lf 972891875030270032) (lf 5435957261)) (node (lf 131403384938639) (lf 8264961095818015064110) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 1022418280012775438) (lf 16040648847) (lf 16040648847)) (node (lf 13577312605488510992432) (lf 108862657576996) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14698143899) (lf 98964972961844) (lf 14698143899) (lf 14698143899)) (node (lf 34638441930791) (lf 8264979114614571089974) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 140752723378208) (lf 53332287348809) (lf 53332287348809)) (node (lf 66527500640313) (lf 6051252714582900473878) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274414891845003001860) (lf 1135019265209892940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548349) (lf 15302557796) (lf 1548349) (lf 1548349)) (node (lf 141302345441489) (lf 7674485122781442850828) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326217) (lf 8560118000500578123808) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138699) (lf 3375437) (lf 936845485825196080) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 1144031963700510806) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5973286981) (lf 126458065191014) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 972855591012335630) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526737) (lf 139649654702126) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206673) (lf 12617277500) (lf 15101206673) (lf 15101206673)) (node (lf 2023669) (lf 101166881374256) (lf 2023669) (lf 2023669))) (node (node (lf 103364831690892) (lf 12483338298) (lf 103364831690892) (lf 103364831690892)) (node (lf 105015642841255) (lf 981901279213862966) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866687640) (lf 140754334040102) (lf 123159866687640) (lf 123159866687640)) (node (lf 68727329366109) (lf 792716003963699222) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8412526040113757855876) (lf 1135024762768031830) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16980091053) (lf 126458467762266) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 7674566187574735667212) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 972865486751203360) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 1044923081460269088) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1035947770123173978) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705583) (lf 125359358771296) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 1153011673955860492) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3244369) (lf 8560262124484747264048) (lf 10403029131)) (node (lf 97318390292621) (lf 1144034162723766362) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 138552693194872) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 84672461881366) (lf 1958059) (lf 1958059))) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (node (lf 97318457376912) (lf 963865985822670894) (lf 97318457376912) (lf 97318457376912)) (node (lf 5839151171) (lf 16846028880) (lf 5839151171) (lf 5839151171)) (node (lf 2056439) (lf 114361021104176) (lf 2056439) (lf 2056439))) (node (node (lf 12617777292) (lf 102263507845178) (lf 12617777292) (lf 12617777292)) (node (lf 135801968320663) (lf 8486511180285328752694) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 124806381666352) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852565098911132447113276) (lf 8560117995003019984918) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335431) (lf 3359023) (lf 6789194543922755797030) (lf 1335431)) (node (lf 2751782949) (lf 1144039658604183652) (lf 2751782949) (lf 2751782949)) (node (lf 1144019321196232862) (lf 16912449648) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407277777095) (lf 1153035863212032012) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13758472331) (lf 3162463) (lf 1044936275599786040) (lf 13758472331)) (node (lf 8707655931444491223180) (lf 7527091331768779194412) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 8486529217773582450784) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 96767358402586) (lf 8389500973) (lf 8389500973))) (node (node (lf 6715326495144419672198) (lf 119857371734106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 126455917625396) (lf 12282388627) (lf 12282388627)) (node (lf 134154915848402) (lf 124804636852246) (lf 134154915848402) (lf 134154915848402)) (node (lf 8389566517) (lf 127555966140476) (lf 8389566517) (lf 8389566517))) (node (node (lf 855771350710796430) (lf 15033171975) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101717107974313) (lf 12483231802) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332555817037) (lf 1022431477910601798) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304358953199) (lf 1153018271965249562) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1105927) (lf 3522871) (lf 140748629196838) (lf 1105927)) (node (lf 15637749925) (lf 1008905283181477940) (lf 15637749925) (lf 15637749925)) (node (lf 97926681079912863791333380) (lf 8412724216084984234060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 9530212366) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671480971) (lf 3408231) (lf 107758448508996) (lf 10671480971)) (node (lf 105015240155307) (lf 139649520484396) (lf 105015240155307) (lf 105015240155307)) (node (lf 936861435992506508) (lf 1022425976460066828) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 114359947362336) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 11677319175) (lf 14563942553) (lf 14563942553)) (node (lf 134702859493557) (lf 963869283820683316) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748119) (lf 1022421579755667488) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 13959413840) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476967587) (lf 17046741118) (lf 11476967587) (lf 11476967587)) (node (lf 103916399648939) (lf 119860458373196) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690018337) (lf 17181728860) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195139) (lf 6789194540624220913696) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605869320014184452) (lf 3547567) (lf 855780692398161968) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 116561924046924) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 1026940576035799130) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 6789194530728616263694) (lf 909411) (lf 909411))) (node (node (lf 10805715087) (lf 3391859) (lf 1044949469739335760) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 8264979110216524578862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130855843971214) (lf 124804099981326) (lf 130855843971214) (lf 130855843971214)) (node (lf 974965) (lf 127554355527716) (lf 974965) (lf 974965))) (node (node (lf 14698373275) (lf 918834388467810358) (lf 14698373275) (lf 14698373275)) (node (lf 93696104730989123407855654) (lf 117659958689846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769417) (lf 1022425978070679588) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543862660726840) (lf 7305631311597431685142) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 99517413499043) (lf 14228185200) (lf 99517413499043) (lf 99517413499043)) (node (lf 1423205656064114732) (lf 17047388286) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 140752589619360) (lf 96766418878476) (lf 140752589619360) (lf 140752589619360)) (node (lf 3293453) (lf 882793494069411872) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3277089) (lf 7231916400593078714404) (lf 548871)) (node (lf 100616656707747) (lf 119855828107354) (lf 100616656707747) (lf 100616656707747)) (node (lf 105015911309471) (lf 138553498501216) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474179749) (lf 7969786150348663422988) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476787339) (lf 3424599) (lf 1044931877553291312) (lf 11476787339)) (node (lf 103915728511141) (lf 1144037461258649696) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679563) (lf 1008923971792142422) (lf 1679563) (lf 1679563)) (node (lf 2056363) (lf 96767089967126) (lf 2056363) (lf 2056363))) (node (node (lf 10256632912558071889926) (lf 3359103) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3959857203) (lf 1008901981559586862) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 15571116136) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 127555160834096) (lf 2056419) (lf 2056419))) (node (node (lf 88521357582479) (lf 1736711) (lf 88521357582479) (lf 88521357582479)) (node (lf 9076626847213796245654) (lf 1026920778115612726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 140754334122032) (lf 52232909840411) (lf 52232909840411)) (node (lf 139104664527037) (lf 8560181045397803286550) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597579) (lf 3522863) (lf 7674674288259443916838) (lf 1597579)) (node (lf 3288670245) (lf 1144040758250029158) (lf 3288670245) (lf 3288670245)) (node (lf 5033730115) (lf 139654889193596) (lf 5033730115) (lf 5033730115)) (node (lf 131407143297191) (lf 140746884349964) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13758734477) (lf 3408225) (lf 1153049060304551992) (lf 13758734477)) (node (lf 1433647) (lf 8486322023603420708908) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 9298194964217533874272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676909) (lf 10335518746) (lf 15906676909) (lf 15906676909))) (node (node (lf 7896026205551422750854) (lf 10604306552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 139650057355316) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1022407285701640218) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 127556100358206) (lf 16980549813) (lf 16980549813))) (node (node (lf 158336117121048) (lf 15435874309) (lf 158336117121048) (lf 158336117121048)) (node (lf 101717040857240) (lf 963886880972783674) (lf 101717040857240) (lf 101717040857240)) (node (lf 1567305453124927564) (lf 1022435876628267088) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 9445881521099734106302) (lf 1153035864151556122) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 581639) (lf 3277113) (lf 7305739412282139934768) (lf 581639)) (node (lf 8560118009301034123428) (lf 1008908581716361274) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907840311491) (lf 9298185946023162839116) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642281) (lf 6124994650483552600078) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3359083) (lf 8560226107782356140102) (lf 1187857)) (node (lf 105015240155279) (lf 918828890037256236) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027648652) (lf 15234875406) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718383) (lf 127554087092256) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738707987) (lf 1135002772669693998) (lf 50031738707987) (lf 50031738707987)) (node (lf 1098981675520925874) (lf 1026919678603984948) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1108004270019068102) (lf 1022435873407041568) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114783975) (lf 17181638744) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013887651) (lf 981896877879017548) (lf 12013887651) (lf 12013887651)) (node (lf 105015911276699) (lf 13691125836) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555735073) (lf 17181925470) (lf 53332555735073) (lf 53332555735073)) (node (lf 3547567) (lf 7969786161343779700768) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187973) (lf 3342661) (lf 7674728336952530599984) (lf 1187973)) (node (lf 1417261) (lf 119860995801178) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 1135026967092887642) (lf 15503909063) (lf 15503909063)) (node (lf 811083) (lf 792711606051405838) (lf 811083) (lf 811083))) (node (node (lf 11879456909) (lf 3252619) (lf 140751984623704) (lf 11879456909)) (node (lf 62125695688745) (lf 119858445107246) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192781) (lf 15234940950) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 108862791794726) (lf 974947) (lf 974947))) (node (node (lf 120407194820747) (lf 1035927978779656246) (lf 120407194820747) (lf 120407194820747)) (node (lf 101717107957911) (lf 126456051843126) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509781) (lf 140754334023716) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007707) (lf 1153009475603660822) (lf 1007707) (lf 1007707))) (node (node (lf 125905692598437) (lf 1008923973335646294) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021045) (lf 126458199326806) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 118756651761676) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 8560181050895361425440) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 7231952429390097743908) (lf 548883)) (node (lf 127005875298467) (lf 1035951068523839584) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551866527) (lf 15301804132) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 1153022669072302092) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 1153024871048380472) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 1144040759793533030) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663171) (lf 8486511200076538052698) (lf 1663171) (lf 1663171)) (node (lf 7584194661) (lf 114359276273686) (lf 7584194661) (lf 7584194661))) (node (node (lf 118207768879251) (lf 3473791) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840803) (lf 100067638165556) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 1022405086409916438) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 114361557975096) (lf 1859763) (lf 1859763))) (node (node (lf 105014032031895) (lf 14362001415) (lf 105014032031895) (lf 105014032031895)) (node (lf 66524279136309) (lf 112162668904506) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 101161714303032) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910140) (lf 140747555438614) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 7674701309857208188966) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 138547525812344) (lf 7046832169) (lf 7046832169)) (node (lf 14161584323) (lf 1026937276964044876) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 87970459942926) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961448974183116652550) (lf 3514795) (lf 1153040264614051902) (lf 9961448974183116652550)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 1135032458745413732) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 90170691190816) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5972893719) (lf 11543814188) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 8486421107193269551156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1022431474957811738) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 127556503011396) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10805829777) (lf 1106032) (lf 10805829777) (lf 10805829777)) (node (lf 34638710399003) (lf 1144030866067931194) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451415) (lf 140752723771472) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304359002337) (lf 7305649331493499338784) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1630343) (lf 3440955) (lf 828759094768107568) (lf 1630343)) (node (lf 3020251147) (lf 14631026778) (lf 3020251147) (lf 3020251147)) (node (lf 1026932878448541828) (lf 1135019264605880396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108541542568) (lf 6493974567954688507918) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5435957263) (lf 3285391) (lf 140750776680518) (lf 5435957263)) (node (lf 96218744414351) (lf 1035922480349102124) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027382927) (lf 1022407284896333838) (lf 14027382927) (lf 14027382927)) (node (lf 62129722499121) (lf 101166076067876) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671579283) (lf 12080701492) (lf 10671579283) (lf 10671579283)) (node (lf 1499191) (lf 1144013269855240244) (lf 1499191) (lf 1499191)) (node (lf 1108004270018969750) (lf 124805307940896) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577781943) (lf 15570108510) (lf 16577781943) (lf 16577781943))) (node (node (lf 55528894341157) (lf 1035940073541779532) (lf 55528894341157) (lf 55528894341157)) (node (lf 9224227824150619963546) (lf 14363033686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600517664) (lf 5534662810227242549260) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227913) (lf 1153018272367902752) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384593) (lf 3260743) (lf 7674737344151785357360) (lf 1384593)) (node (lf 33538393350157) (lf 981902377114878038) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286983) (lf 1035953272848695396) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 1153025967741452302) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 3449251) (lf 17180639324) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 11677859886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396716473473078722576) (lf 15235072038) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 811059) (lf 11140841510) (lf 811059) (lf 811059))) (node (node (lf 12684894363) (lf 1135007170581987382) (lf 12684894363) (lf 12684894363)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687700) (lf 1022435873809694758) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056411) (lf 7305658333195195957270) (lf 2056411) (lf 2056411))) (node (node (lf 8412490009117514285188) (lf 117656804786262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058221) (lf 139652339056726) (lf 12685058221) (lf 12685058221)) (node (lf 1892579) (lf 6789077436038792790028) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 8560226086891635212320) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 936838888621211684) (lf 1335429)) (node (lf 8486322021408760414342) (lf 1035953267547095140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551768223) (lf 15436021862) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731273252903) (lf 1153029266142167052) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270128132100) (lf 3440987) (lf 7969930289725995352120) (lf 9887797121270128132100)) (node (lf 130303739076749) (lf 6715425585324827770924) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504331) (lf 9298185953719744233562) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 17181098006) (lf 8389501029) (lf 8389501029))) (node (node (lf 100615985488019) (lf 1294469) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170915) (lf 117659824472116) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 1022425977131155478) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389599349) (lf 127555697705016) (lf 8389599349) (lf 8389599349))) (node (node (lf 720663361889681550) (lf 14630469639) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 66524279119897) (lf 123157785346106) (lf 66524279119897) (lf 66524279119897)) (node (lf 137453652033690) (lf 1022425980218163268) (lf 137453652033690) (lf 137453652033690)) (node (lf 14093884496544902529086) (lf 7231844337501482516506) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 565253) (lf 3473717) (lf 1153040263003439142) (lf 565253)) (node (lf 12416524455) (lf 11678236718) (lf 12416524455) (lf 12416524455)) (node (lf 8338874188302428700867) (lf 8486466156383682871372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 101164599672846) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96217938927759) (lf 3457381) (lf 8560181070686570725444) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 126455380754476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 15234859020) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 103364830920736) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 94566926385196) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447603) (lf 1026937275353432116) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151126) (lf 140754333941786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 127556637229126) (lf 8121147479) (lf 8121147479))) (node (node (lf 1008894837821472912) (lf 16912523388) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 94905178115550791936065562) (lf 8486529196882861523002) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690051161) (lf 1044959922616074328) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304291885280) (lf 7305658338692754096160) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 335889) (lf 3277117) (lf 7674692308155511570480) (lf 335889)) (node (lf 12550774955) (lf 1294448) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 117661972168790) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 1153009475066789902) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 3457393) (lf 1153040265822011472) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 8486322024702932336686) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855844004038) (lf 1022425976594284558) (lf 130855844004038) (lf 130855844004038)) (node (lf 111225344864161882050265136) (lf 114360215797796) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12550627475) (lf 1135006071070359604) (lf 12550627475) (lf 12550627475)) (node (lf 34638441930775) (lf 837769593765707830) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 140754333990944) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466164312) (lf 6493974572352735019030) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274414894044227608580) (lf 1144026464464650316) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 33539064504365) (lf 15436775526) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622460577) (lf 1152999579327774732) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178765) (lf 1153022670414479392) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006739467) (lf 3391821) (lf 8560226095687728234544) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 1008926173902405722) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 126458065256550) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 78071634558990) (lf 1941675) (lf 1941675))) (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (node (lf 797232803100295312) (lf 963886880167477294) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085556881) (lf 15235252284) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056437) (lf 103365904662576) (lf 2056437) (lf 2056437))) (node (node (lf 10738679948) (lf 12482723847) (lf 10738679948) (lf 10738679948)) (node (lf 105015642841239) (lf 1026937275487649846) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866671256) (lf 1022425978875985968) (lf 123159866671256) (lf 123159866671256)) (node (lf 14020088513050675347548) (lf 792716004097916950) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368103) (lf 1135024762902249558) (lf 1368103) (lf 1368103)) (node (lf 1135011022429913260) (lf 14630649946) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731139018789) (lf 720652912367501324) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293463) (lf 1153040262600785952) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 548869) (lf 3178785) (lf 140748226543648) (lf 548869)) (node (lf 88859811120682653817520134) (lf 119855693824090) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216672815) (lf 126458870415456) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307766132933) (lf 6789194529629104635916) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11476770955) (lf 3260753) (lf 96763332231216) (lf 11476770955)) (node (lf 103915460059301) (lf 1026943870946803808) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107537483) (lf 139652204839032) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 87970996813846) (lf 1859787) (lf 1859787))) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (node (lf 97318323159184) (lf 9371909855430677545006) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107586627) (lf 15235481688) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 118759067680816) (lf 2023651) (lf 2023651))) (node (node (lf 88521357615255) (lf 13691314252) (lf 88521357615255) (lf 88521357615255)) (node (lf 7010591510958326464662) (lf 1008906379606097974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278171) (lf 124806381682736) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224719085) (lf 1153022669743390742) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597575) (lf 3408175) (lf 792724800056721446) (lf 1597575)) (node (lf 3288670247) (lf 126452763656294) (lf 3288670247) (lf 3288670247)) (node (lf 1144019320927797406) (lf 17046683760) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 131407277777063) (lf 972854491500707852) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552835723) (lf 3277151) (lf 140749837140024) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 7896026213243641315372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140365) (lf 1026943867859796064) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 101165404979226) (lf 7315497005) (lf 7315497005))) (node (node (lf 7895918115861830975622) (lf 123155906601056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 12080513076) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070630109380) (lf 1044959918186889238) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7852564533) (lf 17181409340) (lf 7852564533) (lf 7852564533))) (node (node (lf 1318945) (lf 15033491552) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 138550948364346) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725987057755) (lf 1022435875957178438) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304358953151) (lf 1153022670011826202) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 122887) (lf 3178809) (lf 1153049059096592422) (lf 122887)) (node (lf 12416589993) (lf 12215107638) (lf 12416589993) (lf 12416589993)) (node (lf 11953940559313576148996) (lf 8486511192379956658252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227497) (lf 9530228750) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11745222795) (lf 3424615) (lf 1044942872669552708) (lf 11745222795)) (node (lf 97318524510351) (lf 8043699245025388494892) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 124803965747212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 118757993938976) (lf 1958119) (lf 1958119))) (node (node (lf 14564139161) (lf 11678048302) (lf 14564139161) (lf 14564139161)) (node (lf 134702591025317) (lf 8265123228703135580212) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1022424878290599968) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 127557308317776) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013838499) (lf 17046683655) (lf 12013838499) (lf 12013838499)) (node (lf 103916399648923) (lf 123158993305676) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332689952801) (lf 17181925468) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260675) (lf 6936768493214165762080) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1187975) (lf 3195205) (lf 855780692532379696) (lf 1187975)) (node (lf 12550758563) (lf 981896879556739148) (lf 12550758563) (lf 12550758563)) (node (lf 14430036163) (lf 1035947775290556506) (lf 14430036163) (lf 14430036163)) (node (lf 1007727) (lf 7231916388498450808846) (lf 1007727) (lf 1007727))) (node (node (lf 11879456911) (lf 3424627) (lf 140751447769168) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 112161863598126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855441318030) (lf 1044959917650018318) (lf 130855441318030) (lf 130855441318030)) (node (lf 958563) (lf 17181212708) (lf 958563) (lf 958563))) (node (node (lf 102815008776339) (lf 963870381587218437) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123407855638) (lf 119858981978166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769369) (lf 124805576376356) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496542763149099064) (lf 7674566193072293806102) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 125905692565667) (lf 138552693284988) (lf 125905692565667) (lf 125905692565667)) (node (lf 1423205656064065580) (lf 119861129461846) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 140752589553824) (lf 101164465455116) (lf 140752589553824) (lf 140752589553824)) (node (lf 3326221) (lf 882793494203629600) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3326241) (lf 792723700545093668) (lf 155659)) (node (lf 100617059377319) (lf 1144034161046044762) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866551) (lf 139653010145376) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307497435301) (lf 792710506405560332) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13624270987) (lf 3490135) (lf 140749300285488) (lf 13624270987)) (node (lf 97318390243469) (lf 1035953269224816740) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 8486529212276024311894) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 101165136543766) (lf 1663147) (lf 1663147))) (node (node (lf 10256777027746147745798) (lf 3383707) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3557187619) (lf 9371954891426951331886) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 16846225512) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 17181311024) (lf 2056403) (lf 2056403))) (node (node (lf 105014166282391) (lf 1736839) (lf 105014166282391) (lf 105014166282391)) (node (lf 9076653869361651826838) (lf 1035927977370370102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1022431476971077688) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975724) (lf 8560262110191096102934) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1335443) (lf 3211569) (lf 8560118003799113007142) (lf 1335443)) (node (lf 3825541157) (lf 138547391594608) (lf 3825541157) (lf 3825541157)) (node (lf 5570601027) (lf 963886882180743244) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394310) (lf 140746884366348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 1153040264479834172) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 102266124582956) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827885064449117683724) (lf 1144037459111051360) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484301) (lf 10335535130) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 139648581017726) (lf 1253401) (lf 1253401)) (node (lf 33538930286643) (lf 8043699249423435006004) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 1022408385213284378) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443547861) (lf 17181425726) (lf 16443547861) (lf 16443547861))) (node (node (lf 158336117121040) (lf 15436128358) (lf 158336117121040) (lf 158336117121040)) (node (lf 101717040758936) (lf 981901279482298426) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332690034775) (lf 124808529150032) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153061709118619838) (lf 1153049058291286042) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1171591) (lf 3309881) (lf 7674674293757002055728) (lf 1171591)) (node (lf 1400875) (lf 13691502668) (lf 1400875) (lf 1400875)) (node (lf 125908377182403) (lf 1035940071998275660) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608659625) (lf 6493929531958414721038) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1140973581) (lf 3391851) (lf 1153035867104346182) (lf 1140973581)) (node (lf 131404458762415) (lf 1144030865128407084) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027415751) (lf 1022399588314824718) (lf 14027415751) (lf 14027415751)) (node (lf 1958063) (lf 17181179936) (lf 1958063) (lf 1958063))) (node (node (lf 50031738707979) (lf 12080021509) (lf 50031738707979) (lf 50031738707979)) (node (lf 1098979476296319140) (lf 9298185932829023305780) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 972895731106496662) (lf 87967574753312) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114783959) (lf 770140) (lf 17114783959) (lf 17114783959))) (node (node (lf 8338730055520019054755) (lf 1008918475643289676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911211163) (lf 13691191372) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 140753059471464) (lf 53332287299617) (lf 53332287299617)) (node (lf 3383707) (lf 792721501521838112) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3162439) (lf 882802290162434096) (lf 1253509)) (node (lf 26941055131661) (lf 123159530684512) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035945575395639430) (lf 1026943874570682464) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811051) (lf 8560081961807954444302) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 3375481) (lf 140751984640088) (lf 14026940557)) (node (lf 62125695688721) (lf 123156980039726) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 15234973722) (lf 62127843418129) (lf 62127843418129)) (node (lf 974931) (lf 114360350015526) (lf 974931) (lf 974931))) (node (node (lf 120409073901723) (lf 1035927978913873974) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 12214730806) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764505) (lf 1022413883576811558) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007675) (lf 6789140491931134230550) (lf 1007675) (lf 1007675))) (node (node (lf 125906229469349) (lf 1026938371710943318) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685107373) (lf 14362214486) (lf 12685107373) (lf 12685107373)) (node (lf 811075) (lf 9395994636) (lf 811075) (lf 811075)) (node (lf 3260687) (lf 7969930276531855818784) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 8560118002699601379364) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1035951068658057312) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015642808479) (lf 138553766936676) (lf 105015642808479) (lf 105015642808479)) (node (lf 9003056068993060733092) (lf 1153024868095590412) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3293529) (lf 7674701319752812838968) (lf 1155085)) (node (lf 130304007577741) (lf 95669054717996) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794251) (lf 1008926170815397978) (lf 1794251) (lf 1794251)) (node (lf 8389533805) (lf 118757322850326) (lf 8389533805) (lf 8389533805))) (node (node (lf 100615985504407) (lf 3506559) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840787) (lf 102266661453876) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 1022407285433204758) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 118759604551736) (lf 1728691) (lf 1728691))) (node (node (lf 105014032031887) (lf 14362402902) (lf 105014032031887) (lf 105014032031887)) (node (lf 66524279136297) (lf 14228602938) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584816600607743361050) (lf 1044959920468590648) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1139548161054703804) (lf 1044917583902130198) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1089541) (lf 3375413) (lf 7969849215037097885734) (lf 1089541)) (node (lf 7046897705) (lf 139646903238776) (lf 7046897705) (lf 7046897705)) (node (lf 13624729795) (lf 1035944476218802252) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 90169483231246) (lf 1908841) (lf 1908841))) (node (node (lf 1215997189231337478) (lf 3375461) (lf 140750239793214) (lf 1215997189231337478)) (node (lf 34637904994319) (lf 119858310889516) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082829) (lf 1135033558257041510) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 91270202834976) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 11543085063) (lf 3825475609) (lf 3825475609)) (node (lf 11363716799950966136882) (lf 918833287546896436) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 52232641470535) (lf 84669039869978) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 17181474884) (lf 2023543) (lf 2023543))) (node (node (lf 15100813471) (lf 1089656) (lf 15100813471) (lf 15100813471)) (node (lf 94905178124558541550665770) (lf 8265105217603160948794) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1576329145255452762) (lf 140754334384208) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 141304291885280) (lf 7674584212968361459744) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 139271) (lf 3473723) (lf 8560118009296671146032) (lf 139271)) (node (lf 3959808043) (lf 15033679968) (lf 3959808043) (lf 3959808043)) (node (lf 1026937276495052932) (lf 981902380738756694) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638249640) (lf 6789122473134578204686) (lf 15638249640) (lf 15638249640))) (node (node (lf 2214731789) (lf 3375473) (lf 1153049061244076102) (lf 2214731789)) (node (lf 105015105904783) (lf 98967723868206) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040730767) (lf 1022408384407977998) (lf 16040730767) (lf 16040730767)) (node (lf 62129454063665) (lf 104464611000356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671579275) (lf 918833288956182580) (lf 10671579275) (lf 10671579275)) (node (lf 31339772796967) (lf 102266795671606) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 1044959918857977888) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577650871) (lf 2097246) (lf 16577650871) (lf 16577650871))) (node (node (lf 88253503491431971867082756) (lf 112159112429644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9224218816401005428890) (lf 14631469146) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600452128) (lf 5903597691702104670220) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3260681) (lf 7674674284960909033504) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384601) (lf 3293511) (lf 8560181059691454447664) (lf 1384601)) (node (lf 33538124849165) (lf 1008923974879150166) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028807) (lf 125358553563236) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 1153030365788028942) (lf 1941731) (lf 1941731))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 140753058463836) (lf 7674638256168252850316)) (node (lf 11216124826914795094032) (lf 11677925422) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101206733) (lf 15235153968) (lf 15101206733) (lf 15101206733)) (node (lf 679987) (lf 127554489745446) (lf 679987) (lf 679987))) (node (node (lf 12684845197) (lf 1135007170716205110) (lf 12684845197) (lf 12684845197)) (node (lf 135802102669479) (lf 8486421108292781178934) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905638552) (lf 124805710594086) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2056379) (lf 7674593214670058078230) (lf 2056379) (lf 2056379))) (node (node (lf 8412526037914533249156) (lf 117656670634070) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905971885) (lf 123159932829786) (lf 139100905971885) (lf 139100905971885)) (node (lf 1859779) (lf 6493974566855176880140) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 1153035864554209312) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 936838888755429412) (lf 1597573)) (node (lf 8486322024707362447494) (lf 1035953267681312868) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 860289795624386718) (lf 138553901154406) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563847118798918) (lf 1153030365653811212) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797121270329483268) (lf 3473755) (lf 936849883737489464) (lf 9887797121270329483268)) (node (lf 130304812884109) (lf 98967589650476) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 1144034160576168026) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 87971265249306) (lf 7315693645) (lf 7315693645))) (node (node (lf 118208171532435) (lf 1294343) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170899) (lf 119858847760436) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 1022431474689376278) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131109) (lf 17181376568) (lf 8121131109) (lf 8121131109))) (node (node (lf 855771900802187414) (lf 14630838362) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11511025036863824265240) (lf 125356808634426) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 137453651968154) (lf 1022431477776384068) (lf 137453651968154) (lf 137453651968154)) (node (lf 14093884496544902398014) (lf 6494001596149522546714) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1155205) (lf 3522869) (lf 91265774092326) (lf 1155205)) (node (lf 15637749927) (lf 116559910780974) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 8265123241897275113548) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 107761669537806) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10671497359) (lf 3506533) (lf 936856480941473860) (lf 10671497359)) (node (lf 91277957943850287122169870) (lf 11543642156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 1022405085738827788) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 104464342564896) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 94566926450732) (lf 12416393367) (lf 12416393367)) (node (lf 101716973740197) (lf 116560313057332) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 1022407286104293408) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 17181491270) (lf 8121147447) (lf 8121147447))) (node (node (lf 1335331) (lf 16912449543) (lf 1335331) (lf 1335331)) (node (lf 94905178124557991190806554) (lf 1144016568390189114) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690051153) (lf 15234482268) (lf 53332690051153) (lf 53332690051153)) (node (lf 17249059040) (lf 7674593220167616217120) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 598033) (lf 3309885) (lf 846773493143404592) (lf 598033)) (node (lf 11611234443) (lf 1294456) (lf 11611234443) (lf 11611234443)) (node (lf 56630687883331) (lf 117661972234326) (lf 56630687883331) (lf 56630687883331)) (node (lf 1007725) (lf 6493992582353198022670) (lf 1007725) (lf 1007725))) (node (node (lf 5436088337) (lf 3482023) (lf 114355518275664) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 819750797209681966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114362766901390) (lf 1022431474152505358) (lf 114362766901390) (lf 114362766901390)) (node (lf 13577312605488510795824) (lf 118758262374436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698111123) (lf 837769595174993974) (lf 14698111123) (lf 14698111123)) (node (lf 31339772698647) (lf 837769594302578742) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 1022408385884373028) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466164280) (lf 6789122477532624715798) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 95119098552483) (lf 119860995596378) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860085) (lf 1736816) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345441441) (lf 82472767504396) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195149) (lf 1153025968949411872) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1812045835) (lf 3457357) (lf 1153035865627951152) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 1026940572411920474) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973352521) (lf 1135033564162654310) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 140747018567694) (lf 1958115) (lf 1958115))) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409704) (lf 116559910404142) (lf 97318457409704) (lf 97318457409704)) (node (lf 123159329734800) (lf 15235317828) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007267) (lf 104465416306736) (lf 2007267) (lf 2007267))) (node (node (lf 12617777306) (lf 12483354682) (lf 12617777306) (lf 12617777306)) (node (lf 100617327796375) (lf 1035944474742407222) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1022431476434206768) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 6936804516513626652694) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 56628003282983) (lf 1144031962022789206) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 14630715482) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 8560009903114404757516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326231) (lf 87967239208992) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90119) (lf 3211553) (lf 1153049058693939232) (lf 90119)) (node (lf 88859811120685952419553286) (lf 119855828041818) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1432179320012849198) (lf 15033303136) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 130307766132901) (lf 7231916387398939181068) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13624254603) (lf 3342673) (lf 1044931877553274928) (lf 13624254603)) (node (lf 95119232770189) (lf 1035951070201561184) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107521091) (lf 981902374027870294) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 90170020102166) (lf 1859755) (lf 1859755))) (node (node (lf 945853788618670227) (lf 3506557) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1466419) (lf 981880383795314734) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 1859676) (lf 14430150867) (lf 14430150867)) (node (lf 2023635) (lf 11811913776) (lf 2023635) (lf 2023635))) (node (node (lf 88521357615247) (lf 1736709) (lf 88521357615247) (lf 88521357615247)) (node (lf 9076653869361651925158) (lf 9371954895824997842998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 1044959919931719728) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224719037) (lf 1153024868766679062) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1204363) (lf 3440943) (lf 792724800190939174) (lf 1204363)) (node (lf 3825541159) (lf 1135033558995271782) (lf 3825541159) (lf 3825541159)) (node (lf 1597507) (lf 16912449656) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 8560262104693537964044) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11611021453) (lf 3318163) (lf 1044936275599802424) (lf 11611021453)) (node (lf 8707709974640019669132) (lf 8043600165833586163756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 9298185957018279116896) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484325) (lf 107762474844186) (lf 16980484325) (lf 16980484325))) (node (node (lf 7896026202252887867526) (lf 125354929872996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824083) (lf 12080578612) (lf 12550824083) (lf 12550824083)) (node (lf 134154714497220) (lf 140747555495958) (lf 134154714497220) (lf 134154714497220)) (node (lf 16980549861) (lf 114361960628286) (lf 16980549861) (lf 16980549861))) (node (node (lf 158331889188880) (lf 15301910628) (lf 158331889188880) (lf 158331889188880)) (node (lf 833265998702641304) (lf 139650460008506) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725718605901) (lf 124807858077766) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358887615) (lf 7674737332057157451802) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 188423) (lf 3211577) (lf 7010591507102250238000) (lf 188423)) (node (lf 15637815465) (lf 1026920781202620470) (lf 15637815465) (lf 15637815465)) (node (lf 11953940561512800755716) (lf 1008918474234003532) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500738601) (lf 127552879132686) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11745353871) (lf 3457383) (lf 140750642446404) (lf 11745353871)) (node (lf 105015240155303) (lf 8265060173910305767468) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062963875027697804) (lf 1044959917515800588) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911023) (lf 10738171936) (lf 16040911023) (lf 16040911023))) (node (node (lf 972878685320454294) (lf 1035923580867362862) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 846777897163571364) (lf 981883682330198068) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441649815) (lf 1022425977802244128) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 17181573200) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476983971) (lf 17046757502) (lf 11476983971) (lf 11476983971)) (node (lf 103916399583387) (lf 125358016593996) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 127558583386206) (lf 53332555800657) (lf 53332555800657)) (node (lf 3416479) (lf 7231916398394055458848) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3227973) (lf 8560145030894435418160) (lf 1253511)) (node (lf 12550758539) (lf 1008918477321011276) (lf 12550758539) (lf 12550758539)) (node (lf 15503777987) (lf 119860995424346) (lf 15503777987) (lf 15503777987)) (node (lf 909387) (lf 7674638246268285353998) (lf 909387) (lf 909387))) (node (node (lf 14026940559) (lf 3473779) (lf 1153049061915164752) (lf 14026940559)) (node (lf 1450033) (lf 14228504622) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 140752723230734) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 96768163708966) (lf 958547) (lf 958547))) (node (node (lf 120407194820755) (lf 963870384741597238) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104730988573316399126) (lf 123157516910646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438467608) (lf 1044959919126413348) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1024123) (lf 720658409925640214) (lf 1024123) (lf 1024123))) (node (node (lf 125906229436579) (lf 139652204896382) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399665325) (lf 123159664394326) (lf 103916399665325) (lf 103916399665325)) (node (lf 1153045214162190496) (lf 107761535320076) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162383) (lf 8560172043696106668064) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3178789) (lf 8560081973902582349860) (lf 548875)) (node (lf 100617059360931) (lf 1026943869269082208) (lf 100617059360931) (lf 100617059360931)) (node (lf 105015911243935) (lf 126459138850916) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229124) (lf 792710506539778060) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476885643) (lf 3178841) (lf 1153049059767681072) (lf 11476885643)) (node (lf 130304007577765) (lf 125354929750116) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698520779) (lf 9371981935014948159574) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 107762206408726) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84023517546404981246148614) (lf 3408255) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 1035923579323858990) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 2097403) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 107764488110136) (lf 2056371) (lf 2056371))) (node (node (lf 105014166282383) (lf 14362001413) (lf 105014166282383) (lf 105014166282383)) (node (lf 9076653868811560468630) (lf 1035927977907241014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 101161714286648) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513900345131196) (lf 82469681070102) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3244337) (lf 1153022670817132582) (lf 1597587)) (node (lf 7046766629) (lf 139646903238768) (lf 7046766629) (lf 7046766629)) (node (lf 13356277955) (lf 981901280690257996) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1153049057351761932) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171471) (lf 3473761) (lf 140750105575484) (lf 1171471)) (node (lf 26941189349391) (lf 112161729380396) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 1035953266674679908) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484269) (lf 127553684439066) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797335) (lf 139648581034110) (lf 2214797335) (lf 2214797335)) (node (lf 31339638579237) (lf 8265060178308352278580) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232775721031) (lf 1022421579353014298) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443547829) (lf 108864805060676) (lf 16443547829) (lf 16443547829))) (node (node (lf 1297089471455625232) (lf 15436144742) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 101716906541208) (lf 116560715776058) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701915) (lf 124808529166416) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153061709118554302) (lf 6493992592248802672672) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1237127) (lf 3359035) (lf 7969822198936891752496) (lf 1237127)) (node (lf 3154485291) (lf 1736862) (lf 3154485291) (lf 3154485291)) (node (lf 125908377247941) (lf 1035940072535146572) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638249700) (lf 7674521152677973508110) (lf 15638249700) (lf 15638249700))) (node (node (lf 2214731791) (lf 3441003) (lf 1044943972181180486) (lf 2214731791)) (node (lf 131403519221903) (lf 1008900882047959084) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027415695) (lf 1022401787338113038) (lf 14027415695) (lf 14027415695)) (node (lf 62129856913457) (lf 91270471270436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1270046982567772170) (lf 12080685108) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1098981675319574692) (lf 9371972909123995729972) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108004270019068054) (lf 124805307924512) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783927) (lf 15570108508) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 1026932874152804428) (lf 1351717) (lf 1351717)) (node (lf 9224227824150620029098) (lf 138552156323916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600517712) (lf 140754334580840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 792721501656055840) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3211591) (lf 882802290296651824) (lf 1384581)) (node (lf 33538393350181) (lf 14228373616) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 1035951073825439840) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 1153018271159943182) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 3408249) (lf 1153049062452035672) (lf 11879587985)) (node (lf 62125695672361) (lf 125356003328046) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 15235022880) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 118758396592166) (lf 974899) (lf 974899))) (node (node (lf 8043618172539877081226) (lf 100064618741814) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015777091735) (lf 12214796342) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509721) (lf 1022424878693253158) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072827) (lf 7305649325995941199894) (lf 2072827) (lf 2072827))) (node (node (lf 125906229502117) (lf 1035945570965700694) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021037) (lf 14362280022) (lf 139100906021037) (lf 139100906021037)) (node (lf 811043) (lf 127552744914956) (lf 811043) (lf 811043)) (node (lf 3293455) (lf 936836689597956128) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1153024869706203172) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1135030260460388448) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551833775) (lf 139653278580836) (lf 140200551833775) (lf 140200551833775)) (node (lf 9003074083391570215076) (lf 1153025967607234572) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 8560172056890246201400) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 783720900679024684) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 8486529214475047567450) (lf 1663115) (lf 1663115)) (node (lf 7584194637) (lf 10067083286) (lf 7584194637) (lf 7584194637))) (node (node (lf 118208171548823) (lf 3539327) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282405043) (lf 112162266251316) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 1022408384944848918) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 12348784696) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014031999119) (lf 14630469637) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524279136281) (lf 117660227125306) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825607806998102042) (lf 1044959920737026108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089087) (lf 1153049058022850582) (lf 2089087) (lf 2089087)))) (node (node (node (lf 106501) (lf 3391797) (lf 8560181054193896308774) (lf 106501)) (node (lf 11342766245) (lf 11544018988) (lf 11342766245) (lf 11342766245)) (node (lf 14161600707) (lf 116561923735628) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 91268994875406) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 96216999387275) (lf 3391845) (lf 1153049060707205182) (lf 96216999387275)) (node (lf 34637770711055) (lf 123156845821996) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 1144040757646000230) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 96767761055776) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 11543830572) (lf 5972959257) (lf 5972959257)) (node (lf 11363716797751741530148) (lf 918833288083767348) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232641372183) (lf 124804905287706) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 114362497499206) (lf 8523817079) (lf 8523817079))) (node (node (lf 15100813465) (lf 1106040) (lf 15100813465) (lf 15100813465)) (node (lf 94905178124558541550665754) (lf 1008908578629353530) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1576329145255452758) (lf 124809066020952) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 17249059068) (lf 738678305993293856) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 335879) (lf 3506491) (lf 1153022671488221232) (lf 335879)) (node (lf 11745468587) (lf 15302115428) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 1026938377012543574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638233256) (lf 7674566188674247294990) (lf 15638233256) (lf 15638233256))) (node (node (lf 3288473613) (lf 3408241) (lf 972891874896052304) (lf 3288473613)) (node (lf 105015105872015) (lf 100067235512366) (lf 105015105872015) (lf 105015105872015)) (node (lf 13624729743) (lf 1022413881966198798) (lf 13624729743) (lf 13624729743)) (node (lf 13577312605488510992464) (lf 107763145932836) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12550660251) (lf 963869285229969460) (lf 12550660251) (lf 12550660251)) (node (lf 31339772796951) (lf 8043618185729653817398) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 140748226584608) (lf 1777753) (lf 1777753)) (node (lf 66528306077753) (lf 17181769832) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274378863047984037892) (lf 112159112495180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227823600260169882) (lf 15034122336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738332016672) (lf 6493893502061884063756) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3293449) (lf 828750298540867616) (lf 3293449) (lf 3293449)))) (node (node (node (lf 756688309946728580) (lf 3342663) (lf 936845485690978352) (lf 756688309946728580)) (node (lf 90673421238059478307651620) (lf 1026938373388664918) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416069) (lf 125358553628772) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 1153035863346249742) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 3506553) (lf 140753058463838) (lf 1204243)) (node (lf 97318524526761) (lf 138550143057966) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432081) (lf 15235219512) (lf 14027432081) (lf 14027432081)) (node (lf 111830139851395718072385586) (lf 17181229094) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684894349) (lf 12482723845) (lf 12684894349) (lf 12684894349)) (node (lf 135802102669463) (lf 9298077847537477845046) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311374647448) (lf 1044959919260631078) (lf 119311374647448) (lf 119311374647448)) (node (lf 2072701) (lf 6789194535126662774806) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 117656804851798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091061) (lf 125358956118106) (lf 16980091061) (lf 16980091061)) (node (lf 1859747) (lf 6789122472035066576908) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 972865486616985632) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1153035864822644772) (lf 1138823)) (node (lf 8486322024707295297670) (lf 125353251962980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1144019321196298414) (lf 139653412798566) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108203214782563847118798886) (lf 936825694615896076) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9731940491) (lf 3490139) (lf 1153040264211398712) (lf 9731940491)) (node (lf 6936768500368374268044) (lf 6863008545114027376684) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 1135026961187274842) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 90170288537626) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782145171) (lf 1294471) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 123157382692916) (lf 12550856883) (lf 12550856883)) (node (lf 1098997070630109380) (lf 1022435872735952918) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131061) (lf 107764756545596) (lf 8121131061) (lf 8121131061))) (node (node (lf 855771900802187406) (lf 15033171973) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11511308765289750364184) (lf 126456320278586) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1126020317460381850) (lf 1044959921273897028) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544365527102) (lf 6789194537325686030362) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1351813) (lf 3408183) (lf 140748629180454) (lf 1351813)) (node (lf 11879653541) (lf 1144009973467955246) (lf 11879653541) (lf 11879653541)) (node (lf 55530505183301) (lf 8486484170782192386124) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243881) (lf 114358739402766) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745239183) (lf 3539301) (lf 8560226106682844512324) (lf 11745239183)) (node (lf 91277957943850287122137102) (lf 11543707692) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 792710506875322380) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 107762877497376) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 11677319173) (lf 14563877015) (lf 14563877015)) (node (lf 103915996995749) (lf 116560313122868) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038389123694614) (lf 1022408385615937568) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 118761215164496) (lf 8523800679) (lf 8523800679))) (node (node (lf 2617548835) (lf 16912539772) (lf 2617548835) (lf 2617548835)) (node (lf 105016045559987) (lf 14228750412) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690051105) (lf 127558583386204) (lf 53332690051105) (lf 53332690051105)) (node (lf 17249042656) (lf 8560036935707285307424) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 598041) (lf 3309887) (lf 1153024870511509552) (lf 598041)) (node (lf 11745452195) (lf 16912728188) (lf 11745452195) (lf 11745452195)) (node (lf 12027664485213765386246) (lf 1135024768069632086) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 893003) (lf 738668410522861582) (lf 893003) (lf 893003))) (node (node (lf 5436219409) (lf 3506545) (lf 1044949469739319376) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 102266258800686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074081079438) (lf 1022435872199081998) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13577312605488242360368) (lf 11006607396) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627467) (lf 12214902838) (lf 12550627467) (lf 12550627467)) (node (lf 34638307680279) (lf 112162400469046) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426882121) (lf 1022420480512458788) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466033208) (lf 6936696430122569564182) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99517145063587) (lf 123159530479712) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860077) (lf 1736824) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345375905) (lf 87970325725196) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244301) (lf 7305793446681575456800) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1812062219) (lf 3490125) (lf 972874282710007856) (lf 1812062219)) (node (lf 97318390292645) (lf 119857371545690) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 1144040763417411686) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 140747018584078) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 797232803100295312) (lf 116559910469678) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 15235334214) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 107763951239216) (lf 2007251) (lf 2007251))) (node (node (lf 103364831690892) (lf 918836587491065914) (lf 103364831690892) (lf 103364831690892)) (node (lf 105015642742935) (lf 8486466144289054965814) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189259) (lf 1022435874480783408) (lf 52233044189259) (lf 52233044189259)) (node (lf 14020088513050675216444) (lf 7231952421693516349462) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 56628540203047) (lf 1008926172358901850) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576148527) (lf 138553095848026) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 1153009474932572172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162395) (lf 1044923081460252704) (lf 3162395) (lf 3162395)))))))
set_option maxRecDepth 524288 in
private def p40415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1082933c8c710a94996440926391f61f72930c143142303bc03b4a0f941e284403b525f80c6075c92ec8110fa11f5603187d51125496e44888eb110549660738076a4af051403b51038ede440a294c38f070e03f409e81248a43148437f8528a47b1dcc2ce859b0d0248f292ac437085e147a929c15722270fb48895251864e0c948e451d78ee21b2c8eb524f8eda1004458518d8ee64632926c76f2319492e07781ba911723cc44551b18a121662465c6710dae46c4465501fa18217ec80f52498d7216cc3a091cea48f03cc03b524590c62162463c8dd118d464e3b684012325490e33c867309b617642a6490b9216213c3cdc7690f361bbc1da5241a28e23f291fc6d905ce0b7291ec7070f6148ee33b8673083243ea91cc5010b5a163a91bc0f309f948d6389868ea4671cfc35e8798a4631a14388859ea45f1124019522d848a0eba915c48b098148a624785090b3d489e3ba921f07aa44041928327239548961f887750e521ef43c847ff91f21ffa911c80b24431f54031521f8eea1a34132826721fd4876404884991d6212290dc2430ca9486644a884d914e213229dc5010a7548062b59200a42f1dd420887aea42b18a432947cd8f9a206a909c6b90f3123464688670a4231d343d448ff8eea166c38a83d68f8f1f1c47f520f863e46828d5c76b090a1a848d5520d8f9a23f43be520b84c21a3a904c77504c2104436587b10e120f5a903c0c709c1481622784c0a407055c8f552018a0e153a8ffc7010e2a148a8fec77504c2104436583cf0e121ec28fbc6b123ed47ee2ab8522a3f3096c1f691f781560a9244bc90d112d1e7e3b4879ea3eb11ac87e51f38e521e4289ac775226922c63a1879c91331d9c485890f0f9a1f1c47e889923e51f263e488b0a3e7164c2c8865f0dce1dea8f8c0fd025547be1f682fca3db1ca429151978eea0c7c8cb51eb8eea0c7c20583d0a3d31ee487951e78a16143401951e58eea104c3d84301a30e208a17ec30100e60bf22a9c75502420e3a2a6c5530e0e15328f1c6c10ed21d0c202879aa3c3125c2498032a3bf1da43bd919f23b5477623587510c66139426d82d701ce03228edc7690e7e1af43cd46218bd618828ecc5f30d8a11ac3a88632a35f122c8d751d788221eaa8eac4170f55474e11e82370c2147462f985f70431473e8858798919b1f344658670904b19c415d88cd1202209244fc7c9113d47364808898a397126c24c8032a39312442468032a283450444c51c7812210e40828032a38b0fbc35782a0a38718dc30f51c1918a24428dfc5f50bee00ca8dec90510fb237443e51bb92261e628dcc6d9236f23fc48088d6a36b441446a51b38d32466c36c88232363243446a51af8d6245aa8d6c4850ed246ae48787c71132242c3e688fd0b4e1dec373858ea3531ae48d3c7690f3546962f887270d4e18428d1c0c704c2103c17051a18eaa04841c4519fa30e242a415c7150aa91f2e3e5882a918b23cc462519d84aa0aea8cdc24f05d20aea1d5c3ab0ce146660758302a32f102c1e7519581560a9a8c9c30f0769464612a830f07791e663b48798a31f139c36b518d8e521e3243cc58f095e225c4868878a31705141d75189912e461e48688fc90532374414518580a2085c36391529097018c42587d591a61f528c1c3230e2e04041c451818082021c25b80ac86a300fc11b81c103e90d1e1a3870106a145fe1b883aca2fb23ec403517b81aa069a8bcc319079d45de0918755024943f63a990fca2eb1c2438a854aa2e745cc7e182351fa145ce11882331fb118ae2f9862b0d1d45b60e081f29fd345b47f384771fe53f7e7ef847108de3f827efcfe908ee3f7a8b8c6a90ca10f3616883cd22df071c134516d88fe11ec7f0516b8eea096c34751698d8a459e245868ea2cb003c0008440a2bb01448ae516380a208ec03b5161883a1b2c210515f84620e7275dc1751d75457610d803108d9456e0298076a2b3401c36a8ff4a2af17cc3b8874b0e2d204647d8810a2a708dc8a95155828206ea8a9c0510382086a8a8c2c700a208e410e486d91f221b28a7c1b50bc5453632d86610dee0ed447288f310a5452e28491278ee6449a8a4c0710ae905ae36684e482cf059c0b58032a28f243442751458ed20c3c3a183bd22421e6a8a1d12d0b9d45063e3890ea27f04840d1513d88ca00ca89dc76908061b0412a879f22420ee288cc5e90e4a1a7c88c51398242153a89bc319069d183e2f8860ea26b0f441e987010cf61e52899c7f711d61faa898c7550e2d44be3b9848f0b3d44b688288a8a257112c01951298ee6143c893c4950b3116863b985a0a24b17c42278616a2471c8c35183e10ef9447624784c8a22f1da489148518ed244743e688fd222e21443e3890f22471e743cf86e30cb21df288bc3b70dd2445a890c90f223f2404428511d8ed2213c48583b70dde1e7288dc30b076944660e98602a22f0ee4330877ca22b1da444b88990f9a1f1c47e890f0ef619643cc511384b60f4a888c31f0849443e3b4879d121e1f1c44c84850d4a4434378858e8b43125428785a0a21b1da4360824f0f36442e338890f0757240446643a9875601d41d451098e361a843be5107861e0eea882c90d1215440e3948794a203167c38a83d4a1ff167c28a8517006543f62f986c7042a18ca87dc74f0f6143e603880750609) (ReplayFast.packedGroup 6 0x14042d3928d890a163a944c23f03f14a0e07e8122a4eb143c2cc52498d361e0a91cc55b0eb5477612a83bca3ab091c32a51b38d921ea28d6c88b0a71137634084dca33710bc23651958c721d6a8c8c6c523b9461e01b929ca29b1d9c94451458ed2492243cc76b10f144e602692dca23717c49635107803e49d2294d2bf0a51440617491b2a1ff1dcc87f465d8cba453275dc695235928463ba9100921b10048a249018bd64b4247dc755227123e63b891d491e71dd494f48f18eda446a475c5eb251923a6028928291cf091450848e18ed2461a46ec76b2471236e35d919a91a71ac48ca48d187fe4642458c769116123060b88eba87731db41dc45fd8bd217f230ec5eb0c39075e01c81d683b300e40ec41d580720752221c03b0885110601d8440888b00ec222409b806e026a04bc037012d026601b8098813b00dc04e410f808e043a086c0470219044602381108217011c08540b3808a02ca058c045016102d602280b484070124101420580920812100c0490401111e01d844683b700e40ed42078092081a45bc76d220d1186025846088c7012c231445f8096117a3cec7690f39187e2f5861e90f7240443d48b3920222da3ebc90d0fad222648688c0910b2434444401591a60052434c8d310d11f8646987e09063234c41847ed91a61fb2439c8d3110921c6469887290cf23ac433481791d6205a3fbc8eb0fed218e47588709087218c421483d90c620f2410c86310412236459888c90ff22cc43f48cf91ba234245cc8dd11b5229e47988f0907323cc41c486b91e622e2430c86110d5221e430888690ef218443b485f914e217a42ec8a710b920ce45388329033229c40c4813914e204a3e1c8fb0f85219647d8864900323ec40047c191f21f02451c8f91145205647c88148def23a437b47d991ce1bda3ebc8e10ded19c6467867080c71f6403147d18fae018a3e7c7d100c51f163e78062802b1f1400a47c38f86005242cc85910c6245c3d051c38d6e17ac8e143b58eda0ed21dec76d07790ede3b683b687771db41dd477b8ece1dea3c1c7670f051e063b38780a2131d9c88447a18ed21e822c9c76b0b25165e3b585968b1f1dac2c745918ed616422cac76b0b2917fe2f485fe8c0317a430046038bd2180a8bec04f22f947e635891f8a2271dd488952538eea494a90bc6cb242d48463b89210a2ef013c8bb5185846e46128f9c76f23e5474e2f891d2a38b096c8e251a38d9a468a8f8c04f23e145e63ba9178a2db08dc8b643cd811e0f3296fc2490ca9085e02882168433014410c421b80a2086a10fc051043d11b6029846c8f5b1dc43d647ab8ee21eaa3d7c7710f5d1ea63b887a88f631dc43d850fb8ee243ea10ec051043907ce01f81f28b3b1dcc2ce459b8ee6166a1ebc77507ad16663b985988b3f1dcc2cf51b18ee646c23c8c76f0f2107362fb81cc887717d421d46338be618ca092c04f0249049e02781268257013c0954129809e04a2064c04d019102b601e80ac8247013c09146118be2184230ac5f10c2918c62f986308c5f17cc317462d8be618b20f8c03f03e107e601f81f883eb00fc0fa41f7807e07da229c04108a51146020845088af010422b44558082115222cc04108b10f3e3ba83ce87a31dd41e843d38eea0f4a1eac77507a9448e3b391228c2717c430946178be2185a3cac76f0f291e4e3b787928f1f1dbc3c7478d8ede1e32650c767194148a63b99228a58300fc96052318ee648c28e8c05123a1380e139826f1c051f063e08014a5bb032404592db811a1a3a96ccc2315ee0ba4560443788da17d421b8716a5ab1c5c08392d4a5af14442898032a5ab1a1c3428093237d4b4e0c1817d010602b2968c6bd0c3d4b3e026805105bd4b3634f81d304ed4b2e18f840b0aa532863b5876919414b26029854ca58f17dc34381f5054549d6015849724e94b1624b80c301254b0e24584e0a58301a401181f4a57f013c028838ea41b1d9c90652bda20a22d295dc5eb0d7e1d1c95d490b84aa100c48552bb83fe187a485c6c1109f1d9c48547cd8f9a213a95cc7210d361df63b3877ca56f096c151481f91ba207a95ac391068d1dfe3b3877ea237095488d52b3878205ea958c2810d1d461e28085b30b21242e3be918712154abe2d98798a41b483442752ad8a821c5a955c3290e2d4aa63b6825507fe0ed2953c03f06320fa41a748bb866620ee45d88dd10754a9645c88f310394a8e414885491cb23cc27f88e49047243441152a1844635da93bd27700c54a7e16282cb07ad4a76031927701394a6e035806f05f54a660208526a52f1424293529591ba22ea949cd8b1ad609c466447e7808a23e43f380b0a52304fc1c5528f8ee21dd41658422a51b1af430e47d391d61f4c031480d910e06a4430880ca51728ec2018a48a4bb018c92e81d4a5131c8434d85e9069a0d2c0e783d90bfe1df4943c8b911e6240a942c13d00ed4a0e1638218a503151c0d0527f911e1fce47c87f29423050450848e39202238c37b527da4fa2ab41ee8a9ca4fb0f7c1f08b14a4f706a4935d26b0fed49e6031809724ef498c3e84c71901206ba635c5a50b4e30c261ccc6b18e2168c61c517d827e048a3eed17d0fb949d623684e4908323cc42052738e4a49c647988e591ca1bda41bc901106d49be402926d91f21f9a448c89124d723ac4045269818e)) (q (ReplayFast.packedGroup 6 0x3fc38b547b89161b34a3d54ab8d8e0b72265c4cb0cf2130a406c0dd101a13c2a54c32504ca0f52a53c61b04055296014803108a602b439694a383ca52863558610a93f037444184f0a93b001c04c516788aa11443549166a9371fcc08546278c4e151423654998cf61a3426354978282038ca1a47fd8e5e185a271c8770ff9137626e84e2a4bf1b0c3d8480f809200e40df925f0406205440787c50c86075aa32d465101d525622088610fc9524e32a949180ea15e2a47c0710af14fe603a93f8a91b042c0088200a9171b2434754898a12521e0ac859aa90b17042de90eaa907123c8d852c38d924b0aa40c6f90e0e148aa3fc6cb08361ebaa3ec6730d02131aa3dc6b127a51ffe2c087fea8f31b5487b525f807218f431b925ea8771a54a1d547788ea1f4a415c755024220ac2a954758ea61b1c10a862ea8e719e434682a0a8e31abca37c72b0f2912f625a84bd0d1d0e361168039008e04c49104385871a1c241c2546d8492195aa35c51b0a3a1c5aa34c48b098d519e46387d8a8cb2054101542f81c250baa31c1030e2d51860e281f4a8bf0f640bf545d8c16195a1b5c37706d61c5a1bec37d0e2d516e40987e2a8b31fb4452545789ea13e4229864d286951560068098a88b01eca225453a4c61fa2a28c6ab0d1e0a1c308544f981a2f442d48c2aa89b0c74019544b88d61952a24c07b0165511605894450fd1511e07c8151021a1fdc4015445a4c602623ffc07d012e05443ff87daa8871c4c382838a8f371db437588cf10aa244c3cd46eb8dd61bcca20d1a7287f44841da513da5ae504c2a5811d227950f611f81f4a87746e43bd5401a3c25002a1cc73106960d3c12081f2a74b16942d793a4a86f04bca0e80f90fd61fdc0865435808201da009d22100c61fe443b810f0026117aa19d27d165250c656083db174950be04080aca85b122c9a25269a4d2107aa15cc1d18de16946325429914e1d729adc5b326b514e639d855b0b5a14e2a13c659234d50962d69080a8471f5c47654218dde0ed2a0fc0d1019e3f22a0ec07f0161506e15980b4a83303740698e52a82f1fdc0854ed7807600e476b4d739b4a35cc30d8dbaa51f0394165928f2271505640987d0990b0dbc0944b41990a1c7c5a05413a5ae153aa08c1070065503e12c868ea81b229c48841d5837e0752a05c28d03e550268cd860ea46b1dd413086cd246a0f52a03c775063e44c2a02c70107a94fde18f93f6a8071b141098632a8031b1434753ff8d821e829fec67b07a94f2613093c8a7f708bc91051d7882209848eb870907ad4fe60388302a7ef10249fac26107ad4fce39b879ca7e308541c753ef81fa04929f6c6ed0cce163a9f5c30906c94fa612d83ed079d4f9e34183d6a7cb1abc3c753e3863e1c5a9f0c7310e2d4f7e362875108d618b29eec1d30e4a17fa9edc66f07794f661ee88f091f31d3c36588f8a7af1ce493853d584ae0a929e9c2570d1d4f4606a809ca79f074c19953af8d424eba568c69b0d462b429e6c6cb08221ec29e5c1ef069d4f261f49178a74f0fa49d353c7878a1c5a9e2d1410b254c063979300a7871dec8cf879ca7831d4438b53bf89ea4ef6245934b8d8a4d2a9ddc72f0c1d4ee6335858ea7571c8c35193aaa76f1a8462353b5810200ca587c6c1161d4ece0f78346a76307bc30853af8d462b229d6c7510c5d4eae1f08782a75317ac3a39270a74f0c641e853a591321e729d1c7310a494e8631a862ea73f229c3af539d8fae23f29cdd223034d4e6603a857aa72f1c6c97453958d1a0a929c9c13f02514e4611d821ca71f18d4308538d828615ea9c5c6630f314e263988522a70f141c2915385a312164a9c1c73106954e060a083aca6ff112428f537d80e213f29bdc31906954c2e1f6930aa6f30a6434753778276048a9bac1ef26e71aac30b537180e215ea9b7c163244d4db62479344a6d71abc9b4c3f90f294d9e366868ea6cb0e443af5363828615e29b0c66107794d7e35880ab09954d7644f89150f394d6e39b871b22294d6648787c70ef54d5e34d87210ef544d61f89134a6ab096c8bc535384ca4d4613391e6a69f078c150534d891e16629a5c46b09b546368d8867923194d262198450a68f1d2c36187a8a68b1ac405584c6a22b44542c7865f0cce1dec8cf8798a68722ac45487c7220a1dec32c8798a68344142c786670f314cfe94a85fca67b227c2c8533b8c6a4ce62ab875aa66f467c3be5335838a07c2999c0e705c148be18d922f0a4d0ede3be9241076d4cc6361874b0c6618b4997c23d0cad4cb621e932b8a0e147a994c23d042d4c9e8e6858ea64b11044308062a6471a9c393878ca6431c742fe531f8eb64c7644488eca637238c487531984c20b9298bc39106914bde35392f6a62b022406453138f8e23ba988c1450af54c3e1248650a61b1c7431c875ca617096c1ea5309914e226a983c3e907a94c1617082e304be086a419c261079d0bd641982f4a60713d42f2530183de0d2297fc86508814bf61f8841ca5f7043c3f987c4a5f31cb430752f78e4e183a97ac4f525e7122c902c6a924094bc633c878ca5df13d424584daa5db168c24288dca51b168c94652eb86160ef2974c5a925cf1a843bd52e58d521cb4227860ea5c71a9c92652e18e364b7635085a7253a46243bd52d18d924842963c55b21d94a7e356878ca53b) (q (ReplayFast.packedGroup 6 0x57f2b13c1f12ab607d2b12c1450aed526ea4d81a6ac4710bc228545981a616f42c080b128b216d2b10c0d909460262b0fc4a50131587603e8098abf31d34ab748639106220443192632bf2117e238845ea4f704bc93d810cac3714242cf484d8286038c0dd47fb909a1feab0cc0cd094e5112b0bc0cd2889585633c84e4ac2706149f7561180f60334058560f828a458ab06c4a10881465e12d9196ac170644aeb560986e20da438b56078486456a3f3c7e71009580e3f8926d110e2014b0184f0ac0b13e407a560380be06a2b00c74f0f5924be284859a925b24bc4968076abff1b243d755fd84920ebaafdc5db0af157e60078098abef012ca3b40218032008403b55f5838a0ca2af9c017003e01da1a2c345067a1c5aaf8c47109e157be2538098abdb01c42bc85070af557ae023939aabd310c422955e791c6230c31055e5809610a499255e3a3364866362862e810f0214043868e8ad315a490c83a0abc3182c2295555846e5552aefc809034d5776214861b08c1576e0ca9314abb30a4c17e55d7827e4fbaaeac5070aa9574e01e80e900ed574626784d50d1d573e2ec84fcab4711bc214845f08822194437556f8d921ec2a38c4dd0916136ca3e8c6b8d9a568a630c4190836085a61cc3f528e130be6358c3918c216a46174c6b98d630e2a2dc6c92ade1eba26cc4d709b21a3a167c2c5059e1a3a0eac5330219026e04d945b03a957360188467043156661139598ab971724448c1a91122159aae4c7d1109a0e72ae3c04908ea186c3e8820590320812ae2c0390266011c24093faab8703f48be487184920904308400590e24884002845eab83036ca8e55bf807611e491055bd80fe02caaddc72b0e4e07d2adcccf30c3633faadbcc030c6e3012adac089237d50de0679436ab67013403282e5060556c65308a4908022912ad7cb9b2b5b10045b34cfb99f633daad5c6d51a914da635786fd26d131ce31d8c72ab531c14389818f03160e3aaccc3590739367e31d8c0e9b3b36746cf84771b614a86acc92a11acd569e09b8d04ab4b0384ad1c0810191568601f803d054d567e03e8096ab3b17c42fb943c99f733ec1988cf0ab370d3c1d45599845e08a46ae5597a82a076a6cec47f08f6367292ec039045e11fc0248c5d837e497262ccc5918b95656072959385960c0aa83d5070db135b66b68d87044a35da6b6c233045235b2ac8ccff0a6633aaac7c8cf10aa0eeaac6c07300e20ebaa74cdad0daa360a63dc69329d131de2c08d20986b31dc31b8c7a986730dc61a86391865562e099853124ff043493f8566ab1318dc60d549ba9362012654c5f10bee55c2651d5891946190465455898c7218ec6524d458bf63512ac3c12f021931662f885f318b218e462b55858e0a1c442a755838be217dc12181f4ab03090c151557f8b5a14042c8557da4c6025a430c59f17f9111e0318861088d55ee07684bb09f955e62f885f300d21942abac14500ee0914aba557786a20b72abac241054555ce10c838aaae309040fa4db99b4e36e42998d22aadf0654272556d87f255ae3938794aad305840ae8032aacf1b2487d55658d721cdc8d353b18e5e4ec2ab1c091020605ba3eac7d50acd5586339867b05c1557e0e48328aabb0d44aaa955b8d56183aaacc13f0a8e049a90ac23d2429224e217845490d321a44495557827e151c2bb5177892a1382638c84918e10df68bb837d024555560e081f0aaa71ca494f55518472091c31845398a0214e21e7c32504ca0f3aaa7c633265218b2aa6c6170486183aaa5c6a90896185aaa4c6b1054d534e38e94d2aa8f03ac07984c4aa8b03a4263554381c64c52aa0c04f009a068aa9fc48f0b3954f620690faaa771d0c8d35539848207e2a9bc555027e15eaa9ac5f30ea24f8628393e0aa631d042809530aa674cdc3cc55318b4a4452a97c13b024946268c48594aa5b1b248f2552b8e7616942ad95298ef64c4c3ad55278c3a1d6c22d85570a95549623593df2a3e1554319917d047a00b410b480f845e203aa91c88911f9548648288b90dad547e23587510a954abe3a092aeaa3b1f4c638551b8d560a92a8cc6410eb5545e19885fea2d317cc8b453e38eea4f8aa8ac911114e1d6aa26c25904ba5132a89d245122e469a892c72d22495446a6885fe905b035c179809724c620b2a87d4d10eb5543618e834eaa17469c33483b4aa131d74a83c8a711b1541618f83ceaa07233c3ec5501a81a469aa7fc8ef0eb922f62fe84a910fe22f2a7ec24303f153ee18487d6a9f31dc43a794f7862e1c5aa7ac6b90d2e13ac36b54f384a20ed2a78c63525c953be2429144a9db1ecc92654eb8382085aa74c6b90e6e1904a5d91a6a6a31c54a54935107a9539e27a922aa9cb123c24c8452a62f244c4889295114e17fc3ae81cf262d538e3848348a987530c48954e19166235aa6fd4291221537632085ff29b753443ae54d9889e1484a6bc52729ab141c2bc54d38c8217f2a68c8b311dd4cfe99f88f4a99f050ca66c0f10375532e88291a69d771ae42d78ebb0f31532618e834aa98f14249c454c58c6e17f2a61c8b90db1530639183dd0ef952fe0b19228a97b113c293512f8a1e44ba9d8c6ab276152ee8da86d6a9734aec0ff88439192210c1b354b7824a106409354b589fa039c27254b3856e0802a58d16908d952be09394ad8202) (ReplayFast.packedGroup 6 0x59560c180eb25a544ae354860f22561842204c4092ca95d1e2188450ae8b103c8bc57438c22185421786a908a15d0631a81cf0c215cfe029846900655cf618f91a1259608ec10c573b8d02167ab9cd16d05ba0b9411f9716ae6f222446a5735848e0c129f8c75327e15bb6b7685989b2336446c787d6ae67013c02681a0ae63588cb93451981e60c1221cc4390a315cbe0b688ff91fe1a342ce572da2ea5cae8be8554ae531144b93d54d0caa183ab92d1d304315c8e0ab83d287a3055c1e85505aa0a1a0c87d531d8e721adc31d861f263a1d72b90c4cb098e01048e4571fa3a65c7632a8610ae371aac14591d50c215c661d6834cae2f0394182571582ae5c32b89c0c7033d44ae0f3912aae23185caa681f0ae1f055c9fb570d863e102c1eb52078d9a481ab85c261081e0f5a993d2af0a0216cc993890ea9c71be4a71534f84b24d3ab84d295117217fc13786d8ae0f04f40925705842a1d4ca3a83870c6a0e443ae57038c6a1b628bcc26122f15c0605e84dcadff097c10781ccadfb19a48d356fb8d361c842ff51cb8e2a0c748e5859e8a2f1454ab4859b0b3a145c24d8032adf3084c0e645158a2a5bde24c8598adeb123c05596f38d621322b78c03f00de01b41d68346a70b12142d3938526ad566eacd8348addf00cc02996baaddb1c4434756eb82ae5ba618c930a89f713ec03b56e78d26190494a88b929a6128436b56e5adca1c542cc56e58b3a166437f85150692078cab456e384b60a82b70c6412dbf537cab2558f8eda563aa61c6b90d26559432094c2adbb18e495d523f8d8e51d410a8635247d552e47e86692a9550b627a942cadb71c9432096d2adb3143c9a6543d8d625524a1e82a4aa13542436c54d18d3e1c9432096d329a24f72b6bc82112114cde99b91a6adab1a5439187372aca19044898911121e4a5445387c70bfe1d74198877ca7b3530492093d8a9e70c2c1ed94f298e7190463956d387261cf43ae55e78bd6579a2b4c1390ad150062f99400a32317cc8c856b98ed25ae2b5bc6892d6d4d6634a9358ad6b1a54b5a400588e60012434c47910d1572e09b95ca90c7036443155e588de579204dc2230135571e11495c6ab6701a4ad954d98e5a5362a28c5f128a110de029843690f3121443c55138e86544a12ec3f304b9511606a9444a4f703e493d545980fe5162b27c7372c9d58c60699630ada304bc0d456cf8e5e52f2a5cc7472971502635494088dd7198c375511b8cea446a880c6bb22015af618796bcad771b0cb5d553b8d7254eab30c3f92cc15b3606980b0abbb11ecaee4625847a18920eac13303a9525e1249496a94f08a4a53530d8e724c32ab6c6a92ad95a9e07596a6a8df0fdca37565f87d6597aafdc1432bf55b2e121945ca79b1d349e654d38d26534ab64c6a72ad9500e3a99402ad8f0334a24540b847e502aa0fc0d3283d506606f9418990b04f464253af8d2a4eba568c69515a1240639f890091d71cfc47548e9847223a2468c76d11a131ae0708c6aa9d708dca7556c5808a3922b61c4192acd497e3a5925ea6eb1cbc9ba56c18d5a440a8c2c1c1230945b601f916cad7f1b3406382e4aa271004a899192ad7b094420083b4ad771d2caa756b98bd6442c8ed56b7a8c602440b75359a6b254eab3bc31d2ced49468e4925102b60f52b5ad3372a755ace1fc8792ad634914484877ead5f06cc0d88076aa97451c1da425d8e5e07bc469954b04ba0964a868032ad5b19643309440ad571d4c3195257848a495ab54c453005602b2b53c23f051a0c12b52c23f03e15a8e471883f06c558de228963708a91fe623e80df0f89043e396861480271ab43ca4005809614cc009800500061fe408756a1808e04cc3e953bb83e24eec0f9569f837e075a16cc26305b24b6ab4ec67909c15a6e36684de801700ec43387d300161102b4cc0e526295a5e341868d09c95a563ee917aad270acc03d963928a602cab48d3310c9d5a3e16a868ead1b19cc34182a0ad17010407684bb00ee5a260128452ad0f20c44055685839609a2b41c2430cad59060769640ad03091c923567f8122023c347567d899a1a3ab3dc0f109f959e615995bcacef0c6c0195675848e195ab39c4b90c1a114a3f3c7e7035159c635084850b4e12a2434c869088159be365841b0f5559b618d831d23c145ae985916b2cd7057c0ad91beacd30b3c0729138accf46dc36e5133a83a03e489942e3a4da1fcc058800d02150b6e171868305b5599620593a6acc717ac35b88ccaad71a9cab55661a7d21abc3808794acbf45e4395965d8cf61e52b2dc9170f3d596609d81250a2e1662b2bc1e50399130e26184c70d52224ab2ac31f106553162fa85f108a944b634994c48baf484c89685d6aca71c041c456518d2a5302b27c71b2a65593612e8092921b0954486564b8ce61ec2b24c1890b39218e43195f0ac8f04f41b78122ac8b13748cd962309161b14270564388a2588c21884da98af17ec62b5641897602b2b1fd21908d9518e0829462ac7b1294b1cc07b2c7144963549124ac77134c2aa5639819a0262b1bc6a90c2158d6143868eac6700ec23b9220ac631294a22562f85ae4c52b10c80b0351525623d87d28553128ca4a9620853f0a7c33d82a889c7043c2718462a26744cc085562d8286574a312c6250ca921a64348566ac5705141d65629828a)))) (q (q (ReplayFast.packedGroup 6 0x1e32c59c30f07792a1e31d8a86b16320140d558af876a49043c1588b802a355aa65d88b0cb6198ca65877aaf371904bcd56b58d725ad2bbcc6c30e965de2b84c6412e11127e34a877a84f31a5c174849f04f14e762f4939d26ad62b6232843ab157010401e84c8b0df1014c1a40158296053400a53c1b0de55928e5d89d0636472c23481668a1f143c9e058a98dfe1662c53c2512a2562960ff885310820d8ac51c9110f41628631d873d118a229cbe483590eb906b611e82da817701cc05d9304802b00540d653b9920623f49388897277106b640581ab835601640d6589fa95a04aac4ec7510a1e15542a5989b822e15ea3fcc7c10ff1626631d989791a2499c95d5895827a049a9acc6b926b1624e320950f29a562461f89762ae4709841f89722b11f08f410e588d83fe5f22c45c76711c649c44878903284d622631d861cb10f1cdc9095141a2824abac42c6b9255d60e63b58799122260e4487588387fa5592c40d1212ac961fe2f9864f1b994b3634982e927ba4a9695292ccafcb1d4cbf2587d83a64f7441dc83b0671510620186c104aa5102197c5ff065e1d72c3dc6990d2e2b1ac3cd2711136163ac3bc0c70d9a61d6903868d05c153fe1c894feb0e70eecc38d14711691e3e39583f70f1d61be487911f29e561b606381a0a4d749ac088586b8d560d428d6d1ad122161a634182a4b0cf1b04b275865841e0e1aa13d4270ef5618e31c8900b0c34f7c99d951eb0bf1af43104a758b6629d2c2ec7bf23655ac61ee96b0b0b71efc968585986164e74a6058578d26233ac2ac17d0306020c0b7567981a259e2bd7c3212f5d614e0ac85a0b0a31d3438b584fb0464584908584d83765f72bb1c1632ec5612e882881ab093058c1ea868d0b3d611e01f834ea4eb1e5433c9274b08b11ac3a886c52a9d5ae635e96b8b087241c97348258bd61afc0ff8824b0831ef43c8583f82e6068289fc415227d60f606382dab07705b4b855839a4e247349dc46eb8ed21baac1bc3f12405607e3b6911f303d23862d9935d11c160d636091a6b0671054b825831a20a5592c17c1632a7d60b635c8695266d532ea6588fcb0571c04183879507b20ed2c14d1c10c41542e429950a8dd71bac37b9271248a542e488950a8dd719b437542c1815e0b02c13c0c1012560961f48408ad635ac4478566582ae599217dc23905f5482e3b886cb2415608e3a687acb0431ab41f88792a43f058c90f575f882605b4baf581fafc2238ac0ec74d23c9604618c83e9302145ae1f9831904b645ac46981e324a1606e20c90fab033073c393938e9cf33894b0b8e78b02f0fc42045783af061322c0ac1430375604ebd0857ab023104441954fb8e7a53eac07c6c30c594f4e357936927a5603627384dcb0171d34bfe48af917222bac04c727300f1a9c30b58058d761b72c01c041007e185ac00c74d0a955ffe2099252affb1b2c20d87b0aff7106409081a0aff3029c0c157f78d76541abfac1cf068d5fce43e84a8afe3047c2898106a7af17ac9eb57ef8e0a0c7c205970d02d24afc0b291be884b055c21253a782ae4e9abf6c6850e2d5fae27a85e0afd3105491f51cb8636472abf3c1592f755f96362862cafc759dc38b57e18cda1bcc1da57df89ce1782beec03d02f54c1e18c9306afb711fc3e957d98d9a1382ba9c4f52ea55f5e13083d3881e0f4abeac40f2e255f4e31a9474afa301440298632af9f1a3415157698d6e5da2be6c801029d5f2e24284aea4cb4994278536f87da4dbabe4c6b70c761ce430f57c78d56184abe2d26f03515f0e097880caf831aa430744439106219c22157bf8c761ce43ae53e7863e10349f3953caa0b1034a8257bd87fa497aba8c5872ea15e462f59790adff0c84b7f57bb892a1672955c02f00624aaabdcc8a30b695edeb3188d4af6b10549f851f787e602aca4c91f6af67143c38b57b18062112cb8857af864600cabd6d5550ea6578c31856ed8d9a125428b825f2dd95eae36684950d1d5ea610a8386af4f1ab4a3757a58d9a136abd1c0dd01aa41dc25d8e0caf4301d432b573581d65cd2bcfc43d09ce1302bcec69903a61904a6e85ff0dde22eabcdd4d329c3538436b5799882a5c4abcbc1592a7d5e56a17817a8cd719ac93857938cae18babc8c74524e1541e34986412a0e5b6abc7c855274320a445c82bb0db207ec9d0578daaae1372bc2c1fb07220e1a91ec15924795db6055976d2f095e2e361874b0c5d5e263649764a93f1f4ca4f5787814205fabb6c3f3036e5db2bc2c6b10d0651f4aa495a103d213eabc1c6790d1a0a9abb2c48b2ec95e0612f821103995dfe26184daaefb00fc01e829eaef71b2c20b90faaef307ec317449f893e1b72bbbc45126e9312e34b869318955dd627a9468aee700bc0b75771a8c605ba9e5c72f27954f2620793c8aedf03ac056564781fa591abb6c0ab03054d561f39354a63b07fc98e576b80e601c41d657698c761b62bb3cf9f20a61604828576589ea1382bb1c59b0b3a1c5434683d4a2571cbc89557618c8232d2bafc3d70d061a343d887070b3d5d7625b84bf0d1d5d6e20893f4ad4717ac3a381ff2d455d6645c86dca9bb1a4ca6e57578d261904a6994e10db15d563eb88b4aea7122c90357518b164212ba7c6730d02130222bc43108ad5d3612283acae971ab4a73565dacba0f52ba4c6bb0db1) (q (ReplayFast.packedGroup 6 0x1c6c48888a70a1e1cf4187876d27661cc49ed8bf7134e26a428494c70a4e155c3af94e507225b929edc71b0d36180a9d9c10d23f62c1c1ee830f0e7a100448888412b7e243c3e38b2126ae2c94c808394a3f72c1c1ee871b1222229c28784010e7a0c3c39686ab300647ec1c893b312a64f6cb7e8b17224a113c055933903ca132424891e6a7b7143c187873d08022c1c1ee91fb07224ecc9b0d14b163947ee396871b1222229c3af875d0aae18d49d892e5162e1a84a658b1d1aaf1424291476384b2085a086c10d17c118060da817c866f10bc229410d821a6434487850f08020c3c5f885010b660cdc6058601029205f40da8a5e8c03447c8e693da866f64340868bf10b6626e419b8731121e4734287873d0b72156c9768763179e0e44c82834b182a1c5430048958e5a556a19bc35307520434c8689110e7a0c3c3b68bf1165214042d983930e3e364c93842038f8220140d587b71aad04365f0852b321a47ec0868c0b31b62ca2086c90f223e244445388411072100439e830f07261c7ca7996d306ca0d8c3af8481045204cc2b38895111e1fcc19b8203121a052c08651fbb21e6434283890f223e143c200830f137e26e48fd8391068e180460a81ed03de2b0412883bd02921cc4283852302fa06042b695d28c0316bc187873d0802244442095bf122a1f24487911f114e244c94a850f0eda17a438e92710c0216149b08602a3f76434c8787310b5e141c39e91fb0ec7243c8e68911114e1d7c3b186e70e3a18d49468c1525ca2f3ac87c7970b721ee4c8685af06a60ea45948393215164365ff914b17c1642e0638198b21313ac34b86dcb1db1ae436b460187225fd4c8498ed0aae180421e93a2b2131cf43ad98ed0ebd641e2d285a915896416397844f29b2149c29081450e2a0d2a301c7310bd2244c4889295114e49c427f93890a4e155c21e8602b1db1d642e985cf01ba11fcc76542791de23b43e39105284d5bd6b4381a6a6731cb4972844f0c6a4ce428f46038c061d7c0e792b48867123cb7a845508661662c81c5af0b4a4f0ac80d5651222229c63d85c72a3149fe099927eab7f01240238366872b1c6c9ac95651222229c48992950d721cf4a6196e118f6534ca8c96e701be0e5c1ca95bf114216aac7fc4012aca24444538913252a1cf4187876d0bd21c74a6196e118f6534ca8c927101be0e5c1ca84790a021f529edd3db0b2d63f6a318328b1f7114c29356fd8d42532e2d393c325ce532c2c488fd220a451cb7e58f9b1ea120c2cc58f787be2c1ac78c8a731e1639e38e84012aca243c88f89130d721a64c7358f58eda1b0412a88ceb1e71cac3c858f18bd21c7447298e4b1df1c7cb6958ed872e0e549cd58eb8eda094434c88ceb1d313a427687d4b1cf5c24b5e58e5a9a6546421e98e38aae147aa8cc71d2a31638606d939aa7a71dbc9e958df8e3a5c22c6ed42f2ede125c2704b43887a149a53fc2570541143e1ec850f160e2d0c53f98d0aa171b34a8558d1b1a22ca263ed48f23012d0e1ec8b43160e16e428782512d7a544c92286bd122e493c2d885af18fa2ffa101c1bf040562762ad85ce98fb12548d88c7d18be29c4235989c96870f645a1850f160e302a5a1d8dd31be2d0c8a583d9160e143c1d8826b2d7a0fec9228917249e636c5ff85b317e1637e1ec8b070a1e6342c6ec3d9160e29fc2878b28b1b7141c2b59388b1b3491448b8857113e14042d987a131a7199c2cb58d187e62b025a3c56b0bc52d0e28783d917c22c1e39e871b232529fe38f98d2902716bc946450f8a1e204c38f98da8a1f204c38f871907b21cf418794410ede0944b5e9513248a1ae435e8917249e2d0c2dc8c190b6216bc287914b168e321c5838a07140a636453f450f967a27844f18c5b14de143c6334b4387b25af49228917249e0944a8986bd0d72204c38f83f7168551960df946503b12d4660c8c0717f616ccc668bec96872cf45a88b4922962d1c2d98b43319b141cc6e550b818e0b7a409c3d908020c3c39e950b114e1bac27f88130e5263341c998d6b19b636c40983d90e7a100418786eb04a26344a8986b90d7a633427f8c1917f614045f698dd8ad6547ac6dc3f707f22a72c68c3d904a25af4a8992450d7a245c92798d131b62c7c2d78b1cb1b7493c40983d9061e1cf4a20876f31b616c42d78aeb17f2294c4ce899931b22f92c6dc81307b21cf4200830f0dd651043b78bf513422bb460289a50a022f9c52a98d9aa6a11ac063966d02d563461ec98cd8e7a100418798cd0dd5204e1ec8401061e1cf4a85883931a26362101c8191026080c98681d6b1b30fdc58c58d7a3f61d7ac6ac4eb18f5634e1ec873d08020c3ca85883931a30e4c19a58cfa6463042c66c4ff224d4bc623585548b3b166c2ce86ff25e1464e18784012d5a1df48c998b6b197095c16f428f84fe0a3c34747cd8f9a09eab7ed6fd0779519e2f594672575632633c859cb18f079c308482f905e0bca486c6c11219631622d980d0db9630e0aa80c1033d0c462f783110fad5f7e3ad86d70aae5f7ac60c6a923926304019551b84b6546ac60c44b098162fe21e9892a7d70e4c9f558bd87e21efac5dc59931731c1c3d457ab8ee65eaac5bd6ad266d464e47e8669228e464a8e5c63b03fe4402287c7732396143ac5ac255315d4f4e36693d28a1f17cc28758a9b152) (ReplayFast.packedGroup 6 0x451c1da88b71682305c5a7835b029204344e08bf317c61ddc3db871b061e1db439e8353249e13fc284850d24e20c446008d271b8216940a5814d024e04ec101524f914e1c6c99c8bd12746140492753a3a4e237042d3924f8b3630025a7c71b0ebe155c2ad914f18192d0645385e929a65464938843d0aae13fc9d148378dee04346128be30e62271c4e1825707e662ec60b883d072220dc1a5483d8e621c6c39e94dd039e0d3c41bc715169d1bde4f1810d061e1db439e835331520ea4c7998ff168262fc5618b2b1856305c1ed871f0e521a9c99187bd249e13fc38386f70bd6307c363883d0c6a1d744778837066920f68d295550c5d1bde38f86f711c620f44779740a49f1a9c3b7810d138e270c5f9924f0a025bb4600524f8b721c7c12883db021a27144e0830f0eda1cf4c6b88ef11da447c4718d91116e29840da9487249e3002c6bc7290e3e1cf4c6b58bf821a63cc39e871d3222537456181d3165562a608690af1856305ca7fc3f72ad542bec7f8731021a0c3c3b6873d0bd217e438e8c2b184a27841fb98bf09fe1c5447194ff06952d06c7f810d321a30aa4f1c10d07620d4c5a087770f6e63fc85783a931e6536c84989e307f60434a6d98f30e360c3c39e8b2b182e3094b28872d0d56240c41c88a72e830cccba0875c93c70434a6d98f30e361cf42fc92b91206229c4f154db87ba2caa857cb4131fe141c39898db315242bc1ec94db0a0e1c6c0868527087a2b0c6068c17184a1a8c227877d17a244a448284eb180221f4b3854db8e62043439e94db257142bec6d85070eee1edc5a79905093a1ddc0868ac3289e0f7c8575905821a305cc828bd0b15363fc08682573152305c4e189c7317562a65a098ff0a0e2d3e086873d169d536e4828903252a229ca6d843d0a4a155ca8c8c24a9b70434a698c24969f1cc438d98bf18492d0608694db315230ac38e871f021a64645a092e3169d64661fb91f331fd62a638f810d16561ef4c6d98fea8cb088ca32587f8be261fabd8c6a92f6154c62d79530b0bf1cfcc2f57ef8d0e5fba625c69518955be619096f8a7bb1a7c9ee5497809a525aadfc7b3315128461f8816307aa1c04adf8a10b22f456c03b804d09b94c5e38e9316a45f1c049175915836a2d1ac89c07309f9536e08694db185562ee35583f326ea07bc15393cb089a0284b3b54db821a62ecc7f87290a0e47cc99183f71686305c08698f30e7a644432094db29a564460868c24b21f01cc32b44af890a168c25748bb8d3e4f740e988bab21b0fe4c80c6af220563fe0868be2b17f4e242938557317d62ee3de810d17c6606639485070ad6148a3b0c839114e0cccc0c8760a4cf4aa4933988cb14b0c3cc5292a8b15362ec3c698a90df21a043d458bb8ce619e4c5d58f78ce64842c79c393165516760ac859cad671abcb59580f8e96603a32dc65b298163c63d98a5eb1cf1ea48b087acae8753acba1586f838e087abbbc7b318455bf6361874b29d618bab7bc3f731e514f602580470a795b963539802a4eb1cac1fb9274ada719a436b55d3818e05aaadfc6790f29532e45585cea7b7490495453b38d6e1b5a9d2d3572a465b7299dc43d0c6a4bda980cae505d22aba978c39315a9080e2f689c504054aa618792a8a49f17bc2f6814d029616046a8c7c1316235428fdc7bd2645319e2f494232a31316e1dd8a6f82925c4a4f1c75d13c3305c3208c248d6b05640cd466d84aa0ed212ec75125e1043633684010e7a04348d386b530de476c927956523f609746338c7914de278c57e89e10b66031c62d875108d64f7c31984dd09ca08f410884f9092e01dc2b7913c84bb09748fdc66d0802043492795651873301c2d78bfa96a32f5c2d78bd4960f1ca4c20466d821a1004ab28603a2962f72287c42105b90e56943877a84bb16e4200810d23b6493cab2914b16a104361ca871d0dca1c6412e810d1226143c009956b17b22ae45e38c110d72452cc75848517ed0e56086839504ba143c200873d061e19b4ab5946f0d22180c5588bd931ce2f72301c90f223e1db43018ab904a20ef40a4817d036a295a336c395021a1cac287879730810e5612e810d121e447c48992951222143c200873d061e0e54394876d22061a9c33698f1157a53cc592466d957253cc5904395956253cc58c425d821a30e412e89110cda229c1ca466d821a143cab544338dfe449a1cacb1917b25b6c5ee425d821a1abc2879102821b143c200873d061e0ec40868b0731ee097493e8ab10e362444453876d27b62ae41ca8ab52dfa2abc22792e5267614821cac731126624dc38d890f0f8e24444538509298e4ce42938557155e11343af92e907222adc1a3857103da079c03b9569037205f212ec66d021a1c6c187873d0802244442095bf23f609741ca898717b21a6cc8198ff17b90e565ea825d086609745df871b061e1cf42008911108256fc48787c725d22f641ca8bdc84bb1c6c48888a708021cf4187872f0d564ec4c0186350eba0e449808bd52dfa263412e8bbea603143c98087152dee4d34bbb51fb8cda043458383dd163119b6086871b121e447c488850f08021cf4187876d23f64eccb7e94cb27b62f1c055818102924e941de8c030cda636c938850117d1532e187873d08021c6c8fd8b0707ba244442095bf1642253434d990331fe2c929d9c10d23f6))) (q (ReplayFast.packedGroup 6 0xd0cc31991b32621a6cc8e873106561c6457e964f243a4d041ef8bdd15ce100c21553418e6e1e64489869b2c9e0f644c4898d17ba2e548b5970915614876c8e99310e6264cc1a1986315fa646c34d964f07b25d145ca991d0e6e1e6448888a732661cc40868b612682105490e8bda95fb5d4c57e5863b23a64c4c8d873130c64d5c47e9105310e2f72c31d9310e621bfcc3185a53269618e3988bd6b0772b9c5b08989131a154c5e9583384fa035c13b56fb8c8e08b4b7d53c3a786175406d80d504f54f0e06f80d904f54e16ba98aeaa6831c64380983292175e842bb43b3912e4d021a1c72b0e622f84219991d32361a6cc1d99330e6e1cc438c834316c22efc4c4898d172a2f542d3938525c24f0c1d98bd30aa6242a1a1d91d307664cc39b873116c22efc5ea840b235648741a18afd0f3160eec8e8731021a2e54c1d99313266646c3988701177e2f549c291ab0292478cb858ae6b0776474c98991b021a64cc3988701172a26341a9983b02da618c47e910523c62b9ac31d2b907b25bc491356e7adce4c9abc2c46509b54876919921d12215b86574912915d5487645388c5323a646c38086f930c65e1498645e78aae139c2f34c7b826a06bc90e839c905f449c5e1442b8e6e1e7448992950d364f0c08685e931ea530cb708c7b2dce534c09c823101be11f4005842b105d64d68938bd492171a6c4858ae695fb1ae43608afcb2671cc452743438e621c044198b6106862f6ac7ac737310e5034a8c52ff8e622f72215d8f5073a10ac97f8846b2631cc43958be0b25f467c3cf592d84ba11ac9a59403023e4782a10c79f0f3a19a4a10592b8d1a135c172592985ce0b82c93c7430f41649637f86f90aa95cae37f86f92e56152a548c6371521648e32790f6b2431ae43cf591f8c6e4ecac8ec73117bd617639586f930b9521e37f9486a3271d0c8c9591b8e621cbc5ec58618e321bfcc30516b8d6245aa1a1c3432ed95ea6a8f989b04b954963629524af2753ac0f49792aedb1c0437c97a8a2d75db48b5585f8ba6173c09a80dd2b91612638086ff07d26122a94c7390d2a18eca9455238d2a5f24a91877aa9bf07ecc2f4c818e6e537cc434c798df255ba63acbfd0c822fda639cc75190218e463c4c3598e630d2c8ccbdd17b219045ef591191b22314be459058c7618dc6595143b10e13ac8a158ff8d92136ac79c46d09b5635e3948526b17f638c2e758bb887a147abb8d67f2ee162a60778304b0eb02240b758438d724c9ac13c4952ba55fd62e7845b30195eee2d690e8af5716c4bcac74124255d060ac9228ac031064b0056518b664b72a5fc72d0c21504e2d2935691cf097cbd5455382421d5436680c7082a44fc0d094bf0aa6083c10695c72826153c047871505c2239c1c455c7828601da2a9c4151056154cb5f846504c65ebaa5fc0c70d9a03c40779874a91b15ac28388faa89f1ecc94f544d892611b29f4d40d255d31761118c5ca7b71fdc40b948ca747010402680e524ad4dee0df95c6a4df033cb68926f2b794d9e1f683d2a67f4c3431c933ea5770fbcc80524f887a148291ac54509b9487e0758304a15f0fc4b60504784c2609a6c8c1572e152d3e11c82e493c7278c6158203174e1cf41f8956b182e1c745f18b4f0e5264345618c2529ba073c0e991371655284690f8a109a4f5e540cf43d384c2055c1e94b4f87224164c7949e384062e9c5a790471b2230042d38bd1285a2d3c1018ba71b2230045f185a717a21cf456189e31a4e1aa460b90af2df64f740e78b2b07d20c64398834ea15f1c6c4359295120623d4891875d16560e4482c4d27984a2d3c1018ba7208e36446008be30b4e2f444f184f509161c6c39e84c1087a113c60b94d3312622d494a8557111223d469350478eee3034a2785a5180252fc5f14d9182c65eea212d3e9084a4c2a5a7c71b04062e9c39e904717a24b9c48188fd114e30946c88b4f072241645f14b4f8eee1edc612871b0eba5efc31a8c1f27be2fcc5a78a609b231c6c39e8353075263cc595875d2f7e0c2431a8c1f215e2f8c8a58c010a023642857d3df17e541661f4873126f5411e38d9059208e278c5f150598ef61a5461250478e36080c5d3873d120a240c94a88c7114e63bc3ad875d1656155c1c883e91a4e1aa460b97f52df5349e1018ba731de2cac1f4848b0eea271c4e18d2704c21b3491a966b0d1d349ec778b2b04062e9c3ba89c713862be495d8c1f22d22f8c9a99388968309849b349e38c6a4b944f048b7913e610a37bd6fb250e4d5a32ec44f0a410cd61fb91f28407043410183350e362be432e86f715861a8c1ef93db0ef919761ff810d17c61c6c187873d29b62cac95493d910a61a6c32e86a1114e305c27f933917a120f6290850b08a51bde0868be31386271c41b83f304062be41ff83350eee0d4c1d8841f0f6e278437b90b707220d1c0f48656906f0fcc9ba98bb27961134a2646f7821a30945f18335107a305a19ac10d17c630acc868ac304062be41ff83530762107c61282fd05d20cd482c83f7075263cc8234335821a2f8c615990d15860f641ed956b165642bc60b4311890a233a101c10d061e1bdc38d820331e6536c5958c252ca2240c41c833484071bdc3bb87b70e36278c086830f0eda1cf45f18bf3184a1a5441b8ac304a20f7c3be8a61120a240c47e9295114e) (q (ReplayFast.packedGroup 6 0xe542fe4d6781b631ea654c6750dfa1e323c7c78f072230942f885f30bee652c65483a30c9e650c614936903e6359c9b48ac30be6307c39c85f1182e1c7435b86933296542413783f71b2d32a6612878f19524da4ca14ca9965632a4ca585f1182e17cc56181d30c9e359a6c3c6750dfa05dc3ca4cb78be217cc327478f8be217cc327878e909706340dd478f984a64fc612878f328a0d4c38885f30dfa64f4ca38cb71b2a359c6dd98bb1b0e2f8c28f843d027208b401c8693183e27145618c290d6e0bc40e9979b073a11f442558bb85ce17cc612993d328e1c4437e8c1f18521adcbab98bb17c564f63de85b9328a1e3c61283530cfa1a142ee85d9329a64f4270594d8be656acca38cb71b2a359c6d88d870462037456181d318f548c6ab49230b29717c42f98cb7182d652657c82e91585651e2f88c16b27b64f417e4cb78c8218dc65b4d898daa36223c7c5f70be21e3c0fb9945a6d23094ca1c7b7327f17c42f98c17183e18dcc3f593d8e0a1c4c16582c9070d1e3e38986fd0696309433a993d0f1e64faca0c5f10bee0a2c11f81f2b27f1c4c2f886fd182e30a46158641229953a6a748dbeab573554ad58d40b27b0fdc3db55b581fa56d2c9dc6c508d65aaaa03c5f1280d4b3612792cc84cf483c13359399e5a3c3415a8e48a80f141c3969406a85360443209429120564de57582e915695a7680090e10b8a43cab32c6732d394b2e2838729280d436e2e490daa41f01b4965840b241e08ecb3283aeb267141c8f6426788161d5418f92bf02ae5c2c1335131af5e44c29adc50126b54b9e350871b0c76548497359318df21bfcc9156158ce65852b9ec4f509b954a638d9528a9971b2424584e4a51b1694a6591cd0f8e4a3437398d2a32b1ce48ca56078d861d2cbe84c9588da574a645c03f2c0d099e090840b2e1a0994133973d25ae0972643cc870b6216cc64a4c87991616bc6435923809e014c2aa572d8e125cb2c8ec4f509955d7e3aa83210e2d1cc60b6975f0e121c5439849899312263403b47e780f61f9ab3ec4d12cf962ae346867b3155646e245844931594e9635787948cd3244441c830b07b61c940e98338857f04d4a8e42b9857e19a415c484383c64e92310c8430c414a8e35f92a2b1f30f7c128840331b31b0442757238e826362a02c40f2e450fbe35783ef04b650143ca58d38b4e4b9ac5bc38703260e2ac52c72325b95f6624597d8a383476c8e08900b0c70c2c39198ae8dd31ba43be57e386861dcc342849b2fc55fb63b997ed0b3d1e8639f87a098fb31f40bd586184265aaac2ec7473149557e2f9875108d61b1412e87170c660484a56955eb0af125c06184e4b09317a4c2b520d81461322258d20d077512ae258865f095560ee2f985f10ca55f2e35085a72f9550fe1fb9840909f213cc1d86e9287d60ee8d386e3109d54ee200953ab0231a543be57b38d4e1efabc1d90d0f7d4a8e1ff92a903fe4a8c15d5743848607ca132c32504ca0f5ab9dc44b09915ab622685268b23164c2c886670dda1e82b24d105112e14042d998d3255d4e3e3c4938f0db1445628085b30e8244529aec083006547769ae859290b31dccbd946f58dea1bb4201885923b9552eb5698b72a961df2247c48f2c915c661a1803f0699278e4f18b72ae130d0c037803f00da5c62b7dc6a90cad46462459190a74b079c8b696830c5d4d0624283aaa65f1d2c361980f2e8618ba97fd2410cd94ae63df9346a56b190431c8c1898bb012462e4c79973e09545784731ae761ec22c1c0ab0d625e0a1a1c58330ba0d0a2c1c7310dfe64d42c18731172a64c41a1991d32361cc438c86f918f24406bfe8a4e98f32b9c527869b0ece17a4b618bdd16c21aec39e910126ae4ae42d383df18f144061878255120a240c47e88cf24e2451c2c688d098f32efca168ab08e5f490495c472ba68e648a2c1d8490e560d0c1f48c79081a5bc41fe991d32364bfc32099310d361d9cc0885e90e621c645ea8ae716c21aec39e872f0b4e2efc9978ab1049e0ba488086d92a12236446b83550756160c938472fb23a0d0cb7d8c79081a1cc45b0873d25fe604457387a732361904c9883e90e5e1c6437c935726824e944818ab117b6229cbc992b50eb931e663c8342adf70d0cb6ec6f923654cbe1f4916b23f201a403283028e5764c49978343323a646c397872b0e621c6434d87bf17ae6464a9592d117a548e639d923886871cc41a18be2aa4f070c13454878e72549a17dc0e505920bea9a0c6410d760ba4a1d531f8c6a116cc07521d8c7223aa8c7d18f240d2eae201840516a928f6b7d839c8687647439b991b0bd21cc437f921d32621a6c1a18bab263e28f43608403234e63e4489531f86861cc4c248b949757521c1a1c73117aa64cc5d5991d06861cdcc8d87310e321bfc37c85b3268204842a7825d324a155c5ed845b0c724c7c47553418e622f4a997c73117a92eae398991d2e121cc45b0934108666474c98991b0d3648741a187370bd21cc4380840523c6244c488890f118e229c3e396dd26ae60ec5d6932f0b6661845d5583b8f2e2f542bf8425221a2ac29a0d21d0e622b9a90ec2ab06861cc490e934106a62f542d9983b149d4d06c8e873126825c260868b60a6831cc45ca93c9149d4cbe5be810d173d48763989487149d2bf6997863288575d4c5734343b266) (ReplayFast.packedGroup 6 0x46c67f804d007a02048df80f7128e47442fb85f1281601546798223085217cc30d95dd173e21bc6518d610806100456d4ca3844600ec2f885f3037e17ec3e1814d192d2eee38986fd0e0a1c44bf6894723a20154111803b0d0e17c42f98d751aca34dc6918da71b8e06fc21485fb0c3657745468c9710de065c3e183d7029a2eea636c081009a00f48df87110e260424083494781b633d240bc5550af10afe06d81ae844717c42f9864f19fa657ca6285f30446466c2b58cbd1a0e34242df8c091946342a111ccff189a32f41118cfd19ea036c6ae849d0be217dc68f8cbb057e342c9878cf7026a31b40d7880724c6027413582712e8633c215fccfd32be347c65d8cbd044633d406d8d5d093a010415f8cf7028a4ccc40b8cf301ce5a4c66542bf88ea088c67e8cf50466347c65d8037197a012c06d8d07026a0afca8e481788ea088c67e995f19ea08cc68f8cbb197a012c06d8d5d093a06940208145102e332c0269259048233c4138918702f604bcada8cea902f33f4caf81450082458c679861b1976088c67a8d5d093a19f434385f3015e58e415982df0fbe251c40b8077294e09040df8cf0844733f4caf8d5d00821a1433a8223098e03cca218d0b274633fc6768235045233dcb078cf2a747088c67e8cbb0cea357434284c7093a134cb0b8cca99db32f46768cf7026a088c65d80d5006e510c6858c6d009611d4a8e4ced997a088c67e995f1976035401b86751aba1a1426394431a1603cc24e80412746495c665804f0086014cb1c8ceb19fe1f7c097947698db32f468382bf8b7e3422111ccfd197a347c1118d070b963402111ccfd1a3e32f411180dd1a01088e15f817519fa347c6ae849d197a340467682231996580ca0e42238bee17c4a058cfd32be33c468f8d01057e05d46368d5d093a32f402087110e26013404091d1274646fc6798cf7020e012411181351a8a33fc238949eb30f11c491052a188ea4882637cdad0b7e36ba15fccfd32be17dc2f8940b18da03ac68f8cbd0082341c68085cb01ba31bc027813f1a8a495c03b8cff19ee08840258471057d31be65e8cfd1a3e340406e8d070b9617dc2f8940b19e233ac637838919f633dcca9822d19e60d7463d4c6f997a04bc67e995f1a3e340468385cb01d6357424e804124ae014c67f847118dd35b62f885f71ada502c950596b81ca65aa999c67d0d0e17cc2fb823b0432086c8b1836d01e64ccac3ec72530f9496e23e84f124b6159ab43c1af2d0e0bcacbfc5330fa94cfe15580b4a5ab1c7499f4cc3af8a56f2637c80d1a0131b601c8cf0989f31bc31c8c6c989b19f434284da989317c46249959178d31262f885f3189a313c3208c48997b33f465e8cef198665fc07181430bba4b540dd5545810202240c052d5809a010434385f70bea061ccc49985258a00ca6cdc21f0495330e6778cbd19fa330c2ef99789987366caa280410be23694029889332f2330c68f92d49b371c4437e81431b3555162f885f52a8932f665e99871ab1551622986850cea03c4aa259898bee17d402680813311661e67e995f330e176c07881432bf606ec67387050e22062cb1d59879aba01043428675330e131acc4d9850065661e33e86850e221c4c2fb85f519ce0134040803302e2041c6a284dab30b1c44389818b030e041acafd97f19f95e6e38287110376062c2aa4db98d763626349979a9987657c0dd4cbd99fa17c42fa8db91986114c24e99851a3e585c65e4cc399fa17c42fa99851a3e114c24e8d892c2e330a6c4c5f10bea114ca628d1f01e202bc02084f51b124b5602987050e221c4c38586fd0a46351496a4d8980a63624cafc15332bd66160579978b3071c4437e85228fdf20643f74db9815e116c6d2c67d0d0a1392425c13b1095362638886fd0376050c2914d5d8be217d422947f79b9a36246d941d58fee075268fc5f10bea35721cac7210d360e5268dcdb91a3e14bc2988d1a9a3f369429b8d1eac2704ecb095981809e03f49ae597f8e2217c42fa86fd0a461152cbed61132f7514c04b59798d0a19f42704a6394c629c42d38a6a8aa3013c0298550b2ef328c60453b5809a4ed2ca5c7f33295328e2f885f319455b462df96d0b2eb17cc2fa846cb2e70a5c0fb535d8bee17d401e935ca3a308e416491d0b2e301f406b8096b2df0b7c20e596d91de1d6acb5c2cb2bb565a602482290f9d659e05a93db0fd5567638986fd32820d2cace596585220bf2cb1c2b332b56586113835d0401657e0aa91beb2bb2fdc0e98ab4b2b704d4b7ac0db2dea0bcacacc6390c6e3082cabc04d00a20b92caac6d9236e6042ca9c5f30bee08e410d58af84a262baca8d94d016520b603d882cb29f56f4ca6d26d329720140d34d179a2e349430d8d1aab7356e46855947b2923092ca1d9431a8d651606b8271230d650e69f861b1aa9366e29194c49ac7366c2fd8d628f1f1e3c4f14da1848a14626b4cdcd1b4217ec6b449e393c630a21eac6870e260f52c9fc18f22a964f60c6854eb0e34f74c3894f2a887091cc1d54119856536c5d3530f8be217cc9874d6f8e221a1c38986750bee17d415180a102ea50426aec4bb08a535162f985f50a8e11b2474cd5d0bf635ba1ead66b07a90e2638287130be617dc1c488e9288534f66a28d3cb17700e4116951ca41b1a1433a920ca46317dc2fa9230872b))))) (q (q (q (ReplayFast.packedGroup 6 0x25b632b947492d74f741ed92a4928f007401f8041192a19e432a8612925b24b400e846d304d24b620a8215018e5afc16d8257060924ae2b3891b00ed24a63aa8343062e2162493c03d00826472491c0410ad61482490c69523bd23a639396e490df0fe4437487586860c5cc23486f84ae1abcad04567aef60134029856702d61fd420a892c9033014402787150e0e0e3a3fac051009a1a3434082e48acf014c87e8051009a013c366816b092a122cb4b92cf0cf20b9417383fd082a159c3aa85553262141c9a49727125224aca6189268acf24842d9892282cb0594193970a89c70b2418144c585660bca231c17b02fa0a74056438981a658ca103c12f29350816191810682271d3c8d94111a7be2e7a02ec74728cd016e32086b90d361cdc90989132c9e320494a951680b3016402a811102261c44389810700ba016401e80cb044610f434286fd1b0e149c2cf805b01a6034410385db19ea510c40c8d07044610f437e87110a4e17cca158c2f241a46fc02995b880b7016c665405d80ba081468242078e221a142cf8223087a19d42608dad185e06d453142058bee01642f8940b0e22088c21e86fd0a4a5614cba944319e2564462b8d0a82270154677411182e233ba02ec05519de0164388871302e2041c02d8cf501a2332a02dc03d0bee17d49da4059844610f438886fd1976035c088958532ea01646bd8d191afe14cc28f8223087a1a1433a84c9040e360a02cc56702225614cba84c51976033402a80cb044610f42f885f32886044c02c835332a61fd46898cd11a96355469f99431a8e0d842998d43191a0b2c69e95db328205e202cccbb019a251c089856728860444ac29975098a32ec066805500b2017402d80cb04460e243fa8d4b1a7e650c6a384290a66118c2718875002208123fac14122aa1fd4ba695a919cd1fd68aa82450e0a368418193692ffa1eea1c4c11328860444ac29975098a32ec066805501961c1438985f31a26333468b993f071e346c5bf411382220e24ca994432b0a5674cba811319d61c44111843d0dfa14943fa8d7706ba36523facd1b18b1044e3888223087a1bf429285f10be62dec5be81131a15159e08884c51976035c06680d900aa032c6a48d1d19ba35f48e88d710fea36341c4835d1b56347438287110acd1fd68e88d711b56347438287110e2664fc6cc838f06c2159e6d7854f0a622d8a088c4c51976035c06680d900aa032c38287130ace352466e8d7d028647440888245327e0e3c1d641118e0a1c4c37e886f0e1617cc21b852b197603642b38daf01ae35f40668cdd23a235c468e84c51b1a0e241ae80d900aa35240a180cd19ba016406587050376063c0c381111b3255bc69987f50f1e03e403e9447100216bcad6814e90df31342b3c2230ace32ec06b80cd19ae134c6bd8d191b0a14dcad184a71b05159e65d80cd019613142b3886f09a6332a437c8e912d621bc4a3d1d1199521bea21886f128d25ae47494430712654c4b6894799ca336c30d8cd491d3510c474894712d625b60a1979b26c525ae1c482230be217cc6668ce519aa33641ae896d171225ac2fd9261047e334a474c2230be217cc8e8881919ca00fc4744947828606ec12286852ba60c0a474ca1b0bf6334a437c14303760914ad493808acf32ec06b80cd00aa33446a084d300aa510c8e899431aaa351c0268d130196088c21e87050e2217c42f98d530aaa14dc64689ef1a7a495cace44c59976035c06680d900aa088c21e86850cea17cc262886f0ace176ccba8d1319a235046a38d4f1aa6510c8e88537094e650c2648c3a8acf036402a856690df159c38287110bb658ec66845679a9217746d944c58e0a1c442a78cbb01ae0334111843d0e221bf4cba84c511d2251c2b38d1b10de34824a3c2230be6337c6bf944323a2346c6db8d73094e30ea474c223087a223e34286750991159e2dc80d7019a015402c805d044623a46688d411a8e510c8e884290a66650c231886d111e159a474c223087a1c4437e85df1a36147c1038dc2898b65d465d80d9044610f43428675098a34746d18dab0a66088c21e87110dfa36b4437c51f040f129c616405580aa035465d405581ba340402a82071b492066028995324ae0e22103c223128e510c067805519ca17dc2f8940b19a617ec065997519c6014c111843d0e2217c437e8ce12252081ccc08d45199e147c2c08c62840f00f40d287050e2217c4666854f24ae0e2466c995319aa0d74523819b02a64d7202ac4d3128e0154111871133024744a2185f70be2502c38285f30aaa342c6758d0919e233cc67f85fb0c3614dc6464113844610f46b1861b11d101564a394431a1617dc4a385f12816020463684d3019601548e882230e0a19f434387130be634b46958d111a6257740df8adb0c3621d43d883d71a5e2e7c40c878f0806529a02ac5f7128e17c4a0594430102013401e91bf01ee31b42698bbb0e261bf438287112fda474402d80cb044610f433e86870be621bc56d87b107ae01543c780c90556044c47485fb1ac657746b0861b10ea2e7c40c8401040d044e026803d010246fc2f88a7d0b6616bc53b8a85022613d492c82f7285d2b6e0cb82cb019121be11185f10be6345468b85fb18ee325a02ac0c70102013401e91bf09a61c4c37e87050e225fb40d2867d0d0e1ec40ce83d70f1e) (q (ReplayFast.packedGroup 6 0x1a7634e88ea92b704e43ea469d92b61cb44d886b90b2601bc32b877700821484491855713ea1a744f6495b93621ae42928a0d12b525763a085b12a65256e4c885931331255e12a98d8909f0f7c427493b806a2502495c343254d24961848a2e9203484c8cf849e91ef1ae436c486f8e424ba2329c6b90d2a54ca1afc6ad007a010488e4035928e00d449188eb10de2774329835f132216cc97089ba8a4b0104283856b0a4923ae8a589988d3b190435c869d0e3a1cdc01e98f52a32624c2d988f511de22e43e386d731a6128c4fc856b1c4d21be02080350a42155c39485270e2a13fc474981916fa194c4cc89a713621c742f489dd0e6e1da4036806b00de63d4a8c801d0b6623b4b84895729f6259a329c35f006a2774020892313ea194c51088e90e5a28c42938c210a121ae42c98a088ca700d449189f506be277401e80410bd21a743298a310e522df42938c21141213fc35c8485228a16cc957890f239a165c4378149127a060412883f11305194e1af8035124627d44ee8721229659445044593890a169c993435f806a00f4020835f323a275a1afc03513ba00fc020835f124e273c474810f0e5a276431a89d50e361ae41d9c7370082148449185270aae2724284875b27d2272a1afc035007a0104c8e871d0bd2277439b83b30aae15ac1af88ed2a3227521afc9c913ba1da488288852296272c4ef85010a761e7491987d702120ff44e8830706be4fc44b1403580de287c2fc8657134200d450f8bbb13ba1cdc036806b00de194c00e947513a218e42c94653934200d44e68bbb143e2774036806b0082258c086897f0ca6255450289d911d6169429089cb0af2614c0b1984c91d71a6c38e877b1206229cb6d89d490670e4c1848332902700f40208e2f2192128c873465386325c2201ac03516f626622c9d2330e3a010448888a7187500d60368a1f177600d41d985790aae1c744ee87370bf201bc2c9875b11ea23b446391050ca6284c32b93de8ca727748ed88eb12020ff422d81fb12e624922c9c6350c724f7c50943b38082148201ac9f113ba16bc50f8bbb0e6e01b4020893b006a0ff43ce89131222243c94a88a7239a204c27f8c6d0c6a18e41d9852518ae15e21d9c729137500d649d89f10b46121450f8bbb0e3a277439b85f9008201bc4198c77006a18d4329853d07661d6c3ae85570722164c29283430e525db4495459393ba1cdc38a85072e0a26021d9c9dd0b5e2eec39b8a1f0f2e01b402088f511de23b447b9295239a0ecc3e493dd0b2613fc0a4895b0a4a155c2bc85d323ea0694b8995b08a7b4bb49849238806b31dc49d89dd143e2eec2d789f10b461c7439b85e90ed200d464088130766226c44f88a911da222c9388915246626b4a3a8a2d0ab614ec29c92390ebe173c29e835f08e2191c4ae830b30bd32064ee8bbb0e6e287c27f8501145a32046469233135932364898911252a229c6364c819776287c31c89ac98ef24ec4ee8a1f177616bc4f887370f3a244c488890f252a229c8e6881325da13fc63686350c7228b44d64c6d8e3a01049ee875b0aae14944adc3430e52256a516c9dd27be51d44c0c981021a259a419c83304c2168c4ee85af090a287c5dd871d0e6e01b40208911121e229c8e688130b2613fc0a483d70e0214942ab85790eb618d431c8c56906724ec4f889dd0b5e287c5dd871d0e6e01b40209233135a20cc3808715063214942ab857927be18d43ad88f5252a4f744a7483390660fc44dd493b93ba287c5dd85af18b227c4516893a98b31a7435c864109d652ecc434a2d90de28b24f8c9dd0b5e287c5dd871d0e6e17e403792dd23563aec919865713e1315e9ef89ac977727743cb89a1143e302450289d70bf201ac01f804100de308432b84fd0f6a13ac80f90e697131bb49094a1f934e1cb45144a1b8b5e621a502c729145126864ee879717121ee45c489bb134227745dd8a01943218d401f912516f628042d2935b140a27b450f93df0c76286a502c6350c8218e44f8c9f127be3062500ca050c82280250cc635007e449403680411442656451293df143130ee3ad85570a412eee01f806f224a195c7ab4b8980da00f402087292aa6148429384cb0a0e17642bc4a2980da0104514929896fb142402098d696f701b40208521225215e251ac48b099128be2f4927293bb251c4e1891b13ba5ff2514c5071431288e2ad873b0ebd28662bc8520941b010494b49fd8d2a1e0243ac8752de127be38a852693cf05bcbee49dd8082276e37c87070a4d262635882a292e7031cb4b96be92db1ddc3df494780da01bc035898892731a6c3518938925b1c6ca95492b92e6256c1c98a308db71a8cc57456780f60334cbd9448803b5dec2b38077008224ac20a80c7125a279c00e8121227e141c0d0817310ea149c1d78701234100768a5801d14ee0b9cbbd89fd018e105450685ad14325d4c4a389db145e288c4b6869713de11b451484dd2d2e1adc27396bf0db628d40fd9910925b159c03b892b13ba24b44c885b31331251e20a803f00821cb44a38617042a19ecb5f4a7d93da16cc5004a77818e1b3420a82e105b61a3410a8c9493bf27242d989ca93bb24ac06384150ace01dc090913f034205643aa8121008206d40b9887513ba141c29383af2ca527764ee85af13bd291e4e685af139527be51786371451) (ReplayFast.packedGroup 6 0x1c54b964c5d80723172514c7211451323634f987c9307012c4c147cd8b461f325a0c77516810e26022838892d709444b54c8181c664fa63bc5f72ebd1bd636086f482d305a48234c6d8d9a64aa62bc71b2a4530ee1ff985c8b2b125c2ca4adb81ca2b6a5ddc0cf2b792df628898ac96f71444c8d4b3f86465fc253ec3432991291e1a194f886930d0c1a4434f86860d3a1a5c34306951cce1a187329463061caa142798cde09e2516c343262d28a63b3939c944b1dac9dc4a218e3e5e7250fd4c522cd28663a8952494270d0c8a648bb8e4a22ea507c71d3125283639196b094131c7ca7d4a0581b65e8a500c71d29b927e639b96de800b04cc00249f58d0a5ada4f8c03b2bc927b602895b293cf005c123926093bf5b342e297c493bb08c4ae040358946002c3ef8099000e003c01a49d981ba661a4ebca5f13ab29241ef8a3693a31f1c88f830b298219841da49cf802e5ba41f3834302be44dc0f191e682030e3c1c381012e0d273638d8c209397621c95e94d293930fc4ab544df8ce619e426f49c38b8e3fc24ddc4f525de1374635947c936b080c52e437b86f61c5a4d8c35915ad26b614c828509b101be00b805323c201ba4d3c2b1044a4f6a1a6c34306992686071915493230c5c4c849998a6e49ea4c8c75527c1260e23a86ee9303033c66149799e963d5c3ac8f1c92e310a4b06495f806e03343e249558eea0c64a9a494f80e619524a4c01721f25a024a0c0c70d9a103c98c4211802e1b343a8846b0c66574cc2b821123c24b5c08e8554927706dc0bd49398e361c8c59f493388ee11fc85d492b827e150c2bc4909806e377a1b1c8a710821cf41c998ef06c618d4bbc48758272037c3ea47cd89d64bb42d6889711526272398c699049e0ba413b472f8326591a377c03927f5188e1a1950c8b2b098c06280928767215c922889f1212165432f878080df58fc236862309c101b600b804f250901ae2a39559005e11b2020c2510f9a4aa201fc01706860d2ca648715245d00d601d84a308ee4c9200bc731002e00d44a08979007e5c64183831700820ffc4af403f8766270c4da806d00de0eb401f86ef0e7201044d683fd0d8643ea01fc391002e21d41ec89b500d600fc39094291361010600b887507b21cc44bc803512820954035803f0e5e0ed201fc73112f2005c020803f26ea269a01fc03f1265246e95487fda482442201fc03f00d60f7c49d806b002e0d0c4d389b50e3626c43be86bb05d22554482403f80d6005c01f80410d221ff449c47319256005a1afce81216e0adc822403d8e460f74c5a401b8e46127a00bc3b31386246c00b89bb2d86006c4d886c9129e1a5401e8035129225c44ab8982807b253c3918767006a00fc020806f23ca104cc0e87310df21cd43a589f514121954512894912e2140430a85eb061207fc4718a211186470a00dc06b006a25044d8898100360b9c36482e90d2a253c38f803d007e24cc14f835f07b21aac3be89a71206190445398ef2a7a257a4c0c91b1362253cb618017006a26ec4a0897912be259e34a895787fe4f624a3c3ed053d006e4d8806b128e253c01a89b512821a541fe8723006a006c03786bb27b225e4206821712be0e4c39e931d2a1226b431a978a928f253c01a803f008201bcab3956f0df21d2c32a8615136225044af89b52fee269a474c5010b290d7e01e803f256d0bfe03d927880d7005c4dd4019a0be384413a9010802f005c474803500d600f401f806f10ea0c0c14f806f0cae00d44a089a7129e24cc4da89b10c820bfa00bc3f706be006c0378035002e08644b3801925a2255a00cc9570e9e01bc03683af0032251c3c68701071652dc1c3494792ae1d3c1fac6730f510d7e1fa87871452251a00bc96707e2255c1fa803500da01ac00c80170d865b0c06481bb13ce0fd4035835f092a13f4270496792ae23a401a801b00de085c4b386572f1525fe12a92a292cf0f6447483f9136a269c95a80351282269c4a78933259a26c24b1c6bb2f1d256639293ce9027204c78d42ff806a01ac01f806f04d60ba40e982ff201d255e1d989c287eb0ecc1fa87b313850fd601a894111d2269cb7b894f006a5acc94d88e91266074c4da803f00de26c432b82e90c82403a1d9c9b50e6e255c48988b9006a01ac0378303076623a449d86c1007e26c44d386930c821b64174893307ea5df48e2894f12f20f64491495792761b048f1983512be246c1fe840312f2483c4c892af2e5e26624aac8b9007e0104c0186150d225c0a49ec4a520d5249e1a1913692470c2ca2043b3876626ea1fac03500d601bc1fa83032ef9204e1988f228d3b0f7429243b38766251a292c40312ad0ece1d989b10eee1e5c036806b00de1a7424e84fd0f6a28a43968657102623ac2928c0891d716a427590e08d3b0ecc34e89b11452275c38c83430e5a25544e7805b16f6291a34ec3b313621ddc3cb806d00d600fc03791250f6a195c7ab8a19140214963208a0e876700f4020991d008214842ab869d11d62834292896313621ae401f89d70e360eccc7a8635021e273a475d14b0e5a0d0c38c869d136200f401f80410a42248c2ab88eb30220f644b1892713ae2564c5591232a9224f2493c72d31ea249c4e74963807a0104c8e89de91d726c448188fd114e441447587372a3229f4c4348eb93621ae44fa92af1411))) (q (ReplayFast.packedGroup 6 0x193c0c68ffe8def10b45768641087e1bdc574853d15d628ecb618ad70e7a57e42098adf061e2b9c283872907fa1a4c38e848509d6168c45e843d31c61f663b586410d261c74a8c8c6711ea23bc2c488b9223e5b4c1de46f78b5a1b66575853da2962b9a21fc42d15da1efc21f92d123662ba438385ad224e2baa21fcaf90b5e16c4b70442d95da190438e85f9085a2bdc3df872b15f21cdcc7a805b2426156c56a891312222b9c5748343252a229c28398e4885b2bb432086930e3a17e42f48943127e2b9c394914b15d61dac1ca87bd087e155c2b2855b0ac62ba4283951f30022bc4327845b0e721adc6e3861d139e230c46288c7060e22cc46c87d9225a17fc36b86d9085a037c275822b264910fe576843f0f7e1904349871d0bf21bdc574873b0a7a48e45078ae511ea23b421e86ad091622e444284c10a72139c22d86d726621adc57846f795da10fc3df8ae70c8257e41fe86f70b462b94b60990d2f4e417a37bcaed0c821a4c2fc86f715ca13ac45785cf0d6e22b457888a71fe2546237bc6c90ee21ab42458dbd21e21a3c808864e887f1904349839515ee24b49688ae8872b17e41ca8ae52aa62b9a1cacaef0c821a4c3b585e9090a0e542d38ae715ee0cd4c8691f307e22b5454a8adf27ba094445a88cd2cc61ae4578934715f10e5657786410d261c744a1893f18b22bdcc6986f7072a2414481843f1172229c80f904715f21cdc80b98ed11ee1d74a8c84ed0456256a80fc4eb125a63b48648ae898b32bbc320871d203e2bb429e8ae918b216bc8644c598e3a1904576853d15d23164864d2d115f1407e5778641203e43d2823c6c902264d1c96887af15ae2bc48238ae8a0bf0fc454a8ad530e22b7a823caf30d6e140439d876b15de190438e85e90e5628ec2098adf061e319c471852f1186187280bc4850d72405c957501f95de2bcc327934715f21ae457398cd2296554c5748aeb15ca4abc2429017adce244a808c5f323b211ac51581c72d753fc62f9873d0e762b5c5158ae89d77199c33198789c4f2eac56b840115bd054607c81509c2b2f2c1748ae49b6f01440e085169b5f1e842d7933c8f3f16bc3d0879d0f3e227c9f64dab844a659a6d3c0cd2f8a5b1a6d2c6c52d56119c063841505ca098c12f8d430066046cbda4da388064ffa3d0c5af122a4fcc3d08c1b0f3e1b043ce874111622bd45b791f517dd35761fb8b24991f2c9ca798abe8f431af43d049d5ae96224c4dd49498f660fd4a764301ad86252452c977b0e9e0d4c361925f303654f41fe8d5d0eee323c52a891d1476292448c825514ba296c38d873b0d2a4f6418089d53022634c4eb942d1499275635d8905120622e49d088a70dae0bac176875d0eb611f446dc1392b910c06524869527b2290438d86350c8218bc52b81fb276228dc4ea88db060260426ccd7cd0fd1323e92f93470d86606cb038c8f1b3229426d0c48531a6169c8c44d99b27611ac08f851304260dfc2a68cf10bb24d2a647c5f32ef6323a6aec6c3303631b49a34c8f94562f9a636d8f114a925264a48c6d0d86606c2f9977b0b5a16e45158a5098db2524b618a58929316bc4a48c1e947f5c941c24949929216bc2d68a3e96230ba44b54b05810e02b251fc5b90f1e0aac5f98a2b8ea61b14be8993b08d64f7c109823d1456047c3868d05092e4d2c27280e722725bec27e411fa7be64ec11e821308d61d4c36297d11aba152c12e811f027e33c400b84e49457048458849498b5e16b451587530d8a5f444a48b05147e64ec235812104262c46c2b8d050aa925263a986c52fa251d487e821523ea119c53c841514ee031cb5f8c6d09c2095c4a44a2b9622323c5158553152522be2e788af0dad1fbe5dd87ef04013636174974886231dac1884d8586ba081a255c037007612aa6c1c6bd255d359628a8d649aff5b5c13e44ab89d612aa6bec03103865d7422947fb82620d6c66587fb22bd35ee5c983dd162d35d693b9970802f005c92c4d73802e59aa6b7c0171add35c600b92309acb005cbf14d63802e5aba6b0c0172261357600b992c8aa7005c2a94d53802e45aa6a5c0172b8d284600b8a10906f005c41b4d49802e645a6a3c0173181350e00b97ae82cf005c0b34d41802e4dba69fc0172fdd34de00b973e9a67005c8954d31802e595227dc01709f534be00b96ec9a5b005cb774517802e145a695c01724a1348e00b966c9a3f005cb3b4d1d802e495a68dc0172ad1346600b96809a2f005caba4d15802e4d4a689c01726a1344600b94009a13005c89e4d05802e4b5a680c017245d33fe00b911a99fb005c9694cf7802e471a67ac01724c133ce00b922699e3005c8f04ced802e4722675c01723cd339e00b91be99c7005c87f4ce1802e458a66fc01722b500ce00b803280ef005c03b4cdd826665fa49eccdd127a41dc251906c927b129c49e4cdd9c1a38242508e0699b709c462e4cd99c2a09c480b4cd78e222d0c1114cd58e424922669d8ef1413282447649cf8ee26142493d48f2b9d0f5638887070e1a1bfcc4f4371802e0f9c1ea935506321dd41a189cf20b2249c291871704820dc4b154cd1b25e6042667c6cb0d860862666c017248d332e098810a998704cc299925a997b1a7cc6f49d9809627624d3c361134d131606884c4840f03e4103403d861600f265dc0d52da1328e1ee9862992f) (q (ReplayFast.packedGroup 6 0x3a641c1839da2fa4e221c1cef505ce064c0c88f2b05624b520a8c01127060c5c384834700a246148a9862d0277060c0be87150686020c293842f1a3d004678d832b027600441a98317270605cc0988231073a3abc42280f90fe6332a008c13b00220e0c1fb817702e60cac0a883e4840308043df41519bde3abc7a780f900fa035c02887fb05d209c4771823729d60b5c72396c70fd2498c400809902a2358c2d38a5e8ff7035c3ff8f5287070044028938314fa0d1c38487150636461411b915329d618b44b6838329d60aac0288715046e25b416b82311e4637bc723827310590e0e173838303010f967958eaf01f21fea1c1c3432312149c21780328277004409d8317069a08dc1a18cd700a2343474c89910706358c8af413b87ca0d0c82c813a92db58b49c4413b9a16343474c813b031a4ada1f2c01100a2343474c8f2b02764b4c72382b507ca05dc6f7856704e23b8c11b9153067e54d46b1812887cb04ec0288a7d068e048c11b81b300ed00460088f1a870325b41f242018bba4e22008c2011dea0e04173822906564a940088f2a84030e04084831707164e0c3a783f70f6e3d5a008c35d02620cac1ce8845102a1fcc82c8ccb002203e41008eaf0556062420e52a586ba04c41ce8845102a0ac4cb080110ff50e0682c8f1b1d324af474c8d0d1a160e0495392a51ead4af609d8ef51a1a342c17392d31c8e0acc96a8f2b031a04a409192bd08414b561fe835905b62b5a969c13b01c6062c0dd98db02514af63a6831d27c14ade210812902461d34a564381831a0d0c4c8838122bd4a9e3a78317070d4a963db87bd07ee636c0da8a7d2a5d4a8e1a1812302520c7428698db139e1ef294dc547253304fc2bc529780764c92942c7710ede1ee2816d48521da171c8795029851a5dba7ddc04b00923eea811c22d04624032114d029045208cc112902c845340a4811822920a940a61138235046240a293dc229046a3ee27dfcfbf044e3f6293cc36f312949ce0c6952ea4c312f4056525b826a62ea92cc2352fb5495e39392518d4e5c9a64bc327192d0e5e2d793c5087d0d961cb836502661d7a924c5eb0c76334a923c44d0065431e32098709b570acc6d5437b8a860dea860c12f1d6d386e2758aae91673c4c7908edb11663c0a701ce03218238ac2508e1aa183128c25290c69c07430471184a721c1336623b8034803300647018cd894eb3c747248eb11d363bdc0988a74a4631b24bc248cd84aa2332917c4490065489e0ff8c56a41f113430a47fd8ffa0eea374c3df04a21a8c37483b4a3cf18eca4344a98d2e22e443e84a926761b5a8f0cba511a22dc28efc3430be61d4ca7b51d184ae47262f886ab0d1d213e128884e88131ae420451c7832605ea8b2c6a331f1102612883df2a250f9e1f384089107013400b4881847e0a2c1824867894211dc06c84f111062204433926322ca57ba143c2872387070c0f851bf8e021c5428f51a1826e04e475c519f94a229842d98a52a327009c08d80c8a313022404782e0a2d7011c17180b100021f12448c1371121110e23b844309e1459e07e9706a2c703742528cbb100a201c3f9926328aa561a8afd4ad2a5d456e3b39858950b1c5c525d1310d1d1d162f4830b0eda1d14baa8ff09487072410d4a399486292c51c98711509429e13885669f7b395c7de82b31f913e567ca835b214d02ee05d84fc8ef30c2c3bc4d49ae023522899c0e500ed2a2e5458de901ae3c0a545c0d901be378a53ac35d226529ce5398a75151545363398632a27f44fc6f480dd1bbd44fe06c80d51d8544f621e845304464aaa89bc04f00a20e12898c1cb04d2009c194512ba3b2071cc224fab80a208f403b49dd826a27727d1c1c503ed31c612898b2977313e403b4b878cf219cc026805309c929d653a8a7a961b0954ac74a83846a04d463883a084eb09d42fd8ab894f33e8c7d586d51f5929ce5398a830b5a29e2539c5b10b5e29ca571c67b0ce6655a56ccad917722e1c1ff8b0c95b32b64571840516b12b66201840115b144761ae92faa23700bc01883288aeb01d42ba50ff8d4a0c423bcc309153d1b9e16a84cf0d1d197e32f86e70ef2163a864c1b50bc1126e39183dd2325126624c849b0065417e18d81f2a08f34041a7501f84aa100c1dc50118e2e147c21e82229fe318dc9ee452d8e76231445393d70c3a14b43ad4dbd8e3a21ac45385ff0eba073c1c883489b4b0e4c39e875e919b1aec4664d89848609241a64c678d2e13ac9d94c59833e068c0d88126961f325420a868d19e2083cb5f49d1861628ba4d3c2151b49256e6b197f900ed24b62b58c08917b2f542d38bbe916709bc1988a9c915f1af435c8b0e910b0d040f847d984b2595a3b1c2570ec51bde1228241053d1b664d395de8a7b00dc06b9220887f1cdc2d78798885b0f744e84395872a17e42168af90f6656fc8238aea885b0e542dc86410e3a1cdc35c853d15d62b9c394842d15ca5d2c21e8a0f1b12534cbab80df116a4a5488288f5255e1d7409c925a885b1ae439b83950b721a4c4a1893f202e2ba4283856b319a147c578843d25aa283c6c49757027208c4c7443958db210fc2168aed0c8217e41ca85ad15ce1ef451d8ae90a0e1b2437b96c3303a57e43a68ae515ae2b7c1fe86ad09161cf41878885141e5e7c3ec48858aae170c2dd951f0a9e) (ReplayFast.packedGroup 6 0x3ca436c8ef0a08f3d3c7a485c9208d3cf615a856687073b3406d8f571e7a3a6c77283831dee11d40978cdaa30b00dc66ec04719b9411e7658e991e9237bc79d8ee301b604dc023803708e614cc11587d49e7304f46654f359d9a036c79e8e9b1d6226647aa4f1580da0e8c0934df795720ba45774d7f826e35fc0584de59a3e00cc0e0834e9aff04dc000807b1afe12046f54d7f808a4e6a6b3c6c90e5e43ecafc8844816365340584137825e04dc74a482b890211d479c44c59c8e01ec6f743a180120b9c1d0814101e231ec0c084c51ace338427e9155031205540a995fb0a0e20ac0348241208d20ae66f882b0759359e63d80f102824e24a4085210e2a141c27e834f19c24b9425c82412bc601dc026802303e65a5c15244c580120e8426280f10282636c2ed94812712148438a834f19c20904af180770c623d5c6b1c9af0c7626da63dc0f102820d0c63d85db09fa55ec97280ab0a4e1c541a794390482008cb164c7ba712148438a850b09760d3c229824127622a0eaf99640898b03c42ef8a8309f90e86004818301da2eec0a284c5074213f438a92e501560d3ca1c8241004601da262c00902fa060c0768bbb028a636c66585b918f633847ab82331dee3b3406d8e9b025e0afc36c880910163cb44188d6319fa09ac17984c50556576c7244d63893a12ec79a847b0015332e03683a3108931ee5dd81450bb253541d04bbb830605f404193890a421c5428584bb2c824f2c22941d98bee19d438993bb069900460c9917c8013004436a800903b23c4a29ec04b254107660048f1d0a7a03c40ec89352b9e2a0ebd387be94fb2adc1748aec8a7b002478e853d03b3002400886d51e2600240ec85df1e3907660048f1d0012004453e8bbb03b20fdc2dc85d9298e2a0a5ddc0db01ae37da541cde5006e08cc78b8f151d72468424082bf2a3a201c00389bd1336498c2d3809894fb076478e87fb87e60fdc1a185d927121c3438a850b0ff60d320ecc1d9030526ae3778182926b4e2438a87bf07ee4e0a498c0e709f9212632181da908b03f409347fb81da335c2ec8521097659cc3db87598d922c120ecc34327060d1c0be871501064e2429396410ae207a49d8968a8013004436a82e703b200243fd80d705e2211401f8f470eb22a2a422c32b07ee0fcc0bb817331a22adc6f685a50b522ad49148aae8ff7076400886d50ff60fdc42287bf1e8d211600487fb02e605dc1f981d9002208cc07888451be23ac401b807d10921c54283834d2bf63d2c27e813909021274972809922da498ccb48ef6909300dc0789389028613f40dd849d0132585c3ef8e4909a6062c79e8e9b026257da422c7fb07ee07643df47fb8012076400886d527061c549c4803f1e823c847a387591bd209cc3df93632f4e6434ab59275155e2adc2d18c748eb34e0c38a83430a4e03a41008757af4e6434ab596a8807f4e0c38a938902860d0c293870901e255ec0dd84fd0302055401f99230af100260ec800900223b3436a8ec30a7b14f4377c3f70f7d15a618e83430a4e335c25c967f1a0114f69c187150741076600480110daa0cac2dc81d906af05447628f4b0bbe3cfa0ecc23309021d642b4415182a2176c2ee8f4682a33b0c2ec8ecc8013054419580110466036c82c800906ae0fdc3df8f510b7e3d52004c3f307ee0f6409a80db034a08cc368832b0b722a0c15f86410eae192440388091016204429e817b012a1fec377800903b11fee42287d312f626f43fd8934908b25dc4dc89310ff71df41288d7e8a7b04d42dc82bf100e498c40580db150619243ac823318f60f6436a814902ea0e0c29e87fb000e25ec4de826d01320c3c3fe43839be237a42ec8dea82a3036c008823327060d1c0a88047108a1b541c14845862e1c2409a81a5065616e4541813b0c761924a8e89ab0c5a461431847fb806e04d406d823315060afc32488072a3a498c003809682a3004436a8a7d27061c5418b81510707036c119832b07060d5a1d0c343030655ec2934383a7061c540d283430306149cabd8f410b7e3d0a1abc13513462a0c4cf86492a390546c6d93890ae2049c74d85d91d25004678d815107ee20b40088ecb065600441c185b90ff604c4084823102a20fcc1fb90590686036c15f8c7b100a20241a9835b06ae49b442483a11e562114757817b177653ac20f841d069a1c5418e831b0336149c10f8081285e11246964bbb85560b5c5dd8e46908b3cac1ec814902ea37bc42294eb25b23b8c34a871b04e20edc556484585560b5c6d38e46870700440a883831089200609a88012b3121161fb882d8f7e3d5a400c8492bbd1fa607684fc87070cac2dc98db07061c5418e938904623a6476580db18f60d4c09f812687071fa41c1834c87ab636c1ea47e9b1b616e4118832b1dea3a6476580db026a31ec1a983591e56200475787e907ab0f549c993888fd3036c0cb87e91c8d20060c991f08707636c2dc83f3065645b497282311d323b2c06d813518f606bc1a9880529d649b4155838302f63abca1787ff9302391a1c1d1f102ea06446f796c71c8d054678d938300220cac0a883830ff616e438a83430656060c293957b1d963d147a785cb0ff708c477a8ecb06ba359a1c1c011070605f23f4c2b3329d0e0e0a8838287cb1efc3de964b220504ee029813a87074e0c18b871514fa)))) (q (q (ReplayFast.packedGroup 6 0x109e06d8f4f1d3237bc7718f53094a0e943ee8cba86eb051407e960b01ea3c5209dc09b02760d16765833d8daa3b0a15fd62b04df09041a741dbac7e137209dc4d10012026c21386d503b605d40a28e9304de0afc1a787090e2a04ec40b42bf825e340c06d808304820afc77686d91e4e1ef4397962a857f0d0c66b814500a2070467583450af20dd43a8915284df04bc0238d030466036c1a18cd7028a16e415f88051012202c93687f304de3c9c22f8241067a58ac1a9917f28d6042c798800329291cbe1a18cd702ea1e94a3183450a12541420c985488bf0d3c76d813b05ff260c79b426f825e036c36c8eed19c2038471f82b50169076e04181750136002411986d50686335c1958f211e82340c7a185bf03562014403881510220bfc2838549125a0d143208edb04de076a17fc72f1e4e340c07e804f028a2114b0582ff06a60dac71f8eed19d606f4a59442782ea1344004809b084e3a64097809b1e8a3d3c2e582bf100a49b406d800909a2051422f822505d63bd405a8ce101c2391a22fce99025e3d147a785cb057e2014936880b008e343406d834319ae0514b198f330a36117c120834522fe04dc670837501c253ac99f8e4688bf0d3c771813b0072276479d44278106013c06d834319ae3d147a78d0d0b9606ac402886d24da1ffc29585070a92151c38b8f3b1a3e109c22f47ff81fa582c17f8e4728363bd2268c09b0c6213440c183f70ffe1efa268c09b09a218c67ab85338daa3d1a268c4d10ffe1bbc0be44d1813605d404193890a1614341d084d10daa3d1c26886d52712141ca4085212bc618c428687ff01360024416853289a33d5c04d83832712141ca4085212bc614343ff8009105a3b2c7a28f4f0b961342416d27907c91ffe04d85e08baf20ac5458de91e7e3a4c8c28f3685ff04f417f45339dda3cfc7498f370a66186c5f544d19e8a3a647a48ef51e7611f41128533131e33721d0c0511bc90e0e06d80df1fe50bfe1b98126826f3d147658e991dea3cac06f86d88137002417383430656139c1d083f707e60d0419d8137034a0504078817702e6335c17f85570bb61efc670915509fa5d0424e92e50916134404d83830e0e1cd4afd89cf0a8a574c53e99470bae16bc63a409b9a7635ac9498cc91af201f404d44d187420fdc09b82ff0bb620b21c1c13705fe176c00483a102820d0c66b833b27c215e217fc3a1026e05dc078800902820d041fb93892902148428685071e2a3384af1838309fa127417f84730f7608cc4158e9b1e963b946f8804702666512239d56f1902532a17fc0f10282338419582fe87070e8409b93890a0e520429080f10012050467095e30a1a3c540bb81a50682139c19585df07050e96138809c87070bfc41583571d363b946f88ef70266035c66d42ff9d323d246f78ee31dea3cec09980d704e211cc62e413787420fdc1c187bf1d9a0e9417f80db00120e0c1d083f7026e05143df833b06820fa41a184d101ce220c67083a30af2335c28389cf24d23cb474d8ef7025e1b62268c0db1dca39246f8807b13010e960048383026e05141a1957b29ad0e7606d8e991dc63ccc79d812f045627c217fc00907060e841fb81370f7e0d0417f83a5028a220c1d1892b02f6064407e839c874b05ec173872f1dca39246f89939214d0bfe1a1957b1256149a09bc38300120e841a084d1074a032c07387ff026e24247428eb31d8a377c7658e33008e08bc138848102660bfa09bc00907420d043ff838309a20e940738e83046604dc27b80cb07ee0cac9c485210a16114c2fc87bf1be23d2c77296c5006e120413895968fff0e0c1d083f70ffe1efc76647ff874a01c403983a10706134400483f307ee0b9c9c4817b0a16141c1d691671ace29dc3dd8edd14f90e960048383074213443ff94c706760d041f483f307ee0d0c291817b0f7e141c286948109fa122c24e832b1d9a036c6bf804d0112134c26a83a519d605bcae990471056071c0ca8deb14f935fe6f896171c911ffe09e834300da148c1d1817b0a0e2112268d57b0a410e0e00483a106820fcc19598db09f213d43ff85570bb205146708d7f09a20e0a407c0d101ae37521c1c4e71d9a0e0c06d84d31d0637c474d8e491dca3bdc09782710566203a268c4f9028a33842ec84f507d20fcc0ba80ad285e0214af983a3033616e41738ecd1e6a134416f841d1d623a6c724993924dd35fe79c8f1502f6009c05647ff89ea452c27c98db00120e8419d834107d20d0c195948127121484285850d08a617e430886730cf219ec77787ff02f60e946bf89091d663a147628ddf1d9608bc13881db008e120409980d728290e96286850b009a0224269816f19d618b464a81cd27220e946704d7f826e036c2dc8e83046637740238d7f1c8237447228481006e14c43ea4d7f8466036c6bf4ddd826e3a546ee8e310352120401b804524453a0e06d8def1dc6391c262898184e265f23ffc00931b613e49c4850d1dde0e841a083430a4213d428584530c2219e4339948107e605d4056942f294a01e42dc87ff1d0a3a747628ecb01f2120493f85311d911ffe27c85b901b604dc27295e3047633841d2821705561ffc4c096210fda02cc72095c51c69260671889811d051ffe3ff8eae9ddf04f478a4edd9e9617247a84deb826e3bc42e48deb1dba336c7774ef19d2e) (q (ReplayFast.packedGroup 6 0x10bc2268afc827700241738343067a04ec124884907ee0fa419d86ef0f6e228496f81452c5617742ec91570d86134487d841902f603d4286850930e922861a18009027621243778cd707ee1edc19d834107d20fcc1ec8249067a531c9c4852129021954a3686c3224a181449692d90ffa24ec0bd81b909a11ff63b881492ee2606c45087fd155a0c3c55049818e363682450c2e911422b5c1878ade925b1b0cb03834319ae1dc4bfe97812ee233ac49d817b125706e4af94849801204ec19e884907aa002242ec7710d8659fc6964849a8da0dacab587be86d717740c1413b867a002431a82e7068604ec1fb83f30fca1efc3db85dd0bb21dc466b817b10ba212438a834d1b120dac32a860703ce581c361967f19d5212609d83f307ee0b9c00487e50f7e176419e85dd02f6217496c814931b61edc1ec905901360d341838709063a0c6c42488a10ffb2ab45578a95157e09543fe48a185d2385456f8af504a21ff2424c34319ae291c29396cf0892212432781551a5921761a183f719ae1edc3b890590d96217438a87070a120d346c497fd2ee2181c32b485d87ee1edc36583430f7e335c3b898db07e6416404d8527069a1c2418e831b2ffa212442597710a2e46c434692ce909718143594849ad9e520c22486572d2205bc11e808900dd022e026808b038633aa416c715271120ae53e92d90d2a1e04482887d105a2abc4158ab4905b0ba470a8aeb105713acb38481584c64b6c16f47e580124e242908715069a3624a2e433d80120d0c19e82490fca0fdc1a0833b0dde1edc66b87710ffe51b496f81452c56581c3a586c322ae134487d946b013e0db430b8ceb0cf607323ffc7710686335c0bb83f30492148432a946d0d8619743028b0501da17823f2c009067a0b9c2d546d980ca027ca3681e719d5175e0688e568b570f54a3692df028a16ac04d81ef03ce1c1c28385790bb217740be808319d60194be88cfd0d0248122d5d4ff06860d3c31191250e121c5418d8527040211340be808300660194be8968d19f90f569c485210e2a5b2c1a7433d80120cf409983f707e60f5437787b731b615c42d582430136195c32a84d10a1614340f39607013e00ca2d5c00906860d3438a831d0636149c2d5807300ca027c92386568b570c7418d870909ce00247d584d100d214cca1780ad005601bc26e4533863a1c540518d0089a31954b03807687ab0d0c66b800927121484386871507a90cf6004834302760fdc66b833d069a362404d870d0f6e195c32a86c303ce181cb03808719d50f566c4834d0c6a182c0f986511afa1b1c1b5d2d9142637da19ec00902760cf40bb817507ee1c5418e831727121bbc3db85b931b615c43cb81271d86036c1b5433d84e21c54285834d067a14841c0c5d90ddd0cf625d95e084e30d0c9c485270bb255ea09dc00902674e0c1a3871501370d0c036d6cb0a4d002604d80090a663d5c004c33d070201b4004813b013606041fb8341040216ac36c86d51d26011c11982e715163aa46f48f3f1db600dc240813304e235d219ec06d068605dc07484d100da002419e83810daa04ec04d83d502ee03a49c48715069e09043ee814119be3aa479f882b0bae1efa3eed7a7321a55ac056802903e5175e2dc83a11e850f5636a809b1d250e061ea838100da002409d818107ee0d0410085ab0bae1b662ee87be8baf037c6f78f4f1d323b8c7a484a5008e08ac138813308fa461a2d5c50d0a0e54bc277c1b50f7d13462ee87bf2f4e6434ab580ad005250e438a87570a4d0f56004806d02760e0419e8f4f1d5e3a641ea8f490bba1ef43df87972f4e6434a17845f9c8e51647a943d59d5e11f42e38f53074303e4ac5433d867a03a40bb81410bba1ef43df915510965e9cc86910307ca02b491d8549004e049a1c0c09b1e890cf60bb814127125204286850724e604940da83e48277026c09d863084e7584c0c280fd1322048a09dc33d04661b540368009028204ec0b8817301360b9c7908f411bd209cc1c085dd0f7e1ef4bd3990d2ad62ae4320863715962b4c253980f066e3cc21c0c1711bd200dc7498a8b02e64e24a4085211e7e142c286850709025a843ef809700f201ec1d08e3f2bc6061c2eb85b913410cf6036809b06790dce27484ef178904eeb09813b0a0e1dbc100433d82e205cc173832b151637bc7a78f231e8a09cc252809d0fc61f9442e8887067a17741c0433d9e9e3d2423e85c709e104ee1a18cd72c2606144c892a280db026c318813b02f6026c036833d1d9601b606d806d0276026c0be83f70f7e1edc2dc879706e61b541b5ce931d523d041b58f4286e71e5c2dc8e991e9e3d4c757836b825e16040d497b9100901b609d84d10012051404d834319ae05f41fb83f306761efc3db85b931b61dc41b58375068a24bc06d806d0daa0dcc1bbcea91e8216047a143758ee252dc3d294ac86e7067ca1792e518e901b60368f4486d7636c1a183d5190a0dcc1bb810106d501b63cb81451e9e3abc7a994590b02391c070942f00da338424e83a32f1616ac03588a11e7621ccaf8413b81360d1417380090136134409d837508be0cac0c1834104661b5406d8de91e823a4c7a18edb006e011c09782711976201c404881110921f4a1bac18307ee1efcc6d837488bf04ec268809b00120b9c0c183f706821efcc6d83751e8a) (ReplayFast.packedGroup 6 0x10f4a638175049204f41ea942f0bc2066c2738c6d149a29745299109237a59c21eac521097617821b6ca5d0c82295a124c7fb0bc102e69c487150a42060c0be834f010602e409981ad80460194a1c92e519f904ce285807719d602a40f384528173060c5dd852100e21d5c2f087be816f06dc0dc807680df01bc1f983d5026651b40a282491a064f2a037c009016e06b417e806f1e1a09240a080b90f7e1bbcab5946c817306e42ee83d507ee13443db406f881216ac0d692df0dde16ac1fb87b7035a0d0449585070a1a142c38382490686581c36186df28da051428d962b0bb201dc30b90fb0cf60db4b7c96ab006602e403746df8b560fdc3db86c307d224ac28487070e1a13fc0d68249016e18d41a18cd700120cac29087ff02f6195c0a4865d0c0a5dc42f0925f3036139c1fe882a8cb31b8432c86de90570f641d9882b31a22bdc8f08699049e258a415c6950e3620ac37043b396de309c5e68ba317fa2bd446885a7076516ae05b82fd035a00240c185ab1e1924ae05b82fd035a09241a18cd700124e24a3692df028a53fc1d68a4723be1edc6c541ad816e0d0c66b800902660fdc17e81ad0e1a1c54285850d0a0e36241a696cb0a42195c32a860703ce24ac9b189f18012260e2ee8f0c925724ac3db8f0c9257581c3618c85006523ae8ec864e8db3389c4f141ad835a102605b8408835b0d0c29396cb069a06b4034870f016e04cc1fb8cd70f6e080436c864f0c0a11342278d1f11d605ec364967e91d70fdc3db870f0d922b2a42ec6950e366552415d1b70ef90ade77382b71c711b661a185272d960d3418d831720b21934b5d925f066e260c20e41ad816e04cc1fb8009035a1efc20bc2fd1e1906b61a185272d960d3418d8317063a4e2405b81330ae206b4204c2fd067b002478641ad8686149c32b844d0c0a19541fb8cd70f6e08042688d2d10ba027c0bd40b786861b640d687150e0e141c28d8d890cae1954a7f86c711420cf430b834d2f02449433d814519d60eb42bc8077013e02dc10a82e51772269c20b87b71c06293219ec70711421c546c485070c0e079c66d8ceb028624ac9b141ad8db20aac1a18cd70656149cb6581ad049251b496f81450bf253fc30c83ad148e477c10a87b71af251946b541ad8686149cb658347067a06b40bb81730b2906b61a185272d960d341a3833d081201d411e82470d9a1c2438783f70686149c66b8815035a212a204d6cb069a1c3c19e834319ae195c32a86050d8e27c420446d98686335c9c485210e1a1c54b658d890cae19541a68a350c0a5e043638ceb010e59fc2ca4651827623ac2d28bc282772f142d38bf480db03b45414009801201b41248d0d0e0e141c09d946d25be05142bc851b26ea3374686813b0a360024036946d26ea0514283857925be1c1c12482e706861b641a083ad0ca2185c03b867b2df233ac04f817b0112581236ccd0d0276146c004806d28da4dd40a285070af21c541a781830db24bd467e413b9a1a1424283850d0a161c1c38a800900da092409d83350a420f5421e96cb0caa0f641f9946d0cba20ac0a0949727021944a1a81b901e22b4c96c8afd14f92b4ebc090fd042a01ba415c521001201b4a36860507aa19741f983d904921954b65843d1a1a142409d83350bc634ec96c8a7d105616a45694d3b8e2a5e0466d4d0d80124e24036814525be092409d83ad1a1e477a681c317075928d6029806721fa0eb23f2c5a521e5189651a84fc80db01b438a938307e600246c485070e0e1f9432a862502864d8c66ec1b900ee1946450892c8c4b01b438a834d001236243f2865703ce181c32a938307e6141c38887070e1a416409d8cdb125a33ac66e817b010e027c31286c300ee4a443284cdd82aa575cb3f86250d860e2c3284cdb8e221c1c38686c7114233ac642c087081359fc0bd409b8cee1a24263406d8686026c03685270fca0fcc1ec800920b204ec19a96cb069a0c5c66d8c8526c64b4496c8695328e102435c871b0e6e389c99b4c85813604ec19a83f319b64b641a1806d0a4e0024b65834d062e1c240b983d920b2636c0da892f31ce651c35c8c850811336e1a1809b00da149c004817302ee165419e4c858d2a467cb274a13868636248ab865480db026c09d83f300da002482c83430a4e5b2c1a683171426194257ec82b11d62b4e70a990694271c2409d91b29343385455749839342260c0aa817a90930ba457a4651b28e107c7138f2c835b0c74509865102f6007c13180890ad20b7c07a8faa80db212404d800902760b9c03683170e12416419a83430a4e0cf40d6842122c21ea20d6c3430a4e1c4c1f98ad310962bf40bd89f1010206b257ec0892312189416d4ad3ad9e028c327817b0d8e4622036c009068601b41a6440993c6309c55f8ba308122dba424c0090686149c424817b02aa0cf2328d6cf0ca2340219ed6cb067a0d32565cb05010e29de0328d1e94275b3c299865180d2228432848498686149c04d8cd707e6002409d83352d960d34387833d1342027c42586cd16090cf619e864f1092195219ec6c70679260e18e96cf130634024f8c7090e1e195c32a844d0d8e22840438d1e93435b3c299898380d2195a49dc533285d24b64a282e9126d228636397d08137002404d834690871c1cb03884319d52126034844d1a3d0cf638497d11a3e))) (q (ReplayFast.packedGroup 6 0x1e40028009046e0e041d18f0c898b39bcb0b8e108747092403c823702f601a4037834305fa08e403687090e2a0c7418d852704de636caf18cf102d509be387807300d213f4366826e87030e040c14147828e394c0668df484df1c542b4423780f200241d187fe83bf077c1378236874701e4124806f00120e8c2dc84c5048a14a2262c005074601e40378009227e210c0a882ab05f90e8e03c89aa84df03640698dd4846f37e40668e5683bf035406e80cf1bb101e6124807500e601a41a18079010209bc34582372c82149c286850719d63c540ef834c846f1a2c124807904de01b400280091e1a13141fb807500e60d0c66b86ef31b61edc3b8837524be08dc1d18eef00d61434a5685270f46460426d4237868601d41ba806d06560d3411b8f031d6e3be47738efd01ba2002345c24900f209bc036942f010213140ba83f700e601a4002834319ae00244ef81df069a08ec0e6867b0d161a0c346825f227228d42108f0c946b01b41fb834319ae0024260946b1e1a1edc3d2819c93bf33ac2938107245d09c611b834c80f3002403c8f0d049213141fb800504e210862ec87be84e301e412484c502ea0fdc00484de80f3092403a807300d200140378343047e09140368715063a0c5c2998527015a5aa48c080790c2219cc1388421024e5564c6d94b51eaa3b347248f471e3a033c09a89de884309241a1807300d201b43848271047214cc056808505fa01bc11f87150a4e5aa4308867305ca13140ba831707d2066c3d484208a331464761427180de0924036871504e208fc1a180730a4e01a429996a90c2219ccc6e45199c663b1c76494591d3913160398069002e14cc67e424980120924262851913565c5c786492b811201341f480fd2c1606442a4892a8a7b41ec29e90728a3309240048a350a3229cc3ffcf0d06821ffa539c519098a0014523d29b09b9146651a8519067928d62628249135526c6b1e847f008e04c411a927692f33a4c2e58e9692c73de42df8f7a898b09240c183f702f60014037800931b613142b8804d00ee0394441893bb1b605ecb0585b90a5124ae0b785091aca1662294cf0b1e0e3c0c6f18eb71d1611fc25290c11019131629484c510873c1c7818de31d6e38e4415c4a5288913162b882fd060a032c26285e48fff0bf41558e491d9a37c474d812f1b4d131615587b72ef658ac4228151800205446ef80b39c6658c476340018ff616e40d48805100e202493692630166001c00084c5016a38ec92c8e3e816702cc6e88e3f2c3e390a3fdc135025e3a323d5c41b034114a62ec85191e190926004806f000a14a4124921f1e19092637782488dc316ac84285c520ed16ae2e585bf20f109261a18cd7049258ac3df92852f4e2644a478cfc8a53487c00280090a5216ac78646df81da17922d5c57109f6487c2ec85ab07ee05d426f45ab8ae20eb418b84fb02fa0d3c2d587b70ee21d3c397956e8b571764b3291028a5300142b884fb243e01bc004824907ee05d478685d909bf137c3db44fb809a038403b44df8f2e10267518f071e0638e4a2c8f0887ab1dc4094812506ea1d3c8c1424982fa020c12443419d9a3d442e58f46856f507ca0c8e6684df013449d424986860d1c9c187150636149c0f992e5089a29dc67e41ad94921004530412b9ba6393cb0f8e50800b4e2438a8009000a005c1fb806d025604ce3df8f0c8257178c9c48715000a005c1f483f70a1a5204a6387b7025605ec099808902de0654ab7413380de00149c48715002e0fdc3db812b02f601b41f4850d0a161484a63813302de023c2f081ad04760e8c12487a732dd09269c48715000a005c1fb87b7290255ba0d6c34d03da13d4229413d9e0e3c0c6f184a5056d04ce0bd93890e2a01a428394810a42055467581df069a08ecaf19697039904ae290812b010259042f0412ba7121c5400b817500da0fa403a8507290214841a18cd701721784b2087fb010a08ec1d1956f0d9265ba05cc19b06ea067a036c23f048a0d3200bc26f2705001600480051e1a01b4002806f002e02e41f493890a0e1c34a408521298e0d0c66b82fd0a320c14072806501d605ec099812b205a5a7486d8ff482671b2cb3787ab2ee20b1caf184de8257302428394c7025629cc7aa412b8e2a0554675825f025607341a089788257070410783ad069902e69c487150a42060c0be834f035a020c099406d800a178a00bc005001243e4786400580de02e4377812b000a013400b85e0800b002403785212712143405c86ef07ee1edc095813d00da05ec1f494c7000a05bc2f0801f177100160bd93890a0e1c5438694810a420d0c0aa85e1049206843d38419075a0d344219153086e08a475b8ee71e0a3be46f18e8b1e020d7406a80048493141c286850b0686013c0938ceb09f648ecc63845280db01b42f0413d8a321782095c06f01721bbc2dc8009025a43e4124812b068204f47858ed11e123c146f18e8b1d6e00e411784810a62035402387d4856f3c147818a8b1d16330c780414781aa033c6eb412b80de02e4124817b21f2019c1fb87b707d24e24283850d0a161c5438694810a42531c1a18cd700120d340a382b708a618340f380332cfe055466787a70a5204aa15bd48125ca45b40f9802902de5ff48e398b703223b9c77c8efd056e26c2124c6ef0b720fdc3db83d90a42) (q (ReplayFast.packedGroup 6 0x3b1c4848e331d0a377c75c89b11d9507b64608eb906623aca069c0d301ba38ca0f4c23f051607c417e83fb2aaa097c36583c105c904ce7ac8f5d06623d7a00ec221003a04ca0f1c29105fa487c1fd86cb0472098420882e4836f02240ca816e8283379c71e807b2d9904f623b82a8826749ec7df40d99c9a39b47318e5d1cca033623d838c80f304c401a406f8c96191431f8cae80db3ccc747847f046a57aa01fc04d2265008606581df009a01da00fcf0300133c2c6f18ef900123bfa00ec05100ed005e83d847b20d5002609a823508f600d2002c06f000a4ec41f9834319ae0024099801701e2007c01f81810dee050400e93890a421c3438a850b27020d3c2298077103212cc02681ed06060b34147401d828203c42ed8cdf110606ec670813d03125a5cb5f8302802f01bc00293b1003a4e24290850b00da00141f9801d27121c541a781e300f2005c29081332706050403793b103d2142c01081b919be06d40c09481298e0d0c181938107ce27d4b4d4079809a55146754021804201b68fb845280430fcc0c0924b04fe06244ad89ed28fa114a00ec133001203342ee8f0d026603342ee81b9036a16e40a1806f000a4ec41f9823700f233d466f80212be60c0c0c0804d004a06dcba6801d21ca43cc73f8e2d00da036410041b787e60d0c82c938302de1c549b698fa819b00240db8f0d019a04cc0a1806f000a4ec41f980ef2496337c03c8181030e137203cc3f301560a3403c40cd819a06debc18004826701bc00293b107e600240c180ab014e07a40db95cf026507a6055883d271106de00283f30306643411d804d06e206dc2b884fb03d2005c11b86232d1a1c2418d85e5048b01340be87b70a2e1ec40ca9854826704cc066c00507e60024066423b836e17940db857131b600141f98183014e02ac0be806f2762643400483430f6e1dc411d807900ee0094c7d8715270658ac3978818847709ac19581e9046e0d1c15b823b19963a2c7818f0b1dce3b44860925c836f00141f98183014e02ac03793b100125e0c066813380f20a34786407986860d3c1a38715028a01e429340cd846e3c3203cd68900ed007e0bb8132800b00240668f0d00f20334002801f01c6013413781b700ee0d0c66b93890e1a520428381b522be16e438a806f0012005c0b9824484df01e4a408005003e24d4640826e80f3001400f80e3009a050c03c807684df1bbc1f24079800a01e42ee8009019a3c32124d1612d1e107203cc079000a050c066801f01c600240dd818707460602066c005003e038c03782fd060a08dc1fb80c504dd01b603690e708ea4332036c47f08e2435200fc01f000a01b4c5480cd03db002409e81ed0bbe0cf20f6c0f1001213f478697a7290224d43dd814119be11ca09ec0f10bb613f424e97a703da585c3df8e6e819b001403698a9003e002409e8de3019a3c147818f071c7211f42e38201894a4994b1e413d803e04f4002806d31520024100836b1e19033606680d91ccd0806004800500da62a47868005028601b41a18cd7250a092409e806d04010926b1589910af108061a39383063607cca7f87be827b001403698a9003e0d0c66b8009040216e4c6d81b7036a06e44c1938929021c3466f915f02790806002806d315215a20f6c7bf1c2101b600f800500d201cc03a81ed00da060400b8715063a4e242ed81bb09fa0554680406d800a007c0f6806d001208042ef8f0c848b3c147518e8b1e163c2424083a08403001400f81ed00da01cc00484fd093a1bbc262406d80e601a417e806d046e1c5418e81732712176c27e85951a0107b603a801f000a0d0c66b800903da060400b870f0e2a09cc9c4852704020dac11b8de320fa39bcb189088846f08fc122834684031c54384818100ea01cc03481bb02aa347c217881683db001400483f702e607b49c4871500da3c3403684de83db00140b9801f001207b4c6d81b50bba3c341a18cd7048a08e4036870f0e12457c7248df1019a29d20f6c00502e600243778f0d003e01bc122823900da0c7418b81ed2ab213720f6c0750af214acb6282211eae3a6c7588e491e8e37c478e8ef701f2033423f803702624472099cc7b007f00fc9c185db1059007e00280e902ee01e409997a70fba02b41a7801f0e2a25b2099c079000a03a40bb806f026606dc10093890e2a07b2100c005315227c2099c00500f262a4004813283db01dcaf98023015a4b94a1c4079800a03a40bb8009068601a400b87150a66149cb54875703da0d1c12282011e1900160378009000a09241108079030605ec1fb8237011224ac13782710d1617643ff84d31d163c247858f071bc63c04860803701aa57dc4048cba8fff00247e9427180de092403c818307ee08dc0bd808904de0014004893b04e10e061c080d501ba38221c0cdf501b23f22138c06f049201e40c183f7046e05ec044856904df01a41a18cd705fa08fc036870f0e2a0c746808d1f0a4e483c21886b3059d08de03c817b04920014004823704e209bc1c085d91e190e06124807902f6060c11b82710ad209be07e807505fa01b418b826f31b6049a138c07902f6001411b818307ee092403a807307021a2cc6d85e5108a575c66587b7062e1d3c13898b68d17060c2b4c00907471bbc786438180f205ec11b80fd049201d4002806d062e049cc6d8a46846f) (ReplayFast.packedGroup 6 0x520c22484bf096e028c25d80a90156113c21e82230a3a146c3b88005048a15ac2b8834524be466c32782d1009a0b3c27d9471033a054c1e5803285a3497c8cd973c854329745078a5684df497c365977b26090916122801d0892028c25d80a90156113c28e851b000a1efc009817507e209bc2b682a1096e12ec21e82230ee21e9c3d2975d0e2e072c13482d509c109be25d843d04461dc43cb85790e9a273cafc855532463e8c1fe87a719be350cbae913103960b0cbfe82d505a200cc12580f70c6a15e429587fb081228e406d826f12f1091600e8449014602a428e851b000a520c1228571068a0f941c7c3a9075e33843a7838f00d2350a1f2c01d089e001428d851d290609141a2925f0c9e15ac8cd8571089212fc25b80a3097602a4055843d04461dc41e497330342067403b815300660b3c1e5c3cb04963e8c40b8d7c879710f411187710392071ca3587a32eb90b3e16782fc879302a4a384345897e028c055843d04461dc43d387a510e25d7438b817d0792072cbb8841b04d1091600e8449014612ec055843d0446147428d87710f2e0014122874d139e57e4c918d430f4e5d741e481cb226200cc16a81030a31091600e844f0af201d432b8244867b175c15b4245815643e412242a1a4be06748cd9470851b0d1475b424588e60a3200ec01d0ffe15ac122925f2336146c28e85d907ca15c415086c909b61374a3995e903d613ea150d25f087a088c3b896a705060a548ea868a803b1ffc122925f0a36147400e856b0bb20f9405385710b7200140ba82970522466c135877105421b243ac42a19f561344b14864f044217e449a42458a36147400e87ff0ad617641f280a1014e1ecc2b885b9087a088c3b880050f4e1e9438b895b02fa518c1e5833d054209144af896d80a61372150c031038a52940e598fb0c0a0a824afc3cb0a2e0ca420c816e86d30da41d4433d887a088cb53922d04e20a0c14a833d100218424adc0a704d610f41118771052205d414b829d05121d643478fab09a258a4af482210c9a17e48cd89349277036cb4349358ff624d474580db0352201c4088e892d3e3a1a49ac88501b606a44038811125624d46c2969f1d3d24d67508ef313323baa495cea51e32266478848859d463c247808f0301ba26621f2d42f07ca497c8cd84dc87cb001421e82230f6622143b887a70f4a21c438b817d079633f40be8083020601cc0029335229605bcbfe8d31285e1ecc21e822309c219e41f292d90ffb49f43fe43e59df23bec1f28ed084df652cac3409f825e49ac0d3401d8a3a146c002826f05ce1ffc2b585710bb2027c053892b2d9658a42688fab003a24ec92f919b1d0a24d40ba968d28e6136a49acec301be24d249dc0a70ae23eac050856b05ce10f4111851d0a361dc43d387a50e2e24ec0be94730796518c8d8816f083244f419481cb239124ee2ec843d04461dc40ba829d05120fb419e868f0c9a513476180df1d0a24d67dd8eb91d823acc75a8ec91d3a04c4238853700720d7407c92fa925709bc3ff85d906891d6621e8223052e0a7414486112bd21a3a04fc7b305ce10f41118771000a50bc1a2884b0eb201cc032809f129e195c3a586c322ae497c22688711a8605f41e59463065207240e582df25b2230693e88c08eb31dc43ac4885875256343a793e307f633f2438c7b307f620b63b887a5077e1c5a40bc7a328d51ffe3ff87bf321a146c40b948f129e1d348ec86290aa9205e21e82230ee202b467e87890d92021a3ffc7bf321a147428d8005102e6434a528cfd2d521ffc3c491a510e2221240bc43d044601cca4789cf102e0cdc40cd3352349205ea47874d0aa91ffe21e82230ee202b467e91812d52009c04283f10f12469434795550f461e9c1c295f50e2d175e06f85d6803b0884268801c89bf029c03b426f8a3a001426f85710f663adc07596a704de1ffc400c24709a11ffe0758cfd052a0a0c21e82230ee21a2a3eec1311d6607b462e8eb489bf3adc3df990d01d65cd426f468b8c2257a4a4544df8f7e5a9cc8691a52d51002e005868b09bd1d5e119822b046214cc80a472f80f645ecca8880705d255f21f3cf310daa3cca01ad173006a04c41f38fd52b9e3f5c07396191ca900d6023803509be3fbcae780e70552396226fc03b0fa61f7c25395ef001e4c92154c07b006e1f4c15487df05d2025a09dc13b1815005e26f80168def37d47e38f5b1fd201e47e4468b8fbe5272325c64b20e211bc83a464b88f611d483442358a6608d2322c04b008e3e2a31fcfa303ee15a62fb87168a670884aae822889bf11dc23f9070846b08b411a900e88e73adc36a8eca888f3be436a8f1a87cf3f0c36a8fd883d35a9c0c181e902f50f96198927d16510e8e01c85fb08f6111a1b8c15f006500861168135008e0dc411c80211bd23d0479884a7230e0e3623d8f4486e358fc7a2913f1dda3cdc1ae937a869f1dc4af48453067a1a3c0188239199d0cf63b895e908a61a3c88d87a7070909be13781e28553257c93696c6851f0cdc21794b0851b55ec761427f809601247b9427380920114725427180a208e403b426f99ae1dc40ba829105fa50bc1fd86cb058a5d6cbae89ee840301143e988090fbe080211dc23b1e3608bc769423b845a08d4771423789d211fc72396171bdd08060d484eb0b9658e46f640d381a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9cb3f800d00ea019c2b690f926fa195401986330396452c26c82df10861f7653e8765b26e190c1748aaf157e1f34559468b9d6e29f4c9b864305d2386c7de464395d22b943e68af4801b1e9c2f8801d02f61dc43df86a72cfe4694c8687a528d6040c226851b224a15e4c9195d50066072c12e800c81670d8c429400d8ee21a3c2bc852b0caa475426684d904420b7c0ef827301661fec0d388050fe6210c53e89792b0e000c006939b01620dcc71f40b39bbe02cc76143a387462a3c31d8a8c88e311c4499463d8c86192431e8cae8c971bf466b46298a024922223c447212a3e241ae9032888f111c7c083591ee9111e1ad836120550bfe53382ff14f50e8e3208a90873b1c044f74377805a05ba17fc5a7151107b601d8f308267168c2d48a808117041c67340638bea4aaa00ec01d000a018c0a2958d19c20ea4b14978b01161efc2b585d9015211ca06cc6412b1102a6bbd96c32b49022e0a287290f66535a036c5070a4d018e00e800500da127405580a90146520c031817513b65b043df85b90bb2022c97a956f32d60654aed91fd02de00b40fb80d911661fec4eb880d08ee3c7a06cc00503da2304594408b82ea5b04bc487be80c701b400e80050266018c3d986c902fa02ac1fd89db24124794ad24063826601340369483014602ac24e801d0ee200143df872900261ab41f889db0a4e335c38a850719d61b24245956f01b21a3c26083fd01160b540e384d30af2449476b827f0c660e2c03a812d0cae08a417f837700c637dc9cd86430739018e13f864b1e16018c43b8eff1dce5774780437781b63c2cadb896318ea5d9c1bb835d16262dbc5b48aa1218e2d521bbcf9d204e160481242ff845209fc75b82ff1d963afc1d18eb285ff0bc41768a94826701b4a4180ab02660bfc2ec87b302fa1e5c00283fb03c648242048377326d0bfe0cd806d003a1efc39480130d5a0fc429385070e2a335c4ed80a30ee215e40338ceb24561b24ab784bd04be071c1c5841c8267066c03680ab003a155c099856b0f660bfc223462781ba011c09796332c41111e3cb800502fa0f641fd920909ce102436986d514ba4b6438d877d1206229c3b242ff89ce02acbec82fc8267139c3df86ad2455036687c857880db0074002806d01c250bcae7826b321a1efc2dc857109f6088409982ff02ea1fec4ed956f32d60654aed82d7055647f406c893b1492290452f83dd20b5036606e87fb0352202c06c8049008e3a2206cc0dd1276036217fc13300da0384ae7942f003a0bfc3138797321a1efc2dc84470ee218a40be41db9f52438c0ed90de8c53013414b829d051235bc76b84d91d26011c442892b13ba3cdc2378f308c4f1e5c03680e12b9e50bcc8687bf0b7204cc17f84470ae213ec110801d0ee205f40268297053a0a246b784d91dae1fec0d4880b13b23a4402396331e5d111e06d80dd1f4241dc83c85810b6a228cc5843898b6a16dc2c085371f4d04ce036942f321a1efc2b884fb04d60384ae7801d000a0e2422381750c4e0a347d582431d8604cc75c87dd08ee3afa313cec309a3037c75b4447871201b4a17990d0f7e0384ae7801d088d04ce7b08f670266128458b44478ae213eca1780e1010201343b8817d08c60a5c1448d6f09b20a34b48872d2a990e26036942f321a1efc2b884fb01c2007417b82ff2bb60d164ed956e85ff01b4a17829102f9089e7f28fe31f36076e2c085b480db007417f83450ad615c42ec84d10c4e1fec12281750f6616e400281a91016452c36484e109ba124c23986790d1a1a143a5806d0c520b7c34582730ff606a44058f0301b33bfc77c8ee7044e58ca036c7fb03b61ffca398ed7047622cc223806d0ffa0e2406c47ffaaaa22541a847fd8daa0e247234627803a0bfc1a285d909a20a340ba87b30ae215ac8a586c909c2137424984730cf21a3434286290c4e0b7c75b868b8d16029c64594728d1705240028cfd00e6195c396852709fe4b64c9b868b02ae1ff2345ca4d13022972268c4d102f909ce023827289a30d142ec82ff09a21a2c05080a704d6066c3d985710ad600743cb829705120fb420486c909c21374249847300a6337c3a5925f04420ff43ff8fab05be10746a1838a8fff001408787ff1896656c52f8a4127b229223ffc4471e251a2e0cd83450f6617642b585b905fe00742ab84d108e605f41228797000a0f641fd87fb081248240d48a5d25b2202c38d86950efa24144819295114e1a2c31a87658eb61cec528468ba5b21a5452e871b2f1655540878df70c8217fca698a4d0eca3d1411683890942390a2ebc1c9006513463cb83450bb214621a2c01d0f7e1ca4c86834502ea149caf68cfc897f141c12e44b78caa193c1219806868b1efc39487e9003a0d1492f87710a4e1c543838507086e13721a2c7bf003a1dc43d3990d0e52335c2938507291e2c143c4817c85ff03acae782ff24be0d14c8687bf0ad611ce36484e107cb513426e4345a43e0bf4bb782390d96021417242ff81d6573c3d387a505fe64343df856b0ae209c4400834509c10f2e06e847f2a390e3e06e81a91012202c3e989d9126509fe023827e868b124c0ed42ff8f4e03acae798dc85a30bfc76d42b781b6037483d424581b60ada00ec01d0892028c054851d0a3600141228145071e10f411187710f4a0da438b4245803a) (ReplayFast.packedGroup 6 0xd606b803480c718f423890cb08de42fa00fc7bf321a0c12006ce8502623ae2003c0d91b3e304a000c001000e0014ab383a8800f00740c18005000258a40a2958d19c25e2c00e8007021e0ea4bbd8771001a15ac2ec817b2bb611ca006c0052c52051491683a92b1a1efc2bc8729321a1e2428396090c4a56ac3218a7d00c622146374007828a1dc421e851b0a3a088c0c183a92b1a0ebc3a7960900d21ec49f195f90ce61a0c2bc8d170f660fea000c0cd00020034003925f003e17642b585b9003a466c01c864f051a1fec06b81af046e0a340958528846f202c3278f4500de0b4429e41df825e04d46f98f6d1efe3e0c13a8f7c811b039401f82f7019200ac04680d388da63fa000c001019b001c1a24001801a001c92f864f003e17642b5801d23360dac0bd80d3019a056c1f683c7078a0bf415586cb13da08dc0ef800081a7007400f817b06d615ac003925f2336003432785d9019a055c0ad83ed078e0f1417e86cb13da08dc06987fc846f0bec0e6823599e2136a066c00d003e00741b587b3000a0fec14982812eea03320a0c53710c5033621e82230ee257a41a788170d1d01e63ab8234804324eca8e897b12a24f644de400b894e002a003c7a5003e1ecc2ec85b9001a0074002836b0c9605ec1e083fb04d6001c03c87fb01ae033432b9691242a01cc1108021028208dcaed82ab12763c0a11bc0d70ff63c0c6f4872f1c7d05063fd826b0b720504aed82ab12763bfc66c8de284031f84439893d013a13c423b8e0682831fec13981a9100a202c9369633028100861e087710a361474425802128c606da066c0d70ad616e410082370ff63c0c7898f451db606bc4058e93019a0f9a11bc12b001108060bd83c10c961dc4002851b0a3a212ca318379233606dc10080d70ff63d1478182d103510806421812b8daa109a06bc0db070101e62ab828d0cae5a44110942d066e00d41ab8ebf1d0a377c75c847700f100d61c080df01ae37e2010d789066d001e00f87b3000a00741b5817b07820fec13580390c961e943d385d90ae215ac2dc800d0ee265ac149828103be1a3cb3a8035051e0a8499884350ff6077c01c81a9100e20249318007004204ac11d82370402391a010c0391e263b6c0108e9282571fec23f823b0fa5001e0238045000e04aa150d96b08e50a3e3fd967532d60f043d287a70ee2001428d851d109651ac147834f2ee2603c24e841903524544403880904e6498c04e8def00de18f43e9403581a63b0a00fc7bf321a1ca400e801f006a0ecc006925f0c9e155c0c1878907e212fc21e95f9074a466c4938579299601d4364956f21f61cd41e682a1018e3c2c7958df7141e2dbc57a83ff17450f363fd806f0746031c10e827f079912fe29395ed0c490e9600e801f006a0ecc006925f2bf2466c49385792996127403a812d0d9243ec1d243cd807256dc31e98e1079900e601c80371bc10f361e6939b00723b421e6ca0501aa16fc70743a58c9e24248b98ecb0c7a12fc063821d04fe3adc1e687d30fbe377c1d28eb2897f193c1d18eca879b035c6ef43b38f7e643425f4035801a007c92f864f003a1efcc8684bf0766132c01a990d24be193c4ed87b10d960e0e3218a7d1bee036403140359fd20e0c1e686d51fc237e47b280d700690ecec8684bf24be193c2ab843d2bf2466c2bc8877025a2304a3e87b10e6a22cc37083b300c5230692f919b2bd263fa459cc09141e300a25fd0f9097d2216adb86d50dc121de327828c900300acbb944bf85fa1b2c3d8874d0af1018e03190e30b7e437a00fc00d003a1efc400801f0cae193c03a84bf0af121c62e285cb1e9920061f881828ef328ec1748a368def168c4d04643899624f43708bc4879b45cc1c086f71f850de6bc5915703920de419443839fd23f447f38dfd1ed20e0c01a40638b8a172c878401f8f7e643439487a50f4e003400e8771000a060c66b817b07b21e24a3181492cfe200403185270a0e1424af6816f032a5ff420c86250996077c239828d2f16603c1e6862b0906007c53e99371bee190c2f486930d760ba45568a9d0ef22c32031c17b19ae1dc4b3f9463000a146ca35884b02de5ff420c913100c61a3c2458452909753942cc480199ae1dc4cb582fd05861eac34797710a12520caf485268ffb0e8c7f943b795ca2f3c5af8b9312ae2c5a006c00d0e5a0edc30b89db2c950ede00e83b702f60dac3d985d90ad6003492f91250e5a17c43b8851b23361ff41f6815b078e0f1438b87a31002212c32a971f0d1e01a40e68cf09003176439686110cf2136a059c0b31df91ff63d9925f0e5a00141fd86ab2e360a8c341868d09b50ede006925f2bf21efca4991a48767036c0d382d190161b5416840b39e561b54793400d81660032081cae5179e2d7c5c98967162d02ce3d985710ad61e943d383fd0e5a17c400e8771000a0dac0bd81490782518c1fd93730d561134a3586112cfe02cc6a180692c0e1952059c72d000a0fec35586110c6a0c1c13583d9224a0ca412c82a305ce5c6c40082f92296040c35d81cb10ba2dc4c6880b323c1072e5f78bfd0a020eca081caf715ea2b7c34a871b076d00363d2872d0be200743b88005001a1efc4e486a70c2e51ac0bd8379039263f2006c72d001a5ecc30b400d8f4a1e9c89285f1003a1dc4226946b02f6040c3df990d234a)) (q (ReplayFast.packedGroup 6 0x443ff978b0f4e04fca5b80fd02524e4ca9e805e8253000407e80050042011400887ff2f16104c02fc03b0f6605ec0be829707f5011692f8021000a011402f803b8f7e1ca4928803a81ff04fcb61884480bf000409f843d0a3a088c02f95f907a9017e01080010252113c226805f02f605f407f819e80bf10f4111851d0a36013c07e815500be00cc0e289ce825310f4111851d0a3600843b88005025205ec0be829703ee18fc3d18d7c825310f4111851d0a360084000813f000a03f40ab8129108a57d44e741298002011409f80b9824215e2022c3450c9615ac0108001027e14741ea8045089e113402f817b02fa02e407fc297285d017e09f804f0ee221140aa874f1a8651aa022c56b0042000409f8005008a2114093817b02fa00b4cb940458c9615ac000813f0a3a5b0c1ea4021835e03fc00081f501fe3b5c02281af0f4e0ff4000813f009e1e5c00285b90ad617643d9864b296e0dd401680fd0e5a145c0be864f2cea195cb4892150c3201cc11081bf0252065c209978907f6312c1358519048a10240108eed1c7e658c78940218496017ca0e8e3d004238ea02fc7f124da221c40281a900be04d42788f0f09423c5a125cea51d4e008609a8477004106fe07e85b90f2e0d4cbbd981b2326146412584091dda38fc76d81bf1d51092e3cb8519048a1e5c204824b1c7a38dc71a8e3b08ee012492d424b86a6092c7568ef31dc206fe0df82b30fdd092e1808a52808b000402281af01fe07d609f824b0a0e07d4293424b8c960dd40fac7290f7d011607f81af0f4e000409f8797000a16e42b585d90f6652dc01380fd1dae05ec0be824b03ea04a40cb82d1051a102471f83e71e2601141c689dc85a31e5c20486d51e9e117c757424b95b6078a0fac04f06fe54f412584df07f507b60fa8f20835f0d1407fc001027e004407f87b3028357e42bc40ff8002004492f81af03da253c32791d5224a050407f81abaffe055c6934141827e05f467e87bf01fa5a342b590fb024d03fe0a080050002004492f81ed129e193c89295cf0bf2195411e822123aa06bc21e8223027e1dc4a49919b0b7248f41fd826b01fe51ac3d1874f108a05ec14482d105ba06aa168cec31e063c9c7898eed0562656a0d5c00507f609ac0d5428f962a2c4c5948b2715aa246c58b41ab851e03740d588071016204441882d10da60bcc1db84e905f63bac7678ee90096496a17dc2b12d3e3b52168ced12d3e3b9a147cebd1d923adc1478e9d1d6a3b1c2c0835916c90a3e7cc8fd71f7216041588aea81ff03fcb61812683db06bc000801124be04fc0f697ff02ae05ec0cf93e704ca482417e8d9b09f507b60a081ec83eb3c4c1988eda83db001400080110a3a146c09f85790bb207b421e8223009e1dc422481f5014602ac1fd817d108a1d3c6a1871683eb51f40bd90fb108907b6000813f0af21764002801124be06bc28e81ed02fa064423941eda4be466c0f696c3087a088c3b88127108a52b40bd87a30eb107b61fd970119f906be000843d0446147409f83d5028315ac3df41318d2a548406b412bb20a5d846584011887a088c28e813f0ee21e941ba94ad06f615ac2a3917d0022065c0bd957b09b903665e784eb1815035e39198108013012c02480451cc1000600280010012051412083ae805300a41bb40b39ed212940a04009816600241a2403b8e5264340fc852700ea535200fc7710f4a17c438b81c5105a0fec14282992e4e581c688401d8f4a1dc42f88717038a1efcc8686a72e2100263d287a70166000400e8771000a007c2dc856b0bb21ecc1b5864b02f60e741e083fb053259fc06b835107165a0c002817b07820fec14c864b0ee259fc06b83512f1600240ca8472806f00ec01b8de6801300140bd83c107f60a2c01a828d0ff60d44114864b050a09ac20e82ab05be00240f689ad045209fc031951c80131fec49d800881af1cb4b9381e50a4e581c67540cdac4e51842b4401f800202cc00f87a50f4e00743b880050306192c0bd83c10f7e1ca4c8687890a4e518caaa84bf2cfe141c284816f099606dc20d868b0fba190a00fc23f003e1efcaf698d68167000400e80052d96060c06680d724be57e4059835101b20a343fd8007026e3c2a06cc43d04461dc42ec810f0af212e425980750d9207d4a0781f88167035c92f95f923360014000801d030603340bd843d04465b2c3b88797089e113430680d90f461d3cb3f9153045209fc087828d025616e43d984dd009a08dc0598447148902ce01a87fb035e20144518131016508de0ab815307f60794019413194be291452c8919148229743b383cb046d04ae00e80012d9600140c180cd01ae497cafc817b01b21d3c8a9844f0f4604c409542379f2a16dc31485b4826315e403a948f021e0a340bd80050f7e64340f881c305ba4c540ac8131088e2d9c5b18b6516de1f345af413190e229f4294412b81ae57e492f919b089e1374087c5d9124d0366306925f087a088c28e87710f6251aca3186cb038a0f1451f832881af00740bd8183087a088c28e851b00021dc400287a70f4a20b4a3594632bea106406b8fa310960a64bb840d78002001400e818302f610f4111851d0ee21e94a31851b105a51acafa84190f4e18348939770819b10f4111877111020a2c11f80e52aaa07c417e933504be1b2ca3587a505c9) (q (ReplayFast.packedGroup 6 0x146cbe385dd001a17642dc800708da018c059852909ba0b2413f8060812317740008529018e1eaa030c06101ba1062030c03904765472010c4f100020fb402b80710bb20084030851b01a61b0cbc5925f2c5e1382030c05701fe015c0ac8153004201841f6800109e216d42ec87710d920f1c0eb809103b6497a048c5d90bba0004364981b2c4a0a342da85b904d61384c7f81b722ba3d1401a800d0352202c09b8200804300040de80710cf21a3468b8057000213c41f985dd0bb200d4030803705a20084aeb81bd0ee20a34048980f2f16135c14c80f70812177400685d9019a0aaca758353006a16e40d4880510861fcc36a810b1d2503362ee85d9006a0542048c4f10bb2177401a806100ae00041f983ed006e0b4401095d70b6a09ac24a8035051a0034048868d0cf200dc2dc877102de558c01696270df255bc0669153083a08a4155814109b209fc0d4838f101624ec29e40cdaef655ca010c6810b6a06f42ee85d930361464b1280210e965e2cbfe94ea804316e400687b302b21a04c0d828d035220240a984390d1a19e43b8915300421ccc06687a503421364031862880431a04c0d91530b7206a440480910f6608dc21a862908e200847a241d7b0361ecc2ec80010ee2075c3558733000e1d2c92f91e528c6076e0db84e083af0a8c30987632f16001a0dec0670aed018627885d9000210c202bc569015613c40ed80010aee01d432b85f90c1a497c2b482890ee20a74361868f027e04b4b0386192c4a0a5c14885dd0bb216e41f6974726e61bfc3808107044e015c15b8d1080af3b5c13587970336135c67881bd06ae06a40eb880500ae0184436837508c210a41c4822b045a41221c4d00b13ba404a1baced9045608b4825435781ba036c78141d783522014403880b114620440eb837513b20d5c0238f6e86eb40747b8838920350d5e4ec96332031089e0008577027e01d432b87710c1a1b0c347974726e61bfc38081070bf204b492f96072c4a17742ec8557044e33c415bd78108fd089eb0385b904d61e5c0cd84d719e206f415b8ec106ae134411383750852110c25090231fad0dd67e3822b1f610ade02580471ec5089e7ef8ed724421f3c452881110ca089c0eb8fb71f6a25c47d941db8ad202ac2b4829d05120a5c14884f10f6617742ec85b900021dc41f9864308b21ccc0ed87a30e961a3c003962500f215dc09f849308da018c76b864483b7000432184591dae1ecc39985dd0bb21dc4ab787a706ea1a3c2bb812d028a01e434181db301e135c0cd8a4e83b716e43cb8007056e06a4402880b1146124c0ed846d08e2276440690bb0942433a341c5dd0bb20a32322c00d051a0adc0d488090c8a1f4a321c0010bb2184c218d62308a210c4c7f407180e215da314c22904fe1f4a306c6550b6b01d42bb456989e217740bd44e989d214a69fc85768a3714544004519827e2112278c0010ae513a616382cb2f1611ca26fc625099508be14992b080f301e43ab9009045e4152213c13f084d12fe35597268973466c4ed44b3848e00fa23fd6f908390a6614c82850382344222fc48b2de5111e11c8a428877142428a948331f5109e3b8812527261d3ca56441981aa3882204cdef1e9e391c4158f4487cf19e49ca40b3a00637f47f98fff01663faa1eac67330d10d666758358879b1c7c471996c8797104c0d0400d8ff600321e3c28526f10edea3584ca86eb04fc1ba43b385125d743ac43a58d62131a1c6c2512b1d0de61bc8abe87031a4c38e95112a310dfe1ca8aee86f32a841018aac86ef212455f436f8e5a5ab21acc72d2d5a00ca0ddc72d294106be1f08aae82831b2c16f412990263b8a000c1af025200042ee8143000a06ec325807301e2038c36481410a0e09743df84e12586253c394990d0926273c293881908a50d3e2d18bfe868b2ce459685a5165d0cc65af84eb16cd0ca6676934485f72c4c1f08aa085e749f4a18429b853658d2168c6792f9d0acea4c8988849725f44b089bf12a6255c4a241f78a3644f20dfc6950d2630520d7c001036617740a187bf028206bc7d581bf2ad623aa0dfc001036604a40a0874d2baa050c0d78fab0c6a17743df990d3016614c28387290ee200141ec81730f120fc4364864b30361ec44e79131031e1a3c8ec848305fa1e5c26692c3037e3c0c53e99370ed602e456f8ae5152a2bc434b8c6704a25eda05cc0b905d22afa0dfc2fd037e10220d7c0010bba1efc0a085070e9a04a4aea8729035e55acb6081f5866e149a0d7c1410a0e1d3400085dd0f7e6434c059853025257543948771000a0f640b9878907e2192c4e795f907fa1e9c0c7841922621a3c9ef82fd0f2e133496181af1e0664dc7a286cf0da207d431d80b915e107d65d18c1b191e2f3457a82550bd60c4442a41af85fa06bc78581bf94fa13ac4d041af8daa10220a0c0010bba4d8a094c00102861774094929b037603c407184dc825300042ee8143031a050205cc2e915422aec9338aac80bf2e8c60d8b6f15ea0ffca5c4045a0a63e7c731945920a1004609f80b907510006002801100020ea43a7836f2add00ee0198ceb0875008623d8475217100762d285a9188100460108001000a0114008803b027e560c12186570e5a0dd4283856b003900ee0028001008a004401087ff2f16017c2b5803a80bf00140108001008a) (ReplayFast.packedGroup 6 0x3d1c003812c8397050c0948037002e4d1c00281732bf60b240468472825b3a04b188e2e825305cc32595fb006e005c9a38771025219544a7864f047a1cb421391b30d9211cc384870713b6041c8cd860509b644e440a868d084104a60b9864b2bf600dc00b934723661b2423986f90e121c1c4ed804d109a109c083919b016e136c33c95e919e20784308403789e2060c00b934728fe58040e585b5043a1834294962b09e215cc2dc8577025a04fc0bd95ff032a051c28c803702524c8c1398229083206a4a8e88050c7a3e5c740904521560d741714129802e072c9a3947f09e205ecb00815902ae05241ec855702511466ba3962328b513c60e58201836a15ca0e5c1cb0922060a0e5c0172bfe104c8d987070e121be49a389db233613c4a2d86790f1a072c8ea921b142608020e5c01723661be49a389db233613c4a2d86790f1a124caf495ff2c02052436498572296104c1ec947f0c22001411b83a91e3a072c4a9839312c113c600b93472bfe05ec274d5fb09a3063c2394491836a4d8a1a3c6952cce60420a3c347028d11fe2ed947c847708ec7c94471826a3c72230d58100ed110e93e8ac088734174806827520d910de8e1868e886b192c3969463043706ec0f283588433086c47c821884ff001c13f4431a5f20e8a210c6552d22183490d8069047a07341ac434f869e2f3a20ccfd31cb610647b58dab1f8110667ed8f6b06ba3f02204ce811f5a401c9378f96876f132c3569323098e123422a40a5814a018c1b5438f97c20e262d28bd486eb071c10b436b8d620d5e144868e868f036c407433f82fa05ec05583fa867b57d41fd831d8d6209641514245848a0cf2068c0d11b550bfe5438c0881672adc1f08b1e803b04ac00e85a501650bceb0b8e2a85930bf48eb83fa856f0e8c87a429d9c2238bc36a8e22853318c4786428ba6fa15e213fcb17178e2e4cc388aae847704bc715872f1cf908b645e8be084030b441fd41eda1c2422436a90f48163388c3978e7680f701ec058413385fe04cc53485a514c9076e53e86f7326d054632880d881ef45647e940d38c960eda038c33f2669005e0008017149d007e70296171cc5005e0008071002e1b2400f80d301ee065408597650ae503de00f80d3002e06540ac815702a600040ed815103060fec21083430d921374270847300a610e4691915681a7005c0ab800103b61b2400f925f0f621efc30685b500e2589437c87090bb20c14069810b02ea4bbca04834b03f203dc58c40d380021b240ed87bf0bb20544b6180170a320684063925f02b2055c0a487710aae060c0eb83d90251005e00080170bb215ca00bc01f0ad200043648201285e122c26d9557003e15a4000815102fa0f643648201285e122c26d80c7018601340ed96c30aae06743d2841307f60d0c2da9625002e07b41a6890b0c0e182c2604017801a0d0c0ce84130f4a1b2424584db05fa1274b6187710e2a0c6c18e8d1f036e351c21784670d2245c400380d3210e005c7e840d386ee4b646fb80d32a321c74989877c844f29f496c85a5326d005e78185ab002e2032100c1512f1a066a0f6c771069a5bf421b41db8f6615ca0ebc4cb2932122c50f842f09b506f624586ad098d06de0cd804d0186018c38b96850d1d05462ee857281ef03dc0f641378d521844be082872eb904a60e58bdb17c222f4a94410f8326575a085c083015903fea62808a81ef0fec07b86d50251024e248809281ef0bcc77d40b38c7630fa048c5bf2b6d022e33a868509810186030834a807733b4917803a80c3417c1a3401f80c202ac00f40638e261c44045401f800215cc2ee810f0b6a06f40388061003e1b24b1280630c1a195cc1d874b24be1aac0be80f70122564c53f95da81231b24270947322024662031c0010ae61ecc2ee810f037a01c400f80910e6603fc3d284e900c617ccbc580b305ae576c0be40b38d921dc4059946302f9018e0488001021e018400f8557000e11cc5ef80a901a6018c0e78813068e2c6207fc0910002007c2ab925f2ade001c384873517be0d2c0318813163102463648001021e16d403086ab012203fcbc596430c2607946308a4e81ff00042b985dd003e0184364817d0122043c2398195149d03de04187710c120a6c0f281ef28c633dc4af871681a71cec39e873916fd0336ba391c881231dc43d886f90122556a059c4e108e619e4a398cf12f164d3c1a8409188b25d1ca28406387022f62030c01f06d613c202bc2c70605007e00f85f50be61a1423680570bb263fa02bc01f000245242f9860d00ae018c14893690d0a1c44055859900c1018e05595ce80c330bca744057803e17cc11185f100ae16e42ec8007198e36fc4338db080af007c33e87050f6217cc2fa846d00021a148a4857507e633fc1818021859605aa00fc05702ea13c400f86b12ee9007e00080210c1a1d2c00f91010a51007e278805700020084306925f0b6a195c1e080710d561b0c3a581bd0bb21dc400f851b00c20b44151825722721382030c609078e079468d89f4803f1ecc92f83c100c21b0c0a98159032a007c16884e0803f4dd43b88609078e10e400f4061a4be1b0c3a5962308a218cc0188c610a35008600080210a520184bc582c724bd0186278805707da00042da83f32316008414585292ef61464149877105021b2c34797470122)))) (q (q (ReplayFast.packedGroup 6 0x415c7e98135028e3844737908d1fa616fc3f340b1828e456414e80b10daa1294217d6171d01109eb5980ab185d108672d96171bfd107687294792119106673f96171c590bce1798e7c876f4c8c1db8458881338b48798e7f2c6243921fad4e10bfd0f0e029803319d610bc29343b38e5a52f2164c2c921ba38a425190c286af0b4c8b742f9a35246d447b42d5aaf605ea164c2c91c32128470f42c9894a129c85e42b79d56567c6f642a983d606ea150c6b109965264b6582a281eb03d4230429585f20bdc03b4289889251ac19283270786024c019428381e205dc31242759ea61b547a1421fa9d6087c18d834884e71264b0d424b978e18dc5e44249a7c63454b86423b892e593211bc289285d08a623a82a8843b014c90c84670bad086634986991571072e5248a37148261c452b410f839e1cc2085c23f25823332083c7910f261be41fa40eba646001a074d7270c9d02b6097872e811b421c21c8e0c806f051c014d0890476400200ccdf51f5e3f1c7e282751fa1005e00b8029027e4d1c00c91b30d92072c9778578803300a409f8019012a005c9a38771011a139cafd80ed0aee46ccaff86c902261be40e589db021e00dc9c9843d2ffe5acca3f819702fa00142728759090618d405640cd95d6169c57b40ad82061a5c256887f11be1b5c35b86bb15e10236014813f002e02342f28578811b00a400b808d02264e4a046c1b5253100dea179107015900a600c80cd01d600a401b8017268e46cc074801723661c1c89387050df21b2400c80cd01d600dc9a3877123aa02340418175021640a49f282950506528434783a3092663ec10c408d819a005c0148037011a041c2f2408d85160232066c029006e006400b9347045246cc06680e981d212ec27a89db0ae503a62f2824928e1033600c8037005203a400b91b30e0e449c38286f90d9257fc11493470ee2041c041817502161e4410e919b019a56940f092170d56146c229421d8df2005c9a389db097e183410e40cda3661be43c88707224e1d3c36495ff268e1dc42729697092651cc90d9153028210740ad8237019a087211bd8fb123e086a083c01723661c1436495ff003200a411480370ee2041c040846303c1041e00b91b30e121c1c083802902fa0a2c2dc874f0e0a1be436495ff003208a401b93470ee2441c056846326160a2414b841d2cfa108430882ab07461022074c01723661c1c89393470bca11cca49942f03da5acc0994029806e006407498150bb6005c014808da68e0234aff40298286005c9a391b30052072e8cd89db0aed00a601b8019002e46cc384870701d205c408398150bb64d1c23980812bfe00a416a8421053100de00b8037268e08dc0e591b32bfe1b2424581952eca516c124c4b90ae5072e0e5817c846f00640ba81cb006e005c00c87710336067402680810826018c8d986c909161be41b5929f07f60014981857284031794113969d14f9072e0e581710031072e00b81cb268e13a40d14037840200dc00b80190ee208dc1248081285e46ccaff86c90ae61c140ca85e508c605f426783568493005c00c8037040208dc9a3819b02160564b59860d2366146437c84bf000e08b487a42378dbe4522100c201006f00dc00b8019268e1dc4aff864b045208dc040942f032a46cc364817d08c61be4384870713b60a2426c810708420eca11bc017003200dc11495ff08265804a3f93470336020c0ba810b320200140a991b30d921c244ed919b09ca5a5c21095e90436040c34b824a84531b7ca474037802e00dc0e5c18f2bfd00de00b93472bf611ca00cc1cb002e006498181cb006e005c00c87710ae6523caa9864b0d921ebc114817b0306001498a83c128f60fea114c017268e15cc00c86c90f52276c0f4d19b2995072e00b9347003257ec9b1847f0996466c977412d82a605543548d3301c61234b9d40e382ae0fec0a9815501c504a60ee831c806f124400b8019260600da071c237063a00ca01bc019092205ec0ab8183002e4d1c2b9948f2aa600141fd86b109be466ca6581952bfd00a636495fb08e6038c064802b092e63ca00cc029003200dc00b9347236657fc36486f90e121c1c382874f23aa449c094818302f60f0428d846d09ca19e43c6812d2e520872096c7070df20014c7d81e90c2104a6cb582cb251e1074aec93fc811b11cc16582fd27f20232066c0cd2ab500a600c8037025204b41458019006e005c01481cb149d08761d1821994c643d20e5c7712bfe1b248d9870509f207849a389db0396181432741e18dce44e20e5d1b313b6133c3a787050e0e1be4aff8771000a060c0bd83c10396146c12483fb31f659cc0dd4029802e46cc38391270e9e57fc00c8037268e07842da818302f60f0428d8029083a11b410c9697028107863648017268e441c8d9874f0e0e1c24aff8019006e276c8cd84e52d2e57a40f08655047a10840a0810702b610720f0c6c909ca19e4b4b91b30e9e1be4aff93470c22454c0a0841d2566060a0e5d3230e5225241f887070a3663ea096c01700324d1c2f29493053104a6aeb817a8033050c2bb95fb002e4d1c094818100320a84aff401982520604002801723e657ec9a391b30d9211cc4ed8a312336485c26d83e70532486c00c84431e4904a6afd8037002e4d1c09491d503964c8c92683f90ce60bf43d782cb056e) (q (ReplayFast.packedGroup 6 0x512c30a8010851352b41be4279a95a0dec09142418e3650ea11dc6b919a1040638a810084630fcc6a94227823e286210fd391043d015e11c805684030c7c64b41f78d3236320fac50b06dd07be249923083971cb490741b789262df20d3c6bb274106463538760830f1c9c9c7415183de5e4a0a3ca3d073d04b6333827880b71c7c02d41298d6e4b9a07fc7731a5d038e3468d2a81733d44052c0a514d902a67408e2f06be159a052ca6b0b4a29c2038c5bf14a900a626e828d09c2014c69140118746072a006c00d00520294038814500220014054401189a6001400883a90eaa5752052c64b0a0e11fc3de89cf06760da4afc4071801a05140148463000a57f414c80710052118c0b98177025a59ea038c0290c96141c0068071014a00140a280a9abfa0a62052c029001a001405281750022066a052c029000a0034283864b00e208c40bd815702aa054cac6918b07f613f412086b108be0a8c18e851d07865a5a038c47f0f7a5fec4e7833b075100a6988800d805205dc0388f51001a01c405480a50ada141c01485a1017203840698f0d1e8e0a647d5800502a20ecc055833f0c9e089c13086c7081e0b72069d553013d02e6006809d015300a40bb80711ea200a405287e9015601c4aa9800d0b4202a406380b8815300a405287e9015601c4aa9800d096a16840cd85472ba602e2052c02902ee01c47a88071014a003406980a90052168421380c704023c32069c0a900e20294014800d0b421fa496880c701560a7205cc2271e190296014817700e24c8c01480a5013e1ab43c686f90dfe02e424584c1112654da05cc4d32a6d029600680a480e31efc23180710f0e1e243b7802902ee00343de874d2ffa02a404f80ff091663fca9686c906d6151c2a081b6815300340148177014b626c0cd409f87f250ba038c02902ee55ec038850731ad01c6c4d8029001a066c063808109aa01343f484b52af61e1c3c4876f07b2029403195d107e209a40e183570c2e47643de8bd7015201c4783837701720dfa038c4991e1216fc75b403b8cfe1a2427240298052027c00685a1007659ec0388f4702a23d42038c02900e2027c01d80052cf6141c3b7872926460fc4293833701a657543a8864f0531034e090854903ed00ee014809f00e215b4283800d0b420ecc071949928fa48440a3803b009a063c03b8f471e1a3d5436a8f570542193c11e94ab087100ee038809f2aa6141c071800d000a132c224851d013652643258093025255040d18d610a92151c08e80d305120cf401d412981c65264006809300e215b404f80292aa6141c1d9849d028e0014a3e9211099614742d08409030e04a421c84c482530fb40944187881e0b7c1fd83510565051e03986570531038e04f80712aa6141c1d980290c9600342d092d109160014071812d009a030c26a84d3031657547868f550df21c0c3848439078e0c744ef412daaa6141c1d9800501c64b44078849d0ada168417984c5044e0fb411d845f0d6214740949541034601dc2a3811d2d2e00ec0ee82a28253141c0c6841f0eaa2cfcc9195d5078604a403b40e3a3460fec358825705460d44a8540db8e524c8c3c685272bd219cc19b84da813f118c038409d89ba151c0cd407b8e9a55bc0cb95d480e34e34014403588aa224c2888554805305ec006c17502b200a40388191006a00343949553264607d4aea87510c9e0ad2006c035005206440c3800d00e23b3403d800502ae0fea03dcf0d01b6069c4038f5524c615b4283804d04d602f412e8077044201ec27e8f470b8a0dcc4cf89a32a3901ee24e83b3013a193c0038e2e806b00a40c38071032202f401a932300f6051a01ac029017a061c0388195032214ac0718c2f09fa40048528f93216a00d404f40e380e200a40ca9823018e0a741f9804d08be04b4c09844b01c504b60148071009a04b49ef82b5800e3d5a14ecf0d044e10e48794147876e132cc098e0303da03dc20e85bf186100a60ba802900e2051c118c7292aa64c8c3c686730cf213940fac50703e9051e0b9802900e24b440a382b50326048409a800502ae0fec1358230826b04d48444231853a11c40d389e3046220145d5926d1c2e584473942b5828e14ac1ec81a1001a3d4476683fd034e20144518f550b7e30242db9565121e1f1c605871b302102c66178f50805305640ba938d313601c4014932330264dc4058807b03d902c60388029001a4c8cc099371026a02c403dd32309fa4a7c35686f90dfe18944498554805305cc03881470052064c2a382b5185e400473e8e2b08e201ea15ac147093a122c21084c505e605ac238822704d60ad2014c1470706127461780288707108417984190b7e2f5a15ac1a70462201c931809d1bb60ad470b4231834e5bd4402823124da384cb638e7080e301c40ca835babf21ef204fc35b013d01c60b98070851b1374cbc92ac80e3118c248847f00e21374232846b02ea075c22887bd0f7e12dc928841b07f20e0c146449981722b9a03cc53300f11246038848da502137223fc7870f7d01c6038846380021ef2142c775278d01c62bd93710f7a1efc03a937d0f0e1e24a6584650a82512c03881750c4901c63648771143e5314b1b89cf050a01c2230c0032b0d110e35882d1099110e653e99470b5e64da0ebd46928fa19dc0eb429d9cb637fc79e8fdc826b) (ReplayFast.packedGroup 6 0x56dc275824a806f0d0401b4035801a00740638090803b002426e8547003a12340b981a2803b002426e846b0a8a151c029800d0a5600740ba817302aa056404e800508c647540568f57068200d421a95b6813b00240eb87bf0161007600484dd08d6014c00685a1013a03bc0bb8d4b13ce03d400287bf015a3d5c7a88293055256dc09594690b52007207ac00909ba16842a285410a56075cb118c2f1e823d4423f87bb0f4e20b43cb877130165b0c01483fb04d6040c27584ed01ea16dc16440f5914a1f8415b40eb87f6080447940e18782036a056c2fd081e0fea052c2fd07da108a04dc143249502469fc857a807343e42bd403795b256dc85b40218d2a46e44fe4009801a48dc2458009006e1ab401c95f900421ef494f40398ede00e4040c2c3059a1a3a01bd0f927a64fe2004c00d246e44a404880372bf2002424580f309ce020402684d309aa02948ea809b25ca15b40028b7b2baa09c408587030e1259a4117867b05fa0fec0e680c507ae056c019409b87b2026a052c75123b255442714081a25257e43dd848b001a0f6405680810137026c17380a500e2297a056c46b0d8a1392048c00d006e002491b848b015a134c26a80c727f20bf4048857a815b60fc0d140a99f2e401c13c8fac81235754381822e806f003491b849d0f7e00dc03a90f927f25654148947b1992585c6744037801a48dc079805723b2002401b857b01034754972828680e31a54b3389fc806f0034079805723b248dc038857b0a0e0ecc01b82b480e30034079805723b248dc24e857b23aa4b9403882cb32d65764cb282d50c4901c60cd817505e6106421080910101002600692370916151c004876f0d5a0fe417e82cf02d500e61fc82fc80431ca42bd4009801a0084079813f04e2013c68e85470a92150c91b848b0012533c01c82fd0d9a05ac06282c500e215ec00283fb04020a1447940718df61c0493083872b8605ea01cc009299e003491b80212bf21eec09f804f199a08fc2a485472aa203cc1388d19093a09ac14980ab050202b4ae880a90842106417985bf05fd0026006923709160084afc87bb027e013c666823f0a92151caa880f304e23464ae982fd04d602ac004818b015215ec89280068013003491b848b0a8e574c17e83ed050202ac149826b02420084afc87bb027e013c666823f0a92554411080f304e2346468e849d015a574400480a90842106403882f3007211c423a85bf2a3a2b6406a8e16815b1bec6e78611000d00862a3800d246e122c01082fd015a1dc496887a7045d02b601082fd07da02b421140db87f60a5421140ad8242574c8f7841e81371ae435b8a92811f33c4bd24081885e38ba038ce1d2c2e39d2008c70f14950036008800d0be617c4038864f0fed01c60068223087a00440388177111e59ea038cdc31ab261fccbb85bf1b9100de0a1857b0a0e59ec1d98136806b372c6e28cc91ab634a48b18db4801b003401b804f027e4a6c01a857b00e2023c04d80ad0246137409b95a5010250bc11b84fb03ea07ac10683591a860732056c09b006e04fc01a800d00224a6c038808f02ea2cfc96884dd2b4a0384a17823718d63eac1f6850e8137023c0ba809a811f00dc09f80350af64a6c2a48543009e004400680db000a02b40b980fd250603ac04781630b32145c1fd868105a2618490d408f8af6003409b872d280e149cc3a816f07f6181404780f481d71dbc9918729249a0df48a6864e815b00dc01a929b001a02b40bd40db80e200dc09f80350af6150c0278011001a07b420e809b02e603f407b85bf01d6036c09940eb800a46340b181610b320fec10d95e90173380c5e2409b802200d401b841d03da4a6c2a1800d0b36026c056c84d09b9026e53c858101ee16fc53d4071806e04fc01a857b253600440068071001a0f22038d553027e15242a1804f0996026c28e946b295a0804091899118ee0ca41fd4035806e4a6c09f85490a8600342bd807109fa039c01d8035026e253c396828923b100d601b929b00e213f407380cb00221fa409f857b006a44a400694cf000a5634b628133026a400471590f51cfa43442388233045101c601b813f0af60a6401b813f0af64b940068011299e4f7c1d190f5200e01c487b4035aaa61ca401a84fc806f02e4008800d006e3d448948132806f00dc0089323026e02b205cc0eb017215b414cd4d9026d02e600880eb053200dc0069813053a05d489780b8853b1aa4a344299a646554cc0940eb806e02b60088298806f004400694cf053a1fa427e80cb2bda039c01b825d129d00de01b912927be02b40758132815b3e5c803908f1c5e02b4740429d853a04dc150850707650a76008800d0542141c1d9829c8543004489482a1001a02e2150c011001a4c8c09b829da7be0a1e1d18f5684f350dc74041378c9e195c11e91d8806b1e34073961480231ef4afc80350dde1efc1fc83f1001a0ff42f985f1002100d68948463271a0d6c23187bd0dde0a1c3d3847f0f7e1e2400682790ee20fe49b8874d07e25dc40bd8b05010e00d42bd807500ce464432a403587f24dc400683f12ee205ec5828137006909e63a68771027e09e201ac035245504de9cc8136850f003437787bd08c61dc43a6857b26e201d40a1937d2bf21b2424583fd08fe1efc1f883f90f125dc40f0868f02f6532c143957b08d6))) (q (ReplayFast.packedGroup 6 0x1aa421b44b78f7e57fa25ac7ed2c2112ce0e9869f04f908160348067075e44da08dc11b040912c60e794be813b100c04e866c895b0524241961a894b364ca114499983207fc57944918a0216b4512448d8b5a107223fc71f1b4911c63b486c1049e473a232c7370e362402231d93717f50a5e2279125052e117a1fac69307e9091e280824688ab2f2cc438bcc88732c645ef839316c110862108ae4886b621c5fe9885310e2fba218c37729a637da217c0452099109e70a8ac888432f442028b5e86f718ec1bd441f97e25ddc5948b7117fe307461385010c761dac2f58cd287cb6214574436783fe101435e85eb06121d041f288e32bce20fc29b8366883b2c745b2839317f90e963a083a488331d244924235977208d2048c7532fca4864233809088131c6c24f43e58d82101418493a931450e963a183a487af2be41c28b72879b0dfc57943c985d22ba21bfc37f15e90f1e1288255152d0e063208380807317ac01c43c584aa100c3cd43c3a7f234621e0c1a1108a067a0b3c16719c50efe14894ae876f16ccc7a43a58e6e2e021d1c71b175d0e163a98384873f1ce41c3c6b70c765f2430e81fb08b625ca1c2c8a1134d0e0e2008b6486fb0c2c1e6432f914e1c7c3498641065e28ba1b1c30906c50deec46973703ed0d56bdf83550a590d7e354835e86e717b4281927086df5cdc36b43698a164dfa1afc44f0e5a5c421adc64127b90d5e8568f870a6242c21a7c9a7161d0b5638282d4869b18ec42e43498806620480f43478e46456a124cd3f04910cfe3a4830f24e10cf653e8c06801b100c00688f086770f9490343298cfa65d427242a3973630342018aec853b0a742dd82a2863b4df4a6642ff907a47b2179c00718224ad461042d58dfa1c4c388901085a3297c5288a53149a629452042cf975216a45d842cb946e297c1f08a40858f474412b95768127098c04942a385464212162c31706950b0e34a93b6856f290452f83dd14910ad648888a712264a543208a2d0e2a6392159c6411459081e391830b0961000e171916b0f8a1fac001941681bb037410342a3a10217247e742a1aaaa470cb5f429da10a41fc2e18fcc853338a471285c31bf50a4eb4a93d085231c1c28f428d868653da144caff0ab62bea143c34929c61c546b2859e850b1a3c0439526815b097c05642838cf60b7a140c71d0eb909e659b86391665091e35c91410b2d08062f4876d06165d5488c41f583ea080211bc337296905b60b68cf284531abc11442338eda274210dc21b17a508be58e92ed162d08a63de87928437156c5ef41ed95620f7c5ca41bb837607b2104d11f0f8e1ba2100c2010412170c2e290d684033fdc7fe85c11fdd07d610081f4841343742e690e883eb07d44e18ff8840316ec2df85bd1fd907d62e485cb21b107b680090eb0b8643ca0f1c0f91b3106ee0dd81e283d72c741f08ab483c740142e490ec83af17a43499144837716ec2df8ffa83172c740028bfa82df302c5cd83dd163d00a63a683430d9200a209bcb6704062e6a09acc2116da0e4c5924133948a26d4524412393c62e645b2810d17f9042e6568bb7021a2e12081d235051903de63485a3186d03d6111843d0156223a075c12101cb10541c240e192264a5406dcb4322310326a79912127e5031607692608173434c87b861b208502c61a785a50b522f0a056c20905bd02a6111847b08de36a2052cba104062db204ed2452cb5026e026896c8123084c019408f881e0bf2044c5af21e501c6a798ab4807f1e0432f877e80731da439f931b246500de5d0840315e500368908da28013002433a800d006e4da401c8463249900de00486850cea00dc111843d0982616c2f885f30f7636cc048987e806f0034004994107b200dc01f800100e24da401c4071801a03cc00487050e2200fcc918d1d246e088c21e99410e2619d4312828302ea65941a693cd067d00fe1ec800d001265043de8037a46e44a4a2184e7044610f42f885f30dfa0b9c968929f0f1e1ae46e68d692b6e04ac1a380710e36169464c4035b1ee1e3200ed5af18190026006801d07f20bf401b80c7013600d423180090682295201bc01d006a118c394878d0cf219cc00484e0806b007400683f9007100aeb1c94532d8d007601a95f90f76003400e809b001202942b6800501520134072803f04e208fc01580892d320b1414a83fb02b60f140e6809d011d00ae006856d013657e43dd80a9007e08fc25993df01ca09c40268005245a00ac1c28037018a0a541fd88f304ca0804193809d88ca00ca01bc09b05fa0fb40dd80368057003404d95f90f7602a402680050ada151c015829501d500ae006856d013657e43dd80a9007e08fc25980e505fa569406481bb013a00ac2298341017102a600684dd08d647547ab834105fd029601a95f90f76003400e809b001202b201ac00d003a026c004852b006a15b400287bf25a2029436682cb058e137427091d900a6151c2a286790d12475406d80e1077e02a4a358430806b0074004800d01621eec3d38035251e0b2caec40358012007405887bb0e9a1dc43d3847f001a026c01a917709c20a340f183bf2ac605ea058c00d013602b61a08a6c813b122c1d2403586861eec3d3877100510076006801d018e0394181823923b20bf41488293048e00243df8035055251a47ab8f470123) (q (ReplayFast.packedGroup 6 0xd6c863825103a64b344b588b507fa0e5417391472e72558416e83bb01a605240bd81b50372467c7d5902086731e441ec8c211aba2e84c678abd17f62fb4185871f0eda17a40e985010e761f5c41a83388c2722e4bf444a389460ea2308c1d30701183639295028c17448c943835a86770e14063833a8c1353cc5d3460787ba2c72302c3432b3517ee0ab97d487070e0c5cc45f788062baa2fac593172d0ca61948bd28be71b149a5951f08d661842898cf08be31cf49f541118c6a18ec088434f89260d3a2edc6970d4a2af22ebd1a9306a2bca2e6c5073001172e52c8a4503fe28ea2e4d83111a9000e0018a84886f000c21b44f1800613c21dfc003077d16f600188e6851b000c146428580060a12040c0030101031600180c48023000c008436b80060daa0f0c00303c116de00194ae8b6b000c40a45ab80062c122cfc003132116660018b408b2f000c4e74575800624a22b6c0031ac115a600192ca8acf000c42c4555800646ba279c0032cfd1366001920a897b000ca3d42d980060b62043c003010d129e00184d88947000cb0444a180064f8223bc0032959118600194b08793000c25e43c58006460a1d6c0030d1d0d96001871686ab07fc81a432997be2d841118bda80431ae401042bd85d20af218ecaeb080a2d9216ac6bd0c72521a14ec7230e422c82123d5290a5e081a10ec71b093e240c453890511721a54a948c5702525da4bdf8049044a13b410e42238e36127c48188a70ece1adc31d835518ad081e39c8206843b04e425f42078d6e6222100c5eb0c760df20f9d475173d07661e48ab2832316cc123414587ba081a0a1c5b1258d04ee36083c4813b1b0404e41018aae0a7207bc725040103d638381008153169c8d592130dc6121437688b70b1d023614f808c80330a7c00c409f8e3e0642045c73d06c901be02c983880c71c943a240598cca3aea02ac7090439010e351884e800701bc00180590286010c02a40598e160b540218003044610f434286750dfa167c02c80630f2a361c0b984c906520c72031c5b700861efa02cccb71b76016438582d5008636c42e38bd680b3010c2de800302860156325857a8087000c11180550b6a010c279870b05aa16d402a8223196e016466384a7177d016638582d50006361c02a856d0b6901560018223087a022c2ef85db0b6d010e2ee85db0b2e11da001c223087a17c42f985f700aa018c034805100a655e40018d4f3286355450a8a1d1a7a07cc9b48a270b5203d44e9400380c617c42f9855500c655e40278d25009a339409780511aee36fc02980a900b2019c0218069044658646638d6d00060d4c1ae83ad1b29018e07b8223087a483407a809f111e015433a85f70dfa192c23093990af618d49dd8145027e07640318d7302ea1e5467d943302751186325846081ef341c02a84a10c9617c42f980f70acd1286325809f00aa11869cc983b1a15027e38582d50b3e027a07bc5c90b4603dc6b88c630c72319207bcd7101ed027e65b870b05aa01546aa857517ad01be33e80530d0a013427240558b721c2c2f885f300de32a4327809f0bb20b542cf82231aaa36ec02a847908c265d4295889088c3088c6dd847900aa371c6d4852f1121027e03786fd0b72088c21e87110be217d404584a1013e1184c7d859e88c317cc2f8864f0cfa1a146aa84db1a8a118204fc223087a022c2f985f10dfa193c33a87951b5a36fc62484a3013e3312250c223087a022c2f985f10c9e1c2c16a85bd09e636c42508bbe89e71c2c16a859e80df15a40378223087a19d4a7385d90e2217c42fa86fd31f616aa23bcc4930fd1186111843d1b3a36c469284a12f8501be34287110ad217cc2cc806f044610f404585f5189a11b42b5822c80df15a42dc85f30bea353c6d68055196e36fc626846d1a8a14ac690812f035204bc111847700aa17c42f9880b08c221cc03784f28b9317c42f98c328b6b17cc2f8864f1b7e17c42f982f28ad317cc2f8864f0e160b542dc82230ad216f42da859f1b76371c2e58da90b9210a4297849d10d1172e111847900aa65d429595ca8b93371c34287110b3236ec38582d50e0a152c6d4852f185a31542d38c5e8b7b17cc2f8864f0e160b542cf8dbe8b6f1c2c16a85aa8b6b660c2cf8d548b5761fc2cfc5f10be630d42f885f318e5166e1ef86da8b2f12846d9413b8be204ec59d43298e0a1a1434385f7258a339c6849985065104ee1118d5f0bf6365a058c0b10275027e04f99788aeb36fc2e48dba8ae725f44a983dd137d15b66b8822c8ad3569c677429b80ca13f2142c29b0509159e6278c088aab26a44db8639135d151e9b18d568903120423c90968a8b33ac29145438ef2296a2a0ca4114ba0e4c522453d8012005a299c7372a021d7a28dc51b13c514a62608b168a3b309c594839316e112d62db84b5114912ee28784bb3249135660484d5163d146e39b874316dd13ee39b874309f514661bb8c208a2311f41d0450f8df21bfc2a7450b915e476c39f98288a072b5c9788af489f71cfc5c744f18a8a4ab2230c047100a20243f984610fa513a62e08fca839b5a9c02b81cc89c717cc515427184b647140e693f904e1137e391935889734da425c44d587262d9a262cba307262d52260cbcd07262d7a25fc47d0fa912ee9cc8cde8973096c35783d507ce1a3a21bd4fd0486) (ReplayFast.packedGroup 6 0x3bcaa3817908960dc21a4cb19051f179ca448b1d095a141c58d828f165616cc1a48b290c1b4b8459345e7962e12b42838b1b051e0d240da87b7260512b61a48b29036a12b459585e7164e2c9434a80010bc2139c1478b1b301623ec56a8b1306de547c591436f8d7618ec1b7988c851f522458e8501036a179c59280010bc2139c1a48b29164e1c6cb6184f516262c5c2d398d31b42088c4828149164621f492f97cb0826106c04a945f051d179e0da914f168e005c59244ad964e2c941a48b290e361cdc3cb9489163a06d434a86b90f6e12b4488890f0bba229c3e3864131a62c8499c8b168bbb244c48888b9114e1b5c2f3875a895b06d4c428b4716350d260da8b1900c264345928a9d0d32183c59587690d722c9c2f084e7095a55ac4e4834907b22c545918251314e17ac31d8b1331da523446b88d516360eac8828483310a46c458e44ad963201840da85e1164e2c9427a85dc86932c9c58c8b2500c2183c59586b9321a2a7434c956b13920f6458a98a716260e1456a860d069204ec2568b1c8c1f1ecc8a7460d87b22c9454e869915aa0bf41a4813b05d25d422eecb171642452c3948061163a15c45959017270e2c6a2b8c0610f6652048d9453b8d8a47641d691d306e909ce3a1990283f707ec0ff91d91969058e0b18272871f0e3c5eb44a58a6e14bc7c644558d9262e4893443b88ee45f21f2d2d1002e178a1e9c04f25910f4628387290b2d0f06272893109b50ede985911122250d661ed892286770e6c25f4339aa5a104c38483f107a10cd6ab593a515710c263d9947e85bb2934bf38bc285430a845e087410f2e2f345df872905ba2f14c2085b107b20fdc1f88b1717261c7c185800d149a2b94184838517910c2601c84ff0a0220ba16ec2a105ba60dc52642dd977e2f2c0028b1705422f34c868aaf130a1dbc5c993c107fa100c5728a4d056a2f1c35381b52e2609d436684f302a65bfc1ac42b586160f6c3208c8c85432f043a08797179a26145af8203172628445e185b3177e1e5c5e6820317260fc4394990d220655ac5578691178e2f2c22a82b529a22c5a048d7e500a6024213ac2a12aaa08fcc1e42018e361cdcc16412d8a0e0d9206ec7390401034e2f486411195027e44f87c9111a55fc2e985cf01ba14ea030c56b01a617643d98335013e308439b80612ad627241ec8d5d174202944918af30676296a030c335013e308439b87290ad62fb49b58abd01a61ecc2ee855705ba30445fd871d025a2c946ae97a702fa33f40a480732c9201844769364825b14046108c110e3a1a7c2f487370ed204b45d080a506160f6c375837d006e18d4a3a82f2825b16cc1f896c1179612142388af307a6296a04fc3350e524dac2b58557013e0b740968ab515662afc1db8ab8825b027c16e872926d6086400283350ed215ac13a8b2717de304c5fe87410bd2074cc4285010b66244c4888669103e22e420c8ba316de0fc4c0b96c115ea2f34096847084eb034c04f82dd000a0cd43b487b30ad6155c39b833907820ea413a83e516422fa45fb871f072611fc18485010b6612921f2c73731ea0e040e98b1b0b662c721e0c737000a0f04c7a838103a6467cc1b8b1487832e74c1b8a5686730cd439b809f000a034c3d98557040609d41f28911114e546459093c10e3e1d6c31a800728ea100c1e6427596d21844589409f866a1ae400280d30f661774394936b0ae215ac2ab956b13920f6413a851b06f20ce41e0809e8707452c5b2409f8d72001458a8b9716aa131438f8309013e14cc488988522960e0a1e0c20316264f041fe86d90266031c1e043399746629c5b74275aad60f644e48005066a034c2ec856b04ea2c9c5f78ba306161d04a208af50676297213ac56b01a61764ab592f307b2272400283350e524dac19c86350c7646940e79555229605ec55d8bf917d62e7cc4285b330961a64128827504ed0ce619a8737000a034c3d985d90e524dac2b5855708762c54556871f0eb623d447688b9220a07dc19c988688770cd439b86b9000a1ca49b5855707ca244c48888a70eb61b9438f8b17153a176c128831126c10f9619a873701a61ecc2ec856b2352621c2018339a296467c19d83e515d50cd606987b30bb21ca49b5856b0aae30945618bf31852278c002873b16561c7c19c875b11ea4a541ad8c1713924bcc19a8ba68673309419c89e0866b034c3d98c25000a2cac614871f0ad62fcc39d85570eb60cd453043398d4e18d431d91a50c1e5eb460f43358e52034c3d98c25000a2cac185936b15860f6c12885dd11de447ca7983bb07fa052469342dd8e5210ea0dcc741255e16cc28091ac82f71d4c90c40d3a2961ca43c883f12aa64b8c9b5856b0672005c0698b9317322e745d18b97202e2e9a069c56b0e524dacaa9879107e20ce400b878d0d220cd4971876d01a630a455f8b27179a2fbc5fe8c130d72094418584850e8214042f4860c81a715ac394936b2aa61e441f88339002e0cd497180d316362cac58b8b1d202e2c82069c56b0e524dac3c883f10672005c101876d0f1a1a4433d83d925c6155c0698bf7182e2fa45b487370d72248c2809885079a08044898a570c26303a069c56b0e524dacaa9879107e20ce400b80d3155e2ad456190171565034e2b5872926d61e441f883390c820c2c00b878d0cf619cc1ec92e30ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x106cc0580c724be1efc0f485d908e502f624580bc8187122c0028611018507a6a4097fc83571c7c38e8005169905461a18d1f06c904a6055845e81d30134029809b29960a6a061d2e5086e449205ec6b10759025e9ec809707cd00f63a482b0805306ac035803d03d20c3c01484b718162f5c60483fd08361a5438d8aed07ce00140b7402983d206d4014804f009a581c4d789bf136e026c3d5869509ce0dbc4a24029836a07a40d5876d2d860f940148c2717c2452c0008005051e2ffc2f097eb075214742738bcf0d2e121405e874b24be5ff41fe8af706c61aec12a88530ce24bac6c985811b1d02f6b618be12296309c20f8c1d30160dbc57b4029836a0f940f4803d03561b243b8869502a204a400b856f0bb20004c0595f930a607bc573895706920d0c0148197018602f468f807709e2165c11092ef24864d2445e972901d20bcc7c88fff21be189c862412982a21a54b6181b503d206ac03585e12fd6139c14381ed05820fcc1a4895715ea2b9c5728af12296033409442c187f6001434a832917bd0a1eb61841b2ffa602c91e9481050d07b634a81ed06520014160828f12ae2b92194cae706de2f6a160c6952296001414783a907ba255c1c980cd21210a1e45e832883db2bd44b3828682a31a540da81ab03d21d2cbfe81ed02a22bd44ab8287964e00145ef41eda77e005cbf5415183d21cf43a597fd0d2a5b0c0da81ab00d60b0400b85e102a22b9c5748ae52296001457580cd15aa0ea428185011b1e0d1a0a8c4f909ce1cf43a597fd24be1a54b6186c90d76255c1a48343000a2efc48d83d903da054431182870c5e603c997805732322f6414f86d70142236402a8dbc850f246c1ec86bb09ce1cf438d86950c6a0f0c36b829f11b2235c04a88a7223e21ecbe5875d11a22f541c88149050d0b063a597fd00d65b0cc2998cd23b261145738bd5177e53ac0e489571236003c1ec860483d300f40d596c316e21a540f4980b2bf20b0456b41e9ad862dbc34a8b670eda1b2400b8b630e7606d42f097eb09ce2d7c0f4841b24be0b3e0248b6a83d35b0c34a8ad703d22dac92f82c187fa4f645898223800a2d820f4cb6f0252169c1c18b6080bf5b0c5b381b507c900f60d596c30b7212dc3df841b268e46cc968805f16e22b5c5b7803d16d5017e2dc87bf25a2005c9a384b708365b0c02f8af7184e2fc460e81ff0c76156c81d988f21dd017e2dc87bf25a2005c8d987070df24d1c25b841b07fa06ac03596c300be16942d4845503762f545e1818f03d2147a02fc695268e017c63c8bdb19460014591405f80be2fbc9138ae880bf1a541878017268e088c57a895703fe2c9c14982c105e6193c02f872b0a6243ba160d3b126ea18d4c47919b00be410c29b90388527146420b41ab80d65b0c0d585b90f7e4d1c9688ba516aa2e8c1498b9f04462e5a149c06b174a1694149914b17310ac62d2849085331d1c0ff862085270b3cbcb8bac835706ac035800517290906bf38bd483fb01ac5d241ab80d62e9403581ab173e4d1c3df96c300d6497c1fe8b5506922e8c39183631206035c93e80d5285a2e64c698b92835701acb6186c903fa4844c0587bf16aa2e8c58a863b0e361adc1c981ab263a15ac57041fdad862d5400b86b7174618ec58a81ab8d2a63bc47a88b90dae139c8648b9a83470f7461d4049870e231446c80c700925da41269928809317ac35b863b070e230c46283ab11b2120c8c7403d8c761aec00b86950e36068c62b849f048254a402482b103fa240c176855b0ac600f4453896511b65efa0d1c7070df21694893852316f1067618783ff04aa1aecc4c863b311a07fc0a494b9119204243e582c1034501ae0d58413052612dc209925f0d925b0c97797eb00d6055c0ce4293882613bcaff41abaa5a1b24c0e8293035606d45eb9363290106ae20981aa8527104c2dc84b6845f2c6c5b1839317dd0356bf382b6812f2c649b0800f856e2c641a4816f162a003c58d985b1652536c2d78b290b4a0d248f4400f801e05bc1a482b6801f2ca4a1985ad012e2c8439092dd162e1ac4055946909ce003a04bd433165216b4308860d1af5003e2d685a50afa18542ae8b190c2622ac2ea80970ab21c840078b20812f16b42d2857d0c2a2c6430988ab0baa06942ae855704d64b7458b829301560a62007cb190b5a1694280857d04d617e43088d7b045e1a8443c889d22f6035443e88072ce2498c4328097001e1112308c0ab0c21184e8e687c7045e4d5c05586128c2b169494685cf162e22ac05587c726ae2c64309cb210c23113c22f45e79b020c422e1c855122650822c7c5af113a244c5c4858e8b2b21544298555918e229ca43454987b22c1a229d6c12ad6114a271c729006a00049c344ad810e1652225c3f12cb90c6eaaf91d927be047c18d9328887710ec2a4939287cf4bfc3be40a3a3ea138a049c0a301250f3e242819081fb03f49bb42918df20a421b8d2d91e190c0e25e8302816b243405a42c7853e0f541f382c6863b0c7460042cd8aae178a079c0f30a622242079c5c50b86426a071c5550d020fb407183cf268a47e416683ed04b6234c11f80f30605038e071815b864e056c98540e381560fb412d943d01c6234c8fc823f0d621dd4225911301020dc2225c0ab07da096ca1e88d323f208fc3588775097a056c1b8c0e30606) (q (ReplayFast.packedGroup 6 0x18e06384728083005c00f805d004e1b24bf3860f012e010403184e1018607d40c7956f0522021a061c0630d92007c02e80170c1e025c0208bd7000a0a4406e956e80c71b2400f805d002e183c04b804106720bf401396c30ee24df40318bd7067a30243948005077e0ea426a9053209e41247bb84790185018e02e80170c1e5f9c00f81c700ba5f9c17e8017003e009cb6181bd03860014a7f80630c9e092c84141bd803e017400b860f05fa06f20e1c3a920fe4204827841d0b4616b45e0409780ba005c30797e7003e5b0c36487710f2e19e4346849728de025c06284cd099e070c1d482fd067a1354829904f1cc63814825852f0969070e17e81c3038f0ddc0ec81db08c6156cbdd41c3833a06f6b3d8100834f16ec7078e6b2c3241ba0cec3a920fe413c7348e0b083a168cb0b409780ba51bc00b809701ba13440fa416b89d609fa06ec05d2d860ea400b860f06720bf40138797067a302426a9053209a413c23e80451eee030e29883a119122c04c4c8bb4808b065c0c98044812f017400b860f2fce007c013956f0e0e025ca408bd6812f005c8f68087977e018e275869706520bf400b851900c62c2458182892849018e28c84eb0d2e1aec36e88d7239a2f549768bd28083466c1e0402fa0f606f4845401f80ba1ab400f86f90f2a1e343d2874d0e96005c020806309165b0c57380c7192a025c017817518b1018e37c848b05220da42278c9506fd0106013805d00c6007c3a5808700820ffc19c8aad06f62e7a043c6f90f4a4a7a020d6c3004e01743648063003e0aac356877109160eb43a5986f0e9a005c37c944f00820ce45cd819d1809010615582fd0082419483085bb20c5010615581d905d2156c1aa8aba803f0174bfe86c90ee2007c1bf80c315cd007e06e869900ba5ff417e956f07fa1b248f2802700c61cf4356877109160eb4b6186bb23960ba4bf397a7003e0254142808704d2071c02083930e3e541ca8486350c5e4694607404196322c54b6083d90081007e1d482e90d761a64126849d2932139c36e88d711aa208c15e80af2c2e007c6608e0f197e383420e857f07550376ab783fd00ba5ff436491e500c6009c54a8aad15625b041ec926725522aec42983632f4e2a72031cabf00ba05acbfe85192ade0ff436491e500c61ab43b8848b075a093434c8c1b17462bd40d3885529e603720b5c0630e96306a06ed7a7164d018e55f805d2f4e2c9c19c97e7004e2ff45d183db00c6106c06e4063af4e2c9c36487712bf22fbc28080631826030c5ef40dd95ea14644bf409780ba1ab4245980b018e05ac8cd84c8804f009c0f4805d2ffa1d2c39a86f908365b0c36497e706724dac04b8b5d16ae2a7c3b581c2812f07a402e8097004e602cbfe874b0e6a106cb6186c916de1db4bf381c3154a2a9c555855b0f9a140455180dd2f4e2a6a0e1c699059d025e01381e900ba0c24bfe874b0e6a106cb6186c906722d646048bd717061db4c8680490d322aa202fc55b0b5a4bb42d1889b112e222c45497f50a71009eb618b6d00ba5b0c02f87b316ce017402f87b30386009cb6186c916de2b5c5af8b1306621aec34b97e716ca1dac24285a30f9a2d8cafc981d07fa2d5412a80d316d212a442a94f3154264345b0405f83865b0c968801700be2dbc5b197e7012d070e0f496c3044506f62e284e8804f07bc0f48017037a009c02e96c32f2e183c5eb821b05fa070a110c1572269086e094936b07f202ac8cd86f9299655bc0c781ed832a05fa0f4d6c316d906f6b618b6d037a0174aa986ad29da5b048a5802703de5b0c3648771317a64340618b5516c62dac5b28aa116262da42808062837b5e9c02e40278d920174356877109160eb4b61925f2c0e104c0de81e9321a09a401380852e421324273844f03d9070e5738b6304362d9455085ad05d242020dec05d268e1ecc3a581ef0d921ab43b8848b075a5b0c01681c7038618bc3198b612d82449432b97a12922049c0de817502ee066c26981f516cd06f6356848b037a132427381ed887a07b20f7c6c900ba1ab43b8848b075a5b0c895805d25a21ecc07486c9303a1d34356848b2d861dc40f7808716c25b04283872916f60dac0a8800283df07a402e92d10f6657e41fe86c9303a1d34356877109160eb412696c32d82141c1e884c9089e47fc0048b5b18422e345c5982b0e3a65642ca86bf15b907b65b68b6f15ae36e45b441e9ad862d820d1c63b040e5cdc32c40978752156c84f848d21d901ae3bb805d80ba00a45ee405d805201acb618ba116da308c18781e915e60ffc04b8c110e421a6c1f383df157a452c5fd805d17da1d242808a290b4a169c603942d1795017602e98cd2571025e02e9347005207a461196c300d627345d08b6d15e60ffc18787bf1742308c8a592f517f62f2c2d386a10b36025c0f78abc80bb01ac0148ba12d862db40f48af307fe0c3c6118c1903da4b446108bed0e36068c02e863505e64b940f793af157a0f7c1f3405d861e1db402e98970a0205244978bfa83472db45928135034507be4d9883683db5b0c01481e900d62e8461187bf15e6306435f8b6d07fe0c3c0f68bed0e9a15ac28392013002042422d829883db308438d914b17f62bcc60c86bf16da12641ff830f0eda1404b51979100ba04d441389030c6a0bcc8ce98d325ea4ec421341e9a8fe) (ReplayFast.packedGroup 6 0x37205dc0bb01d103161f08936817701ec04d804d009e177c1e5891e80f703144e38069019602ec03d960700a601440278945135e26cc4b081ff25a219546b18995002e40dc25290408177104405d40cb819603b41ec80f107f6044cb038051009a26fc4d789b312fa25844a986b712ce251436598cb05ce0d344db40ed81da03c64d98005131903b608980ed309e032c2b9806900ce0e9c02780f112de25a400b835681e301440278f8720620d7484940edac0e013402781b528fe03760cd814912fa26bc4d9894512c2358cc4b40cbad66019403483052d66014c028804d2bfe5a5c0898003020e050497e408d80ce0232062c0e9138d030e50b89fb0ab628ca05fc723131a00144a9407b8e9e103403d40bb8fea2b8c26c4097836a1792046d9310aed021e4d285a50b5226744c29741131901ee18f92be80f3141c2a84073890a0e5a035c3f112f9017e026804f036a1ad2022d90d004600941fb94ff08a60e74a1c403b8e52355a016d481270e14842a5872d066d009e39b95152ac9007e01393df23b208f43a886c52fa200b412e813f00ee007c26e9701017e089a00fc02d04ba04fc9ef857b0ea21b14be891d9047a01dc00f84f71106195ca5a803b0e5a124c24b843b06ca11dc0a88033064a557a016c5070af6141c28986ff27be47643a886c52fa2007c01684db277a590c33c8cf10382185cbd0402d8e1a1bfc9ef91d90d8a5e849be848b0d5213941d682d30a75009e00f93df23b208f43a886c52fa26334977856f0cae2ee46a4807709b61374b218679017e089ca7586ff0c2d007e9ef91d9047a1d4436297d12806047c05185130ade08d200cd3df23b208f41e98119177217ca008c2fd328e3c32001c00300325b0c02e80112f4e04d2008c02f00060174356801f29da452c36496c3003200b4610848b004e5e9c1d480111742301c5fd8d5d17da1db40224011b01600441e840458ab616b4280847f1b262822017c33900b900b602e80032d82007e00c8bdc800701ac00181fd0006006419c8ba08007000c00c860280071db41d880030032009c3b8805d003e57e4c0583fd17962fec5798bdd0bb60f1c242872907a2141c412831b1831007e02e8019003e031c1848c0717f62f2c5f6805f1841007e02e800300322f2c5fd876d0032009c2428af317da176c1e382fd07fe209460c93470f66301c2d185ad2109000e00c805d00064b44a3f8bed084e2f748a58463003e15c419e401f8b4616b4879400380ba0b9c00c87b3003e000c5ee401f8836031c137991330ed000e001805d22961ecc00c8c212d861b24213833d08c6168c5f692ed0b5a156c44d8897111622a429c85d30b9e116c0d284e709b619e400f400380ba1ca48a587b301d20064b6186c90ee2602c3a6981d0a0e0f44213833d08c60c6c2d180032baa01ec08e84dd09ca33c427e8d23038a5dac4a78135234a0bcc851400380320174c0584270f660cf48a584630b461dc4364981d0a0e1d34b61802d2cf613343f4872903061e241fb8002805b01741e886c92bf21ecc07480192d8600b40c784e11a460ea409a8f16805b0174afc80192d86007c3c49665285e07b200fd46f075204d47eb90a10b8a427200cd6c30d921dc402e801f00324b44afc980b0e9a6074016802f00821ca428383d1000200142a5854f0a3e44c419b86a7075a063426681f480832b9c1748ab0805f00b402e801930160bf496887b3003e1b243b88041285e0114031802f30ae5a5c06284dc805f50bc23587e92cca00bc2d540638002018a017c94f2c464dc492b802e808b50bc0d985ab2cf65992017c2f3005d0106016805d00324b443d980e930160bf43a695f9003e010438a8045000264f40314045808a06cc0c6854f2732352a020c02d00ba0064c0582fd2bf20ff496887b30d926074c29801f2d861dc41e88041008a06c40d9818f031a12ecb3d966509ba040ca3797312c4606740b581a720ed01160319371001233f2020c05d25a21eccc0596c323b211acbd494eb26926024998402d80ba006496887b330160bf4364981d30a657e4b618771067a2f5c394850707a20c6c3d98c0917ae141c3a68797000200142a7854b075213540c9804508b65d9c0d18c9280331b2400c802d22ee599402e804124be106c17e93470f66005c00f96c30f2e51bc039818900f21d940e1808720ee16ec83c40878b82171c842407987520bf419e84d5085d01ce02e96c32cca51bc1d4841b05fa1e5c12281f5067a1354829904d209e3f0c022847d01e63dda016c01900ba010492f841b05fa4d1c3d98017003e5b0ca17818f032e06540fa833d02fe0fdc1d484d520a641348278f770a223e7a00cc05d00824d1c3d9801f09fa039c016877100ba007c02093470f6613f400c990f01e25b0c3a5937d0e4e16dc0cd80ed24be106c17e801700c60ddc0ec855b02b2076c23187cd1cf1018e080907f210216fc7e5402d803e010402e93470f6613f4b61976b24be106c17e833d17ae001426a8ef880330174b61801f00824d1c3d984fd2ed603b407880cb00e64df492f841b05fa1d2c00b86c90ee218bcc0794eb06ea085c266862b234a00b40e487890f0a08dc093860500f2018c19e84d5011a006482790491c0a077c240800a80c70bf4bf381c702020672020c01f00ba5b0c364804108360c2403192370175))) (q (ReplayFast.packedGroup 6 0x2b41d291a71222229c48988b9252a008c15086972d924f4c22b815b009e1b349d287190e021be41f7825b017e029c0b881cd238a073c1a882df09ae18cc00385ff2fbe304a05fc1030d7259841fe9817074a469c48988b90d2e0fe49b398910ede12e417386dd09ce467c16440ad817a056c9e9804f0d9a0fe49d2870107de5984c0b936704b61abc3b7972b094e133405684b905ee02fc05b856f0bc102b60538171039a1784056856f19bd03fe092838a81cf00ac23681190ade143a05ec0bd01fe034ec868be2817b64345ca83f9274a1bfcc8699352d9264343b780d3177e12f405e40d3820664345ec869317be1db40a18bd709d612143e68bd301ce034c1e640e7b016293a069c6bb04aa034a05ed90d07f21abc3b780ab2ada004c37c86c928d204a4ab780bd09ee224cb4b80e72bb6063c0bf414587fa0d8a0a1c7b32d6503fe07f990d17bd03fe07f8103321a2f540a181450bf21e5c5ca898b023a261c58c814f2aca62142018bd3149e02341bf414f8e3a190434987371226244494a88b9114e08cca6985ff31da23dca8c82810a0211e40e88874828b1c7408186410d261ae4c8683f9087e16bc48989cb252a22e421e85ff29ea073c2c18bbe82876434b648bd882830d24520413f814a3082028c051025d04d69458a60825f1d541464127afce2baa08fc6c1080610fc5d1411d96c22e541018bde82270a845e84103b21a2f72080c5b9190e32742d68c9081ff10cc9b540f987f208a2073c0e703c103ce2d1848509d612a2078c5a3221d03b609097b481d316c491c940d2465021e043802281cb102c929401988d6007c00c854c803f11ac00f40e3889a00ca06ec2550289008e01180e281a3008c0b140cf80460d3a065c0230a89031601181668187008c0b640bf80460a5205dc023049102de01180b68173008c5dc40b58046084204dc0230ad902360118552810f008c118407f804620da03dc0231a8d01e60118d4280ef008c6a0406b804603fa034c0230a2d019e0118d1a80cb008c689405f8046515a029c0231a2101460118d04809f008c678404d804633b2022c02319d500ce01180328057008c03b40258d26647a011c98d004a00ac011807b008a0ec44df89b30d2a1ae405f800512a615cc24d804d12c226543aa856b00f101363a0933707fa550448f4045804a01ec3cb806700ca014402680690f6e26fc4db89b30e361a5439b86b9000a0ebc4a98045060a03147869337125a0ff416d404580f61ae44be80230136139c9859113063e0ff44b095650726244cbac804d1c9201440278fa51f0a40bc03f805e804b00ac0118061004a25f4022802b321a008c0308025017608141fe807b136e254c49b93c113650096394802507e2597422991be805700ac043898d0136019427e806b2d8100ae01580b500f500ae48f808d135e021c01589a500460134027819b0136023403d8065040a13f4247879700a6014403487bd0caa26742d780b8810f021c4df408d80a6014436296aa810f008c03d87970f720134724806900ce02341d7805300a2013c48f89b712a6021c39b871b0186258424d83931f4a3e14817909900fe0d8407c9427029e11fc0ea88028187254c0348067075e0144027820501ca0ff42058945141a25f2046c07b011a033c06180cb123e26dc04384150e6e1c6c4a29835121e1f1c24f89b2819701ec3cb808d0f720c5c065875501a2154428389e4819701ec3cb87b91466285c0338579019627ea068c0670af215ec68784a08197050c03d40c3819e01ec3cb808d0f720c5c03392bf0e6a1d542bc90b30196030a067c08d062e0ff44df92bf0e6a1d54065c02300f6026c273804d009e269448f89b7132a021c0cc871b0ab616c40d293430ba102d605a8960811b023405dc07b12c225f405ac10d136d02360298023260e0134b4b405f83c659e2015c09b2f4e0a6a011c98d016a017c4d2808d137e01ec0a48023009a01a4022990d12a624dc0f8914b133a168c2d789852d820d7c1ec83f102ea26a44be81d3227638040158e5e811b16942d4899d131a520c4c2405f816a026c02f89bf011a452c4c6408d933a169c05d405f829201ec04d8053009e02342a689951366017c4ce8191090a02ee27a8984811b176404640b5816a01ec48f81b502b226944ce85af1e9902d648f815712fa05640a4973307fa01ec06580bb016a033c4ce40b58b7202ec03d87970f6e02d205dd245122e01ec04d8053009e034406e85d90a9a03a405d89f32aca27da074ca0b2aca281a06ec08d0bc50346922891700f603444ff91db14060374c908a0681bb01442d891d913d10346922891700a25c8c06885af13d647648ed8a1481a3491448b8857113e1642065d73307fa01ec04d806500a201340278069133a032c067876f01ba03a481e8f8f1cf63ff409780d1210a13f4181830481d301ec2d789a481bb01ec3a1810d061e0ef433791dd0b5e3022067c3fd01ba033c0868a3281bb26943cf85af1131033e1fe8a1712ea36bc2d784150dea252a065c5b9019602d603d804d009e39248008f93019e04bc0d4880524da02d4171408d80c202345c3878c819701ec04d8053009e17642a6899501771d04470407b938e01ec04d804d009e03a42ef80bb0f56247a02fc05f123d02ee03d80bb013603a402785df2c0e013448f86c93036) (q (ReplayFast.packedGroup 6 0x2ba2082c02d15da03f40828ae90b66049a082d1db00322bc207ed3f315e903b688f842d29e62bdc0038a94819f0afc1a540bd819e481a050c44d014200ca043c16301da43f412f8263064634da041c08d15cd01960ab806480f30ea4852402d94b600b40a28a53149e01e40308a550106294400b8a610d724abc48791cd25da29343de95528107020c0168a4f00f2018452a8557028a294c0048a5d2d8229342d1914303b1020e0168a4f00f201840a28a53010602f40ec4079805a155c0a28a4f14be01e4041856b003e29740b3952914b1020e00b919e80f3297c016814514a6293c03c85a702ce29342b592f5000a005c52e8a571482016c530407994be00b40a28a53149e01e452a856b14a2005c52e935b14c101e62dc8a5f005a29743df846514c24b4400b402d94ba01e40a28a53026623f407e802d14aa1efc0b3808314824b440dd8a5081070014527402d949e00140168a4900f204cc47e80fd228e240c52f871b028a294c3b58a41056e0c2c0418a510a021cecbc887d714b25ef4bf04083805a292403c813311fa03f44818841120a231c52f8695149e05ac2e6810908b6081c52c925f07fa4f642f88083147500b603c813311fa03f45278005010e00b40a28a5314be29342d38a4102662414463890314a20b441238104810f293c0028a4100f204cc4829295010e28dc1ad865d14ad04ce52f871b0d2a05145298a4f31a660443bd8a4d02ce001415b8087059503f653087370d7201e43db814514a6293c88288892aca621c1fe80bd233e141cc668a590c76187c103845b0a9615348ba87550266178c2e580fd27e901e60a28a4f14ba073452a81d514c201e488298873266467a03cca5d039a29540ea8a610e6e1ae4527800514821c7c0038a370d321ca40a28a53123a246445a88d511da0d6c52b89c9149204cc9e0830b07fa04d40ed8a59247e43f4b82826324aa01e20edc7370e3e1a6431d80312ed25efcc76875b05e20bbc19d41d58ae2293a0e6ca5d000e28dc34c8a4f0e52051452981cd149a1f34528932b087a07540ecc4e314c107362dc8a5d000e28dc527800514821ca43b795532d821ab43de98bd07b229240ec8a5706da431c5108b1112d60ff41c8854114760b9c3a786cb039a148c0e4804483b306a452741d5890a168c27597f30b1d05168a58a4e820b2964180925f028a2912041d77b148901ee4ea96d9092a1dcc354953f269a539c4dd84f5098e1454041810508c201ecb22825f2b490746991955305fd073613185b505b20b820e4c32130c9071e3398282838b095c1528677058d013e0278598801711ec00541c397ae001460341c18f6a3c920dec251306609dc04c82f50fc50266c19809904f906ee48188a7120e16b439d855b08fe027a0dbc46b003e15320d9c2eb05da48820d4c48b25ca449414b84370d8a05b20d3c2fd06e105e69f78178834b0feca198f248103020417e41a383760a2c1a0419d8eda0cfa0cdc76d119906660ec8bec819f023406741978e3e20ca0b1c41502c5065638e9194832713cc256418f836a17ea0c6c86b065d06263b6837c830b186428541838ed20d9a028d6ff00a105fe432842908de11020b6c6a90e5a113caa6865525c905ae3a69200805b141c01640fd830a03f20b3ca5514a6169452f41638d8e085487e80ed05ca11a4060807882a319040a7c1d307e9050e35e910b246504e63dd8010824b121c24487c08233007ca8f4103adfe083c94482de8077018401d40ff887a4462032c06507e247ac110841313c501961f897d723d6019408180d315e65b045b68bcb17f627240038743090a176c60880ff15790196032810387fa0882032d1eb2fae52a406980650f2e1ca44e4965d0e122c1c8818673000e0864b60872900c2147c21e83372a9e13ec8d48913252a22e421882f311ed03fe2f4910c81a72f7400380d313922f62079c0f30b1d03e617e80411e19034e06980e797c6000c52740d397aa039c06940ef89161662073c5b90d721e5c5ef87bd087e190448988b929ea60845df40d38d262f545ef87370e3a190406988f711b221ac2ff80e71632074c55840e787d60c646de40d397be1cdc349898713162ac417782e905e20e540698b1907d60c648bc82b33105034e320871d0e6e1ae40e993dd14020e041fa88b5027211f488298850fa902fe0e98a0107ea0e0409c839931d102f62d78a54815b001c00140a78b462f5a02bc7230e362c9c0028c20807f169401f40318a0216cc01c402b83ca1f64b7c820b2e39001e357946f321a001c05e97ff149d001e05e802302b664341fc86af015a00ac05380a1274a5b24b3083ef0df21c040ab8425000e5b8c13893f900ae48b4019845901cd001e05f80bd015a0fe49d28701084a0fbc0ab802b014e4c54011966107fa1c6437f86f9321a040c07c96c92d660284069815b039e116401880070bb21372003c0070a960a8434b980d0d7263b41fa88d5220a55948ed8cae80630d4438086f9006256ec019957100ea039e0db80fe806300c40ee80e6817f02f405683f9274a1c0421283ef02ae1be4b3096c900560284053825b02b602fc8e283512d0605ea05fd3f9039a466402b922d2aa20e2c69b8124805702b405e825b07f21abc3b784b9054e4fe411f802b01de060a056c0d302061ae405e80f92cc20ff4c8683f9302e) (ReplayFast.packedGroup 6 0x14043b58b2b0c82063446c81f7302e2be202fc0410076034c0248569029e01442dc805f17de01ac8578bc080d71cdc06992bb1566263c4c98b1b0d7201ac4e48be880d71c7c32080be80bf014435c80410076034c95d80490762053c1a9874100be2c745fe899b132e2ad438f806b1786272463a8bf732ba0d6c1c08a0107ea22d443585610abe0e64276910511b21f448d481f710be101a035c03b008242bc069405f809200ec020805f0292014435c80d32576053c9578913252a0f3c03a806b179a2afc97a974b01fe304a03ad0af162d01ae02880490076010402f8149079e1ae495789110a021d043b480d30e5206341f8956b00262f1a02fc0d30e520c7c22540418076053c0288049030216e4020805f174e2e8c5cc8b1517262e544bd89770d721a5c0038aad005a52345cb92af202e244c4888b9d103e22e4453956b07b201ac0ed8b9f070a2b7c174810e80d71ae49578911114e244c45c88c7079e16cc24286970e6e1bcc07d830d08e20c4456f8253070a2e7c38f87370c76081cbe497692f7e63b43ad845d044a0e6c3fc405f83020124028814f00760104034800700be1e24353806b00ea2ff45e68abf1826121412881d702122fba03ac14f02820604028814f000e017c3c486a700d61a44024803b008201a43948075156a0cd4557901702122aca03ac25107b6051467c8bc717ee295ca77948d17d101ae6148b2b1586051460b405f800e06040248051029e00ec02080690e52018488183d900d630a45958bd118021c7c1858697005a06d4a468bf30e7614042f0805f09ce0ff420a981f328e2be446b980480bf52345f981b51586094402f8d270a020f643b6814902aa0eec06588532f22500c60f405f836a1784a46925509a611b40cf81a102a6055408a809100be1482035c02d22060f64003803b029e01440248181036a5234089869700d62ff40ec8bef090a53bc09d85eb00ea2bd2035c69706921db439b892300d62bac20a838502662fe2035c3490e6e248c38f8697061652342dc848500d601ec03ac38500e901ee24286970d721db42dc8ae9128624fc54a92af0a0216cc1e782511222052c0a6950306e617bc6a8407595e22fac20a8a6f079d01ae38f830b0d721db42f580311326263c559825131d6598c47a88d503b501a65ea8bbf17c62f7c58c8697090a1c7c185800715620f6c016813b15ce02345e9838500622f6a020c04903020144003803b029e01045d38ba317322c545ca8aad0ed21ae439b871f0d3200b40da948d172e4abc28089131222063445c88a7173a113c97b86352fbd01060c08051000e053c020802d00c206d4bf5404197c62f7c58c8ab1278200b4201842a807744a401d818102265e5c03d403ba25200ec28a849d08a2127401d80693122001c028804903025f9c893806b05fa04d421180f51b6e084cc0482f30c9e0104833406ba24e1c1c24a97e700920c84003814f00d61b3410796ff04be1e243539539020607e41c5942f00ea59640bc410f821e061a03dd14b00f5053e01681e500a20784024802d029e0c5c00386b90ed20014a3783f729fe5e9c5ca8ab117be2f54348991917b22efc12887371b7a17a4242867083cb51bc0ac98c883c3060402881ad800a2f8a0a7c40b2cbd014601681ad29fe30442f497a7179651bc348867b0ce60fdc003814f03023094610873700921dbc0da81e5082a0784b9c8bed318601420f2c007157a2bcc01b910d090a5f9c5fd41e198220c5c6108737070a105460c82f32e7228b4b7f8d8300d22fea0d6c007157a053c5d08181184a308439b8049164a0c2c1ed871f28822bcc0cb8bfb005a02345f68031070a30620cbd7e70059053e0249837005901260168049018b0fc40ab8600809300b43b78181029e1a9cab583d903c6029400383790d3207840248911114e20e44f1810d28de0d24c7781970c6a12c45ca404993c60434c43956507fa1b640d689e30ed2146c3668049173e031405a81230b662e5a0f0c14f03c253fc58941e183ca06040a7956b07b2078c052800716aa0de44f193c12b621b641fe8699310e0784a4481230b6660645b141e193c61da428d81e117a6621412041e58302053cab583d903c602940038b5506f2278c9e095b1036a1b641fe830b04a2243c88f8c5a83c7278c5d18b6f18421ae4c5381e8829f06044f1814f17462dbc6098c21080254ec2f486b91226243c88f81e303ca07a60038abe83cb13fcc758c71090616340a4886083c706044f1814f174630845b7953b1222304c18787690a3628bc59380050239053e0168181000e02940c081e30c821c744f186b9023a01841bc81b5000a17841a484e7029d078e5ce820316d1078605a86cd00922f6a0efc7b703021efa0eec24f04aa2ab20ecc007157e093c1288af5280a2e8a015c259064200aa0ccc1991e190756185871f24e107360028b1c8377055c01641818f660174016416b89322db2062c6c5092a16f4c13819308ce0312079c5a3090a1ae40794167890a094418585e90e3e1cdc3b4838d2a06233c2c491ba828b09441ed835b028a22fc0a488210302025425941638d2e17ac31d86b718ce2ecc5668bd511ae1db41289340828b0c2c1ad825107b661ca099c6cd0091049eb75802282135234016410595f203f456b87430bad03f607e91db15e204142dc85b10146)))) (q (q (ReplayFast.packedGroup 6 0x10601d8729002e002c0038c09005a5f9c5fe8031008201846148b0717460f64185809d15ea005c60487bd03c64a7c04381a28083005c60480070e964d1c61097fd05fa1464031403b80162f7a01cc7bd21e500c62d78011800630a2005c00b015a00b2005c00700221cdc0cb802d0e3e0cac01d80bf00e203240058aad173216bc5ca803900622e741c28b9f2466244448788a7239a1d6c3af80690c6a0e448d2955501d500c601880408073156c02440318c6a18e40f9400b8022032403880bf000e1cdc0cb802d0e3e0c2c0058ab50b5e2ac401c8ab90bd20144559855b0a0200c40c497d3157501462838087157618e40654039802e001c0058197156a2ac458383d9061600b405f80710bf200e428080508017005c00587bd17ba0ad49918bd8806b065c5ea400b819200b405f8071082a001c00881970e3e0cac0058035070a2fe402c808d17c90166074863504ea4692005c72907b60c2c00880c9005a02fc038800b007213fc378850100da635c035805880db16bc1288769090a1a94046838502862faa035c7290ede113c2248be900d6026a02cc08d054100e606480110b5e01c405f8737005a1c7c03780390b4601f441a88ed00b201b45e48087054101b622780d280b3005c5838729002200b405f8071082a1cdc38f805902ee05d4036839d3216044cb82811529b2303a02cc02d017e01c420a871f00b2073cc0480d3870a303a03ec769220a4e2c3eb40598e521dbc199839113b601b40e483c50226013435684c8801716bc1ed825106161cdc3b4871f0bd2074c34f80d30f3201f43eb805901ee22d440d883527ba12ccc1989590c8e0e6c005407d83a60f6c128830b0e3e13fc28280db103a214c45684b3077601f42c280e110764462070c43d027a62fa06dc86b01b5034e2f4891111ca0382064c03b000e00440cb801717ae2adc5fa8b9b07b61ef4603955326461ae4c3d8bc502ce300a038c03b000e004439b801700e22adc5cd835915d901c603880bf0076004439b819701a603245cc811f15bd034ec1a80fc819301c4008803b032e17dc50d803680e300ec0038011032e243c88f80d3019216bc5cc8aeb080601c2069c017156e2e6c15194f2819300ec00881970192034c2fb8b9881a70324008890f239a244445387370e3e034c2018ae701da2ba4976850124720a84119863525ca2bba076c729000e2a5428380e101022bba069c0110076001c5568adf172a1b040ee872901a6141c07080811739034e00b803b172a2c1c1ec8007155a25ec008890f239a24444538913103e4a5439b871f172e01a42ad81b925da48e45ce875f08ea03b2064c011121e447c8e68911114e244c40f92950076001c39b81970e3e005c03880c901a625ec5568adf172e2e5403486c103ba156c0dc92ed24722c1c5ce875f08ea0f64076c1d30d3e191c88c839b306610a494b40d3a23e001c00b80d280e301c45cc40c98022243c88f80070e6e005c06480d3a9e603b45588549124503260088911114e00ec00387370e3e2ab456f8b950e52141c0708b9d267203c45c940bf8076005c09b811d0e5203242ab855b270e02fa064c017007604dc0088197024616bc08e8b0707b2001c1bc8737005a1c7c19580c907fa2eac71380fb07320e4c262830b04a2034c4898911121e229c88f875b077618d40a680ff103e4a541288007065600b413a91a516d217a40e9835b0d3e0c440de40ff8ed2198c35e927116d6140405a822e81a7005c01d8011026e065c069812281f7005c008803b026e065c09187370e3e1d7c476910501a7286c05240c98e6e1c7c9f980c9122213149cf403b832e00ea065c7550d7a48cc4898555122103163aa812c8023031400b80cb17e600b44f19837181a001c0cb8bd101a61a9c3de8c25002249340b1808718fd034e003801715862f4460681971802168c4f180cb17e61d54195876f182e2f8c0e987290a0e18fc76f40cb802e065c6008c0d018a2f443e68c24818b005c3de955317c502fe5cb820316c5000600b853d000247ca049c44931ad020600b91fa80d32e5c91c92ed0c6a4b94089406581a6018600b922480831c7ca8793dc806b00d45cc803b80ca00b201ac03504d62fdc01d8061083a5dec020846312d501865fb83db061622ec020cc7517f500ee5fe83db06160ec40918c010196323431a8639008100d60038ab4802f00ec00b8bdd00c2074200bc01700d200ecb7b95bf0ede041c2f18173006a1e3433987a90f5e1c1c3a7948109462f5421c807a806b00ec0348107002e183c003876f0df21e2c3d487ad0d021b2c04080fa802f01a401d80172dba00d2034c03b00d217940da802c80f742a47d28581214901a603480c5005901a600380ff0e522f8c0348ba100d203fc38c84e7012601ec35c8b9d17462c540a88aac80d303fc3948093017e15f4081811d09ea01a2081c0ff0e522f7207fc0ff00764a7c04980bf0afa034c5ca811d00d22f7207fc03b253e01ec030883d0a4503ee2a18f0c81eb1ae42e486d6817f00b405f81b50076178c0308bd481971cdc1ed830b28822baa05fc03b0b39024e01d96f680f700ec991407585fa118c786406b82aa017e060809280a302345594049811a2e5a020d47517f100ee01d814f00a201240c0804101a615a495d805f18522b0c03589c9182d01ae5f9873b1802) (q (ReplayFast.packedGroup 6 0x1c6c283814d010a021c89198d3021616943bd804d014a049c5e5410b82162b3c0938c46810f23f4882808702162e140ab91e302322c2c4a0970b088e468a043c14d0b5e021a042c14d169216bc04288fd220a021e9198119183102160a6806928264e5c0a2403f825e0404016814d00d2021401f8b530b5e021c48791ab0f8e504c0a2403f820200b40978085184a01a40a682670b5e021c487803f07ba2e82043c14d184216bc21f92330d8230640438af2810b099c0348085195a2d245db869d011a2c2a097c0d318420404283802d029a01a40a7812f0b4a050c085412f820200b4069812f029e04fa097c5071b8a04ba0a7c95504ce034c0a6857d07d25d140b5821f184a30e482141439a1e04ba080c02d000e0402026c069009a2b42080cbed180e05342be810100d2050c9708c20828701a40a7872117ba050c5e5414f980e053403485a5222a30920a2c145167905363018bfa8297586c2848343298e0fcc293854718f9051659a80451695050e0228c10810b01a434d82c3008a3292026d3af008b011489292e50486113c354848b02da184490284c907661b148e1870d0791011689281e725ca113c35483b30e1a1434022804d099202148b4921a827b4fdc1db80a2827700b40ac803a8273011c7864137800a005a019c6ab02b64be4154844d016e00cc0af9786826b03a42d385a9168904cec698bd48257001401140df801e2c72013c6950ece1ce431d86b70e3e55948e0892105f203d44fc8027122208942e380df07360cb429684be824b10b448783dd2842490488b4117822e049403b8bfc824b04945938037022e0fb402382e723f22f34096801b120a1c8c0958af50d761a541f682e71b820c4415682af207e39f4ad289472a360d42096c5a72ec62ff2095c3ed232e494cbff8b6f07fa278c9ac85a701862ff2092c117023f06ecb74411d84d6045a01fd1cd0f8e00fa059c0b30081046e2d281ea822f011c1494113805e00b201ac0470069043e31b8c67236e21ba084c5af0b4a2402083cd7b0159038617d809e8147038420b40198032028a000c0010381040e000813881ff00040d540fd80025042014c0010051035600080d4801f000400740fb800207ea07bc0010a3903ce000838e81e300040b740b1800202c2066c001019903be000822c81db000409540eb800206fa074c0010689036600080d881cf000461740e180024b6206dc0011941034e00087ba8197000465340c980023052062c001137102fe0008ac0815b00045e740a7800226f204fc00116e102760008af68137000465940998002314a049c001193d02260008c1c81030004655407d800232d2038c001172101be0008cb880db00045d2406b800230aa034c001184501960008b2880c700045bb406180022ce202ec00118a1016600086b280ab000464d40518002320a025c00117c101261938032808f00040ef40418002302a01dc00117fd00de0008c2680630c2c3b38911121e49c43e3865a803f06dc00f91d927be045c2f0823d0171005e00081a4802700045f8400b82be4c2a003c00100b9000e00087bb034d000601680ad0002001c0058ab1008e2a72000c013000e039c00580130002000c0028b1b09c600c2001c00700063092009c001002e1dbc3cb80410076002c0098bdd0e522c1c1ec83f7006e2c6c58a8b270b5e00b41018b13018a0c1c04e808d15a9004e3cb801280771e5c00b8bd70076011e00b83f7160d010600080410d721a643b48197002e011cbd3800517aa2efc24280a701e613ac2c7887d117212bcc84826d0091011e00580470f2e005c01b8b1b16322c842d78729160e2c9c004932d1395011e3cb80808083005c5eb8005007500de0cb800b163900d617e81988027065c0324001802e00040e1803a80030004009800b1631004e00080352f4e2f7c5ee87cd177d000600581970316002c009803700622c940008041164e011c32e8b20808f156c39d924f141d01060058b25162e1f345934037af4e0014a7f8bcb184a3044976889b1842222c453855b032a14e438e9239263e3062009c7410b5a1ca4005852b000e1dbc01b87a1113e4bb415080132f4e06a41ec83f1153a25345908b150f3a1a7c12880410b86243c589802d103e447c1da83b9062a0c4c0a6804702765ae456a83851645011e2d68501111a011c44f92ed0f92121c2c381250f86027c9e187db0aba1564b0e80990f9e08ac13d40378016012c01b8ad50806101458a802d306e2c4a01bc3fd000a597c01b404b8f2e1ca429580170096044c976889f287e1d042d6891524260142025c6cd00161dbc35697a7091603bc0c98b1514820eb4200825f16260114049803302a6046a023c04b008e14fa028c00b16490126c248bd88077005c0058b1e8063002c59540118b4a0222001c0030059003602a862c801700b4006800700162afc00b8c0903b25f9c0d88bfd006202b4614803b00c22c1c5d183d90616027457a801118360e145b7804188025af489088b08023001c0058abf002e17ac35e9233122619a460994d921fe2f32006c007001600b400880170016010460d800d17de00ec003802d2fce2ff455f87970d7a01849578ba30cd247ec609400d802e002c0208c1b0076001c604802d2fce2ff40188abf015a01846148b0717461cfc35e83d9001a629c57a808d16dd) (ReplayFast.packedGroup 6 0x9e0228b9300c2018c5e08755015a010c0928b2727e6243c3e38bbf0e5a041c5938737015a015c013954b01d20c1c2b3406f808a02b45c98043024a00645998b2727e62444453873700ae01bc3ad40458086018c5e080610f2e15d402280e700710116030804300c62f043cb8044803301840318019178101162cf80d31b95010e030806317821d545c9807117ae302402180191889010e28380ad0d7a476c02189131222243c56388c7114e10b40228b2f00fe310a038c063178216bc01698531785018e03185b30b62065c61e4063977e01840568b93024a1d043ce8bc51222229c0318b2700ae48e4a988635165a24bc0ae816101222ccc037c63b007d018e030852b015a2e4c3a0879d121e08245e28911114e2f3438d8a232a620e4416283d907e621445628149029501865af8b93021a2f3202ecb17035e02b202acb2707c200da001c1130f7a002c001807502060a4c2d7846480a751f4bbf405180ae1df2019c52515c9009e02b877e80370f74043400b823e00fc0dd811300164c2c18f89e28017006c02b8023001603dc1f68033004d0136280866b032100ce12d805c804f2f34096935916dd002e07b800b0e6e1ae403083ed0036015c34a82012daa559448787c731a64e5cbb18133008e2fd44cd899717ee009c0198bf90c6a193405b85dc80170fb4bb1800a8037096c02e805500a601dc0308063012601c4037863500a216cc0168bef24a64d9c00d80fb27be0ff408b804d00f9014631a874300ee024c35c811301b61e6402889110066026c07689250a0263345f7406f80c601c402a87430046026434b802d24a64d9c1fe811705f1018e003805500c21c7c35c8053005a494c0da83fd008e0b34299405380a60156089806a80a7008c05683ed004601dc031869700aa2f5c07083fd00a6036407a405382b6096c3ba86350c8218ec06580810d561cb4a51805280ab0384275869707da008c03b80630e6e1ae40ad83fd234e635407a89130c6a22e4c8482e700de168c07380550e5a2254a8d94a3014101be35c83ed0046018403b80630e6e0ff48d389131172642443e869709d603d4089800104b612ac037808b2e2a029401d814900e5022e35c8737234e244445388410c921c7c1d8826b07c6216c0898425013a029c04f8307011606ca037d3670059018e089806f0126026460486b9090a168c34b84eb264e163c5f7887d117212bca7a9909012a18d417381172a360f5406f81c501da0b5c9d6406180ca0504593811300460fb407b9763026a102447e91052aca2caa019c72d07da528c019400b8046002c38d871f00c1002e12d800b00bb5c54016400b800e008c5df80ab01f2190431a8023178e056c396805d112a528c00580e280bb1aac055802302b6096c3ba831f064a03fc0308063072603e431d805300b903fe0558023162e0c7c01184c100462f0c192873700460fb408480f90c6a00cc5e240f993f203de1fe80e1a4a600b2055c11300462f42034c6111642008c0348047010e3c92034c693164e1904308806901560f6407b93210bfe10f40e784cb0886139c173865911ae1f1c07040f787b21a4c435890301c31df403240dfa7aa0a7cc3581c681af028c016970f01ad033606680d5808e001407c40cd819a030c016840f01aa1ef409b8b9481ab00b4bf380cd005a030c06a80df000a00b4207975317262ecc35c85f51731037e207869507fa44a406f9753016a2e4c5cf86b7008e04dc1d18133120a23f445c91050dae476c0888bbc81bf139c04bc047012d0356066802d01aa103c03640d7826e012a066c0cd000a012a06ac0470145033606181ad07fa001435c80431561030e014802c814b011c09e402f8e8216cc3918652802330045cc849b16c9001e00780070a81003e2a089e3014a107421c80f700ae0044080822f001e0e94017401193c6029420e80f709aa034c00840a5afce1502017c5b30ca600fa007c22f0a8203dc00780a5164e1c6c1a484d52a6200bc4f140a5801e03dc39180a5004614a4b2889e32ffe1502052c0f707c22afc1c980e0801f03dc00783dd0989006e00d93a700360294b978aea814b044c57c803f013a2b540ab801b22262a5489188fd220a0414481872304ca6214574826715ae611457898a10149006e089803f07fa0274082890f0f8e035456a80d72246006c1ec8a950046030c0668ae481ab001457340af891613d44dd84c32b4a1384362919b2e9d029608e8a9880930c94024405780ae24e2018c72300610036384800c80571aac015408781aa037a034c71b01fd013635c91db122622e441482bb0cc20ae405782ab318a0612022c71d05a900fe0438c2517ba00fc5b680a5005a05340348267063e055c901970f26162fb41ec8af3009a30842d99866807f021c612803f005a02940da8157008a0fa40be4045805a029401f818f021600fc0a680690ece2f74579814118321b0420298cd17da14042d999271222243c20c91cd18224a740228bca821700b4052803f031e0534034810b17da2bcc0a085010e46060a085cbdd007e00b4080c047322902965d080a517ba00fc016948d00d2636c0808b6d09360502080c087184902960438c25008e00fc01681b526062fb40348c210e360534b288bca810f001c016408587c2050201fc02d000e2f74080802d025e308401f8c2500d2))) (q (ReplayFast.packedGroup 6 0x4e27a8096801300b41d88009002615f401487bd026e00040078be316a200ca009c02d00521ef41d88009026e2f5a004c02d0052000424583b10afa003c34a80090b4a03cc9a28c0d000a01a430884e70d72006c24d869d02622d9c57683852b6d002601680290f7a00040078695001230345eb800500d2371434e84bd15d9002601683b1005200040078009002316bc01940098002003c5f180050c220092000c0c3032e00640078001005a00240778bd5130e02a424298430b5e007c5a84009805a003c0008009032e00640088ab50b4e02a424298430b5e2acc0808ab680230014016800f000200240cb80190026004400a801d0b4e1214c218047006a063c09b401d808e04dc0c78074802b1ae40cb8019001e1a54058801d039a1c8c00a401d801e02a424298430b5e2f9a00acbf512ba2f92009c0010012065c00c800f03d60f8404280a90b5e2c7a008c005005a00240cb8047322a04dc0588267000e01e2000c009032e00646008be3005a2b0c0088bf3001e001459583e10001004600785a71586001459593ab11fa451c44b8905090a4bb44748c0d029206d4008818f00625c4a008c00f0b4e2b0c34a8af905fa652435d824f0bcd00260cb8019001e1a543b3800b002230044e089c517c62e9c2d38485000a006c595872306161e0c48188fd112e00b40048bf30a024bb44749791181a052460f81b5002a066c0ce83d6801300445f1800b000a003c5d3801b005a00064f185070eaa523409080010012153a008c00b032e003c34a802100262c745cc80110d3a2bac12b802d001e1a54a6088fd220a240c45389051172231c34e8aeb0e461ae420a97e917f217ac39f9233068e13fc00e875523ce2ff200ecbe50a6a537cb5f40138042003c35c800b00321a5405485930b5e00b400e8b9716362f9c24d869d036a2d8c57484152f32095cc3696bf02a6004c05e401d801e1a54005802100321ae42c9802d004e02a42d785a70056040458f8b67003a137a015d48d011a302407882a30401009e58c8b9517a6126c34e808316c1008600786b9032e006400280ef17aa261c05485930b5e2d44016801f97a606d400f8bdb043a2f7a009c20d022a02e2007c02d0052011c01b806b00960014032871f001e009c0288913252a22e401080d7002653d400c8611019203ac01e4013801e14ac01b86350c76004a010c03700d6003c01380511222229c295804b000a019438f8020804f003c0258047008264540164021813e001cc7797bf0c6a004e0218088801f00dc025800500ca1c7c03587370d72011c06280a700260084020804f1222229c015875d001e035c005806d008a0c2c38f87370ed2140402681d5005a05240da8026805718d402580370c820324972801900d61ae400980210082013c488800500ca011c0cb803b079e052401581370146063c016402b8a02010401b87370ed20314053800b055201b40ea80b7004d0086009803700960014032871f00d61cdc023855b0b625eacc7a8911121e032445391cd0e5a288c01c9239001e006431a863b01ae00ac0108089125e0aa4033817b28ea5734bf24051943600ec09d85a0809f4abc022c1970075010e9ef8012807b001403285fd27ba10f409480be80730014032871f31ea1d6ca7880c8806700cc01e803907125b645e940398b7200e201ec6950b721ef4a4190f30b4a300435c803d2c9e2ff201ec5a5000a010a019c6950b721ef401990f3007a0014a4181cd18021c8c35c895d0087046c303812b173100f62dc87bd21e60e24bcb802c806716e43de87e4800716e42be85a5000500962d285b9174e03f45958c170e460c2c2f4869b19aa241447e9295117200b401f87bd004a307c0198af901ba066c2c590f2806723f444b89051172169412b80b517e600f446e8b730cce5fa2012c10f004a44b400c84e7087a4d7a018c3fd0c11009e2f785ed311634e200ac5ef0bda34d400a8d4c8043004c976803a803300fc0618bd1007e0064016815700421e5c01987bd00620ff4889826500b2009c0b2804e806300c40164033803200b40058047031e009e17e8026804300b45df80ad00860ff400c93a724a601740ab826500ae0144022816501a200cc17380610c6a02c4010406182ae099492993a72d4a5c2c13094bf039619cc33c804902d203045a7921e80af5c3c98082fd0271011600c804307fa4e9c929805d008901460218797084101160cb80ad0d2a014402388fd322a44145e098851785010e00c8bbf0e5a00b4018800b000a00b40cb8bc3036a00640ab80ad00ba010c11d982d2d6a16cc39a873f178202ec00f8b74808702b4391814080632efc00280ad0d2a00643cb87bd0062010c0728bc517862c5c5af872304e5010e00c87970f7a00c43cb87bd003200cc04780b1216900ce3cb87bd00323c348d193008063055c47f8077081e023c013d3011e19006601f8019172602b434a8bbf000a006c01940198032065c0138bc10b662f0a00cc02d05ba018400c8b93015a023401f8bc12f2a1d042808bbf006200140a04027805a02340304019815a2e4c5e6871b0032100c572802d00c22efc0138bc5015a54c48a58bc2804f02345e04019815a2e4c0308043024a0d4c00c8045165e2c9c59993f31226244494a88c7114e01bc2b2802716621a6c13c921d261a051c990817f108d) (q (ReplayFast.packedGroup 4 0x7ac58e872322464cdc482831d252a017c6c881650e020124bd88bf71fe24f745fc86350d8e0032005c0cd274d001e0028003001200b4b8780068013002c002c197018600140018001001e300400487bd285a2ad48b2938500590026061800318021ae4002800f0d2a2ff4091801106560f7434e94c1002e08045758905005a0ff412b88c711725fa40044011800607345ea4009873e2fe2003c04700e9001600181971731000e0008003001200145cd8013005900160028011008e00b40ab8267000e0ea403d4011801603549e4802c800b044c2be8001001e122c00d80050046007427a801115662c6c89188fd220a10d48cf92070069004600080230d724abc2d98913121e1f1c00c8b190022005200cc7c7001e448c00c8ab0803b003c0018be7016600bc58f4005800600145eb83e906320014000848b285a13d4029801d015e0984c12930702e2033c2f0401da40e035200dc1130006303400d811317c5006e000942d02262b0c007800525ea2cac60b860b185100663e3800f000250b400292f500222a7455c805b157d00460078741000a000497a829d0ca61ae48918b21197a0152001c001001e00b4008812702ae000c8d18941018e103c11c98a9033d004601680090002003c0148011174d0056000806915390026000802d0012) (ReplayFast.packedGroup 1 0xfc0008005305e0014004802d0016055c08980030002003c34a8c01156a1ae40038b650e86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40415 : (runProg 6 (evenMask 217) (s40415,get4 s40415 0) p40415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h10 h15 h32 h42 h64 h74 h78 h96 h100 h103 h110 h111 h120 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40415 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,(R (R Z7485 u64 64) u110 110),(R u1 Z4 1)⟩,⟨Z938,Z4626,Z938,Z938⟩,⟨Z1566,(R (R Z5631 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2584,(R Z6803 u111 111),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z202 65),Z3690,(R Z7679 u111 111),(R u65 Z202 65)⟩,⟨Z1104,(R Z5034 u15 15),Z1104,Z1104⟩,⟨(R u4 Z1838 4),(R (R (R Z5783 u42 42) u120 120) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R Z7036 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5278,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2095 57),(R (R Z6146 u10 10) u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),(R (R Z7111 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4386,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1386,(R Z5478 u124 124),Z1386,Z1386⟩,⟨Z2299,(R Z6477 u110 110),Z2299,Z2299⟩,⟨(R Z3182 u64 64),Z7242,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3534,(R Z7564 u111 111),(R u65 Z25 65)⟩,⟨Z970,(R Z4682 u124 124),Z970,Z970⟩,⟨(R Z1602 u96 96),(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2639,Z6872,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z262 78),Z3746,(R (R Z7727 u110 110) u111 111),(R u78 Z262 78)⟩,⟨Z1124,(R (R Z5089 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1935,Z5837,Z1935,Z1935⟩,⟨(R u53 Z2761 53),(R (R Z7055 u10 10) u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z538,(R Z4088 u15 15),Z538,Z538⟩,⟨(R u121 Z1276 121),(R (R Z5346 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6218 u110 110),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R u57 Z2951 57),(R (R Z7131 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4442 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1420 u32 32),(R (R (R Z5517 u32 32) u96 96) u120 120),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2347 u111 111),(R Z6626 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3237,Z7337,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3575,(R Z7630 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4939 u15 15) u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1734 u42 42),(R Z5684 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2677,(R (R Z6896 u10 10) u74 74),Z2677,Z2677⟩⟩,⟨⟨Z321,Z3784,(R Z7807 u64 64),Z321⟩,⟨Z1155,(R (R Z5125 u32 32) u96 96),Z1155,Z1155⟩,⟨(R Z1971 u110 110),Z5983,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2821 53),(R (R Z7075 u10 10) u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4202 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1325,(R Z5381 u42 42),Z1325,Z1325⟩,⟨Z2217,Z6302,Z2217,Z2217⟩,⟨(R u57 Z3011 57),(R (R (R Z7159 u10 10) u74 74) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4465 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1476,(R (R Z5589 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2459,(R (R Z6697 u64 64) u110 110),Z2459,Z2459⟩,⟨Z3317,(R Z7422 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3613,Z7655,(R u4 Z157 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4990 u15 15) u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1788 u39 39),(R Z5761 u42 42),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2725 53),Z6964,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3833,(R (R Z7839 u64 64) u110 110),(R u68 Z361 68)⟩,⟨Z1179,(R Z5225 u42 42),Z1179,Z1179⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6086 u110 110),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2885 u64 64),(R (R (R Z7092 u10 10) u74 74) u111 111),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4320 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1358,(R (R (R Z5433 u32 32) u42 42) u96 96),Z1358,Z1358⟩,⟨Z2252,Z6366,Z2252,Z2252⟩,⟨Z3076,Z7194,Z3076,Z3076⟩⟩,⟨⟨Z894,(R (R Z4574 u42 42) u120 120),Z894,Z894⟩,⟨Z1518,(R (R (R Z5615 u32 32) u42 42) u96 96),Z1518,Z1518⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z6734 u10 10) u74 74),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3376,Z7462,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3471,Z7501,(R u1 Z10 1)⟩,⟨Z944,(R Z4638 u124 124),Z944,Z944⟩,⟨Z1590,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1590,Z1590⟩,⟨Z2601,Z6823,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z212 65),Z3716,(R (R Z7684 u64 64) u110 110),(R u65 Z212 65)⟩,⟨Z1110,(R Z5040 u15 15),Z1110,Z1110⟩,⟨(R u53 Z1891 53),Z5797,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2749 117),(R (R Z7040 u10 10) u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z493,Z3879,Z493,Z493⟩,⟨(R u57 Z1239 57),(R Z5289 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),(R (R (R Z6158 u10 10) u74 74) u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2938 121),(R (R (R Z7115 u10 10) u74 74) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z734,(R (R (R Z4430 u32 32) u42 42) u96 96),Z734,Z734⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨Z2308,(R Z6490 u64 64),Z2308,Z2308⟩,⟨Z3199,Z7259,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7576,(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z4706,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1663 1),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,(R (R Z6878 u110 110) u111 111),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z269 78),Z3758,(R (R Z7731 u64 64) u111 111),(R u78 Z269 78)⟩,⟨Z1128,Z5095,Z1128,Z1128⟩,⟨Z1945,(R Z5843 u120 120),Z1945,Z1945⟩,⟨(R u117 Z2785 117),(R (R Z7062 u10 10) u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z544,(R (R Z4108 u15 15) u120 120),Z544,Z544⟩,⟨Z1282,(R (R Z5350 u32 32) u96 96),Z1282,Z1282⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6232 u64 64),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u121 Z2978 121),(R (R (R Z7141 u10 10) u74 74) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4448 u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5522 u42 42),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2362,Z6646,Z2362,Z2362⟩,⟨(R Z3258 u111 111),Z7386,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3583,Z7635,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1743,Z5693,Z1743,Z1743⟩,⟨Z2683,(R (R (R Z6900 u10 10) u64 64) u74 74),Z2683,Z2683⟩⟩,⟨⟨Z328,Z3792,(R Z7817 u64 64),Z328⟩,⟨Z1161,(R Z5134 u120 120),Z1161,Z1161⟩,⟨(R Z1975 u110 110),(R Z6028 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R (R Z7079 u10 10) u74 74) u111 111),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z599,(R Z4242 u124 124),Z599,Z599⟩,⟨Z1336,(R Z5399 u120 120),Z1336,Z1336⟩,⟨Z2225,Z6326,Z2225,Z2225⟩,⟨(R u57 Z3015 57),(R (R Z7165 u10 10) u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4478,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1484,(R (R Z5593 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2467,(R (R Z6706 u64 64) u111 111),Z2467,Z2467⟩,⟨Z3337,Z7428,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3637,Z7660,(R u68 Z162 68)⟩,⟨Z1070,(R Z5000 u15 15),Z1070,Z1070⟩,⟨Z1805,(R (R Z5765 u42 42) u124 124),Z1805,Z1805⟩,⟨(R u53 Z2729 53),Z6977,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3841,(R (R Z7843 u110 110) u111 111),(R u68 Z371 68)⟩,⟨Z1186,(R (R Z5238 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2042,(R Z6100 u64 64),Z2042,Z2042⟩,⟨(R u57 Z2918 57),(R (R Z7096 u10 10) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z639,Z4336,Z639,Z639⟩,⟨Z1368,(R (R Z5437 u32 32) u96 96),Z1368,Z1368⟩,⟨(R Z2268 u42 42),(R Z6398 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7200,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z901,Z4592,Z901,Z901⟩,⟨(R u78 Z1532 78),(R (R Z5619 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6742 u10 10) u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,Z7468,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R Z7511 u64 64),(R u1 Z15 1)⟩,⟨Z956,Z4652,Z956,Z956⟩,⟨Z1594,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1594,Z1594⟩,⟨Z2608,(R Z6828 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z219 65),Z3727,(R Z7693 u110 110),(R u65 Z219 65)⟩,⟨Z1116,(R (R Z5048 u15 15) u124 124),Z1116,Z1116⟩,⟨(R u117 Z1907 117),(R Z5813 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,(R (R Z7046 u10 10) u74 74),Z2753,Z2753⟩⟩,⟨⟨(R Z518 u15 15),Z3883,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u57 Z1250 57),Z5306,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),Z6170,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),(R (R Z7121 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z742,(R (R Z4434 u32 32) u96 96),Z742,Z742⟩,⟨Z1394,(R Z5506 u124 124),Z1394,Z1394⟩,⟨Z2318,(R Z6519 u110 110),Z2318,Z2318⟩,⟨(R Z3207 u110 110),(R Z7288 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,(R Z7596 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R Z4722 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1692 65),(R Z5665 u42 42),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,(R (R Z6884 u10 10) u74 74),Z2663,Z2663⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3762,(R (R Z7767 u64 64) u111 111),(R (R Z303 u15 15) u39 39)⟩,⟨Z1134,(R (R (R Z5117 u32 32) u42 42) u96 96),Z1134,Z1134⟩,⟨Z1950,Z5855,Z1950,Z1950⟩,⟨(R u117 Z2789 117),(R (R (R Z7067 u10 10) u64 64) u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4137 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1299,Z5357,Z1299,Z1299⟩,⟨Z2196,Z6266,Z2196,Z2196⟩,⟨(R u121 Z2982 121),(R (R Z7146 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z785 78),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1447,(R Z5549 u42 42),Z1447,Z1447⟩,⟨Z2407,Z6666,Z2407,Z2407⟩,⟨(R Z3263 u111 111),Z7403,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3591,(R Z7639 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4982 u15 15) u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1760 u100 100),Z5700,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z6913 u110 110),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3806,(R (R Z7829 u64 64) u110 110),(R u4 Z340 4)⟩,⟨Z1166,(R Z5179 u120 120),Z1166,Z1166⟩,⟨(R u103 Z2009 103),Z6042,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2872,(R (R Z7083 u10 10) u74 74),Z2872,Z2872⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4263 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1340 u74 74),(R Z5408 u120 120),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2239,(R Z6337 u111 111),Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R (R (R (R Z7169 u10 10) u64 64) u74 74) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z879,Z4494,Z879,Z879⟩,⟨Z1496,(R (R Z5597 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2476,(R (R Z6713 u10 10) u74 74),Z2476,Z2476⟩,⟨Z3352,Z7432,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3645,Z7665,(R u68 Z168 68)⟩,⟨Z1088,(R (R Z5019 u15 15) u42 42),Z1088,Z1088⟩,⟨(R u4 Z1825 4),(R Z5772 u42 42),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R Z6991 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3860,(R (R Z7849 u110 110) u111 111),(R u68 Z378 68)⟩,⟨Z1198,(R (R Z5242 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z2052 u39 39),(R (R Z6114 u10 10) u74 74),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2926 57),(R (R (R Z7103 u10 10) u74 74) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4358 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1374,(R (R Z5441 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2281,Z6426,Z2281,Z2281⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7209,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z911,(R Z4606 u120 120),Z911,Z911⟩,⟨(R u78 Z1536 78),(R (R Z5623 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z6747 u10 10) u64 64) u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3390,(R Z7476 u111 111),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7539,(R u65 Z21 65)⟩,⟨Z966,Z4670,Z966,Z966⟩,⟨Z1598,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1598,Z1598⟩,⟨Z2613,(R Z6860 u111 111),Z2613,Z2613⟩⟩,⟨⟨(R Z250 u14 14),Z3735,(R Z7717 u64 64),(R Z250 u14 14)⟩,⟨Z1120,(R Z5070 u124 124),Z1120,Z1120⟩,⟨(R u117 Z1914 117),(R Z5825 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2757 53),(R (R Z7051 u10 10) u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z529,(R (R (R Z4069 u15 15) u32 32) u96 96),Z529,Z529⟩,⟨(R u121 Z1268 121),(R (R (R Z5342 u32 32) u42 42) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2131,Z6186,Z2131,Z2131⟩,⟨Z2946,(R (R (R Z7125 u10 10) u74 74) u111 111),Z2946,Z2946⟩⟩,⟨⟨Z752,(R (R Z4438 u32 32) u96 96),Z752,Z752⟩,⟨Z1409,(R (R Z5513 u32 32) u96 96),Z1409,Z1409⟩,⟨(R (R Z2342 u110 110) u111 111),Z6578,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3232 u64 64),Z7296,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3566,(R Z7617 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4914 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1703 65),(R Z5670 u42 42),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,(R (R Z6889 u10 10) u74 74),Z2668,Z2668⟩⟩,⟨⟨(R u103 Z311 103),Z3778,Z7797,(R u103 Z311 103)⟩,⟨Z1150,(R (R Z5121 u32 32) u96 96),Z1150,Z1150⟩,⟨Z1962,(R Z5872 u124 124),Z1962,Z1962⟩,⟨(R u53 Z2808 53),(R (R Z7071 u10 10) u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4166,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1313 u10 10),Z5361,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2210,(R Z6289 u64 64),Z2210,Z2210⟩,⟨(R u57 Z3001 57),(R (R Z7153 u10 10) u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4461 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1471,Z5571,Z1471,Z1471⟩,⟨Z2454,(R Z6678 u111 111),Z2454,Z2454⟩,⟨(R (R Z3313 u96 96) u124 124),Z7412,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3596,Z7643,(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4986 u15 15) u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1764 u100 100),(R Z5756 u42 42),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u53 Z2721 53),(R Z6942 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3828,(R Z7834 u111 111),(R u4 Z347 4)⟩,⟨Z1174,Z5215,Z1174,Z1174⟩,⟨(R u103 Z2022 103),Z6058,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2881 u64 64),(R (R Z7088 u10 10) u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4302 u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1346,Z5424,Z1346,Z1346⟩,⟨Z2247,(R Z6346 u64 64),Z2247,Z2247⟩,⟨Z3072,Z7188,Z3072,Z3072⟩⟩,⟨⟨Z888,Z4506,Z888,Z888⟩,⟨Z1500,(R (R (R Z5611 u32 32) u42 42) u96 96),Z1500,Z1500⟩,⟨Z2497,Z6725,Z2497,Z2497⟩,⟨Z3359,Z7442,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3671,(R Z7675 u111 111),Z175⟩,⟨Z1099,(R Z5028 u15 15),Z1099,Z1099⟩,⟨(R u4 Z1833 4),(R (R Z5779 u42 42) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R Z7027 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1211,(R (R Z5246 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u103 Z2065 103),(R (R Z6129 u10 10) u74 74),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2930 121),(R (R Z7107 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R Z4370 u32 32) u96 96),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1378,(R Z5465 u42 42),Z1378,Z1378⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6448 u64 64),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3175,(R Z7234 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z916,Z4614,Z916,Z916⟩,⟨(R u78 Z1546 78),(R (R Z5627 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2560,Z6787,Z2560,Z2560⟩,⟨Z3427,(R Z7480 u111 111),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R Z7486 u111 111),(R u1 Z5 1)⟩,⟨Z940,Z4632,Z940,Z940⟩,⟨Z1568,(R (R Z5632 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2585,(R Z6805 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3691,Z7680,(R u65 Z206 65)⟩,⟨Z1105,(R Z5035 u15 15),Z1105,Z1105⟩,⟨Z1871,(R (R Z5786 u42 42) u124 124),Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R (R Z7037 u10 10) u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3876,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5282 u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 Z2097 57),(R (R Z6148 u10 10) u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2935 121),(R (R Z7112 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4410 u124 124),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1387,Z5489,Z1387,Z1387⟩,⟨Z2300,(R Z6478 u110 110),Z2300,Z2300⟩,⟨Z3183,Z7246,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3536,Z7567,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z4690,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1603 u96 96),(R (R (R Z5648 u32 32) u96 96) u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2645,(R Z6873 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z263 78),Z3750,(R Z7728 u110 110),(R u78 Z263 78)⟩,⟨Z1125,Z5090,Z1125,Z1125⟩,⟨Z1937,Z5838,Z1937,Z1937⟩,⟨(R u53 Z2762 53),(R (R Z7056 u10 10) u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z540,(R Z4092 u15 15),Z540,Z540⟩,⟨(R u121 Z1277 121),(R (R Z5347 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6222 u111 111),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u57 Z2953 57),(R (R Z7135 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4443 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1422,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1422,Z1422⟩,⟨Z2350,Z6630,Z2350,Z2350⟩,⟨Z3242,(R Z7342 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z88,Z3579,(R (R Z7631 u64 64) u111 111),Z88⟩,⟨(R u68 Z1012 68),(R Z4945 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1735,Z5687,Z1735,Z1735⟩,⟨Z2678,(R (R (R Z6897 u10 10) u74 74) u110 110),Z2678,Z2678⟩⟩,⟨⟨(R u103 Z322 103),Z3786,(R (R Z7812 u110 110) u111 111),(R u103 Z322 103)⟩,⟨Z1157,(R (R Z5126 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z1972 u110 110),Z6002,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2843 117),(R (R Z7076 u10 10) u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4203 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1327,(R Z5386 u120 120),Z1327,Z1327⟩,⟨Z2219,Z6314,Z2219,Z2219⟩,⟨(R u57 Z3012 57),(R (R (R Z7160 u10 10) u74 74) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4466 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1478,(R (R Z5590 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2461,(R (R Z6698 u64 64) u110 110),Z2461,Z2461⟩,⟨Z3319,Z7423,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3620,(R Z7656 u110 110),(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),(R (R Z4992 u15 15) u42 42),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1789,(R Z5762 u42 42),Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z6971,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3835,(R Z7840 u111 111),(R u68 Z365 68)⟩,⟨Z1180,Z5228,Z1180,Z1180⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z6090 u111 111),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u57 Z2914 57),(R (R Z7093 u10 10) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4322,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1363,(R (R Z5434 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2259,Z6374,Z2259,Z2259⟩,⟨(R Z3077 u64 64),Z7195,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z895,(R (R Z4576 u42 42) u120 120),Z895,Z895⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R (R Z5616 u32 32) u42 42) u96 96),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z6736 u10 10) u74 74),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3378,(R Z7464 u110 110),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3472,Z7504,(R u1 Z11 1)⟩,⟨Z945,(R Z4640 u124 124),Z945,Z945⟩,⟨Z1591,(R (R Z5636 u32 32) u96 96),Z1591,Z1591⟩,⟨Z2602,Z6824,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z213 65),Z3719,(R Z7685 u111 111),(R u65 Z213 65)⟩,⟨Z1113,(R Z5041 u15 15),Z1113,Z1113⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5798 u120 120),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2750 117),(R (R Z7041 u10 10) u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3880,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u57 Z1242 57),(R Z5294 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R (R Z6162 u10 10) u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2939 121),(R (R Z7116 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z736,(R (R (R Z4431 u32 32) u42 42) u96 96),Z736,Z736⟩,⟨Z1391,(R Z5495 u120 120),Z1391,Z1391⟩,⟨Z2310,(R Z6492 u64 64),Z2310,Z2310⟩,⟨Z3202,Z7276,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,Z7582,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z4708,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u1 Z1666 1),(R (R Z5652 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2658,(R (R Z6880 u64 64) u110 110),Z2658,Z2658⟩⟩,⟨⟨(R u78 Z274 78),Z3759,(R Z7732 u64 64),(R u78 Z274 78)⟩,⟨Z1129,Z5097,Z1129,Z1129⟩,⟨Z1946,Z5845,Z1946,Z1946⟩,⟨(R u117 Z2786 117),(R (R (R Z7064 u10 10) u74 74) u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z545,(R (R Z4112 u15 15) u124 124),Z545,Z545⟩,⟨Z1288,(R (R Z5351 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2189,Z6238,Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R (R Z7143 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4449 u32 32) u96 96),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5542 u42 42),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6654,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3259,(R Z7387 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3585,Z7636,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R Z4972 u15 15),Z1018,Z1018⟩,⟨Z1744,Z5696,Z1744,Z1744⟩,⟨Z2684,Z6904,Z2684,Z2684⟩⟩,⟨⟨Z334,Z3801,Z7821,Z334⟩,⟨Z1163,(R Z5135 u124 124),Z1163,Z1163⟩,⟨(R Z1976 u110 110),(R (R Z6030 u10 10) u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2847 117),(R (R Z7080 u10 10) u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z618,Z4248,Z618,Z618⟩,⟨(R Z1337 u74 74),(R Z5404 u120 120),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R Z2236 u111 111),Z6330,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3036 121),(R (R (R Z7166 u10 10) u64 64) u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4482,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1485,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1485,Z1485⟩,⟨Z2469,(R (R Z6708 u64 64) u111 111),Z2469,Z2469⟩,⟨Z3339,Z7429,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3641,Z7661,(R u68 Z164 68)⟩,⟨Z1076,(R (R Z5013 u15 15) u42 42),Z1076,Z1076⟩,⟨(R u103 Z1808 103),(R Z5766 u42 42),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2731 53),(R Z6979 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3854,(R (R Z7845 u64 64) u110 110),(R u68 Z372 68)⟩,⟨Z1189,(R (R Z5239 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2044,(R (R Z6102 u10 10) u74 74),Z2044,Z2044⟩,⟨(R u57 Z2920 57),(R (R Z7100 u10 10) u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z640,Z4350,Z640,Z640⟩,⟨Z1370,(R (R Z5438 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2269,(R Z6400 u64 64),Z2269,Z2269⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7201 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z903,Z4596,Z903,Z903⟩,⟨Z1533,(R (R Z5620 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6743 u10 10) u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,Z7472,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,Z7514,(R u1 Z16 1)⟩,⟨Z958,Z4654,Z958,Z958⟩,⟨Z1595,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1595,Z1595⟩,⟨Z2609,(R Z6838 u64 64),Z2609,Z2609⟩⟩,⟨⟨Z225,Z3729,(R Z7696 u64 64),Z225⟩,⟨Z1117,(R Z5050 u15 15),Z1117,Z1117⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5818,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2754 53),(R (R Z7047 u10 10) u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z523,Z3884,Z523,Z523⟩,⟨(R u57 Z1253 57),(R (R Z5314 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),Z6174,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),(R (R Z7122 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z743,(R (R Z4435 u32 32) u96 96),Z743,Z743⟩,⟨Z1398,(R (R Z5509 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2319,(R Z6521 u111 111),Z2319,Z2319⟩,⟨(R Z3208 u110 110),(R (R Z7289 u64 64) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,Z7599,(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4724 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1694 65),(R Z5666 u42 42),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R (R Z6886 u10 10) u74 74),Z2665,Z2665⟩⟩,⟨⟨(R Z304 u39 39),Z3763,(R Z7790 u64 64),(R Z304 u39 39)⟩,⟨Z1135,(R (R Z5118 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1951,(R Z5860 u124 124),Z1951,Z1951⟩,⟨(R Z2805 u120 120),(R (R Z7068 u10 10) u74 74),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4138 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1310,Z5358,Z1310,Z1310⟩,⟨Z2198,Z6270,Z2198,Z2198⟩,⟨(R Z2998 u124 124),(R (R Z7150 u10 10) u74 74),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u78 Z786 78),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1450,(R Z5550 u42 42),Z1450,Z1450⟩,⟨Z2413,(R Z6670 u64 64),Z2413,Z2413⟩,⟨Z3293,Z7404,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3593,(R Z7640 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),(R (R (R Z4983 u15 15) u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1761 u100 100),(R Z5705 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2716 u100 100) u124 124),Z6934,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3823,(R (R Z7831 u64 64) u111 111),(R u4 Z341 4)⟩,⟨Z1167,(R Z5184 u124 124),Z1167,Z1167⟩,⟨(R u103 Z2010 103),Z6046,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2875,(R (R Z7084 u10 10) u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4264 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1341,(R Z5414 u120 120),Z1341,Z1341⟩,⟨(R Z2240 u111 111),(R Z6338 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3040 121),(R (R (R Z7170 u10 10) u74 74) u111 111),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z882,Z4496,Z882,Z882⟩,⟨Z1497,(R (R (R Z5608 u32 32) u42 42) u96 96),Z1497,Z1497⟩,⟨(R Z2477 u64 64),Z6714,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3353,(R Z7433 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3647,Z7667,(R u68 Z169 68)⟩,⟨Z1090,(R Z5021 u15 15),Z1090,Z1090⟩,⟨(R u4 Z1827 4),(R Z5774 u42 42),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z7008 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3861,(R (R (R Z7850 u64 64) u110 110) u111 111),(R u68 Z379 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5243 u32 32) u96 96) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2055 u39 39),(R (R Z6118 u10 10) u74 74),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u57 Z2927 57),(R (R (R Z7104 u10 10) u74 74) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4362,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1375,(R (R Z5442 u32 32) u96 96),Z1375,Z1375⟩,⟨(R (R Z2289 u100 100) u124 124),Z6430,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7220,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z913,(R Z4608 u120 120),Z913,Z913⟩,⟨(R u78 Z1543 78),(R (R Z5624 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6753,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,Z7477,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R Z7553 u110 110),(R u65 Z22 65)⟩,⟨Z967,Z4674,Z967,Z967⟩,⟨Z1599,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1599,Z1599⟩,⟨Z2623,(R Z6862 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R Z253 u14 14),Z3737,Z7718,(R Z253 u14 14)⟩,⟨Z1121,Z5073,Z1121,Z1121⟩,⟨(R u117 Z1917 117),Z5826,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),(R (R (R Z7052 u10 10) u64 64) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z531,(R (R (R Z4070 u15 15) u32 32) u96 96),Z531,Z531⟩,⟨(R u121 Z1270 121),(R (R Z5343 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,Z6206,Z2164,Z2164⟩,⟨(R u57 Z2947 57),(R (R Z7126 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4439 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1410,(R (R Z5514 u32 32) u96 96),Z1410,Z1410⟩,⟨(R (R Z2344 u110 110) u111 111),Z6602,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3233 u64 64),Z7299,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3568,(R Z7626 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z4924 u15 15) u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1706,Z5675,Z1706,Z1706⟩,⟨Z2671,(R (R Z6890 u10 10) u74 74),Z2671,Z2671⟩⟩,⟨⟨Z315,Z3780,Z7801,Z315⟩,⟨Z1151,(R (R Z5122 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1963,(R (R Z5958 u10 10) u74 74),Z1963,Z1963⟩,⟨(R u53 Z2810 53),(R (R Z7072 u10 10) u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4174 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1315,(R Z5376 u42 42),Z1315,Z1315⟩,⟨Z2212,(R Z6292 u64 64),Z2212,Z2212⟩,⟨(R u57 Z3002 57),(R (R Z7156 u10 10) u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z4462 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1472,Z5572,Z1472,Z1472⟩,⟨Z2455,Z6682,Z2455,Z2455⟩,⟨(R (R Z3314 u96 96) u120 120),Z7416,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3602,Z7646,(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1765,(R (R Z5757 u42 42) u120 120),Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R Z6945 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3829,(R Z7836 u64 64),(R u4 Z351 4)⟩,⟨Z1176,Z5217,Z1176,Z1176⟩,⟨(R (R u103 Z2024 103) u111 111),Z6074,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2882,(R (R Z7089 u10 10) u74 74),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z631 78),Z4306,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1347,(R Z5427 u120 120),Z1347,Z1347⟩,⟨Z2248,(R Z6348 u64 64),Z2248,Z2248⟩,⟨(R Z3073 u64 64),Z7190,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z890,Z4510,Z890,Z890⟩,⟨Z1505,(R (R (R Z5612 u32 32) u42 42) u96 96),Z1505,Z1505⟩,⟨Z2498,(R Z6730 u64 64),Z2498,Z2498⟩,⟨Z3372,(R Z7443 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3672,Z7676,(R u1 Z176 1)⟩,⟨Z1100,(R Z5029 u15 15),Z1100,Z1100⟩,⟨(R u4 Z1834 4),(R (R Z5780 u42 42) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),(R (R Z7031 u110 110) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3868,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1229 u96 96),(R Z5268 u42 42),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2071,(R (R Z6130 u10 10) u74 74),Z2071,Z2071⟩,⟨(R u121 Z2931 121),(R (R Z7108 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R Z4371 u32 32) u96 96),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1379,(R Z5467 u42 42),Z1379,Z1379⟩,⟨(R (R Z2294 u100 100) u124 124),Z6466,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R Z3179 u64 64),(R Z7235 u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z917,Z4616,Z917,Z917⟩,⟨(R Z1548 u96 96),(R (R (R Z5628 u32 32) u96 96) u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2576,(R Z6789 u110 110),Z2576,Z2576⟩,⟨Z3428,(R Z7482 u64 64),Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3469,(R (R Z7487 u64 64) u111 111),(R u1 Z7 1)⟩,⟨Z941,(R Z4634 u120 120),Z941,Z941⟩,⟨Z1571,(R (R Z5633 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2598,Z6818,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z207 65),Z3692,(R (R Z7682 u110 110) u111 111),(R u65 Z207 65)⟩,⟨Z1107,(R Z5036 u15 15),Z1107,Z1107⟩,⟨(R u53 Z1879 53),(R (R Z5787 u42 42) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),(R (R Z7038 u10 10) u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5284,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2100 57),(R (R Z6150 u10 10) u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),(R (R Z7113 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z732,(R (R Z4424 u32 32) u96 96),Z732,Z732⟩,⟨Z1388,(R Z5490 u120 120),Z1388,Z1388⟩,⟨Z2302,(R Z6482 u111 111),Z2302,Z2302⟩,⟨Z3195,(R Z7247 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3538,(R Z7574 u110 110),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),(R Z4698 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1604 u96 96),(R (R (R Z5649 u32 32) u96 96) u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2646,(R Z6874 u110 110),Z2646,Z2646⟩⟩,⟨⟨Z264,Z3754,(R (R Z7729 u64 64) u110 110),Z264⟩,⟨Z1126,Z5093,Z1126,Z1126⟩,⟨Z1939,(R Z5839 u120 120),Z1939,Z1939⟩,⟨(R u53 Z2763 53),(R (R Z7057 u10 10) u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z541,(R Z4094 u15 15),Z541,Z541⟩,⟨(R u121 Z1279 121),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u74 74),Z6226,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u57 Z2955 57),(R (R (R Z7136 u10 10) u64 64) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z758,(R (R Z4444 u32 32) u96 96),Z758,Z758⟩,⟨Z1423,(R (R Z5519 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2351,Z6634,Z2351,Z2351⟩,⟨Z3244,(R Z7352 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3581,(R Z7632 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4953 u15 15) u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1736 u42 42),Z5688,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2679,(R (R (R Z6898 u10 10) u74 74) u111 111),Z2679,Z2679⟩⟩,⟨⟨(R u103 Z323 103),Z3787,(R Z7813 u110 110),(R u103 Z323 103)⟩,⟨Z1158,Z5130,Z1158,Z1158⟩,⟨Z1973,(R Z6014 u110 110),Z1973,Z1973⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7077 u10 10) u74 74),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4204 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1329,Z5390,Z1329,Z1329⟩,⟨Z2223,Z6318,Z2223,Z2223⟩,⟨(R u57 Z3013 57),(R (R Z7161 u10 10) u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4467 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1479,(R (R Z5591 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2463,(R (R Z6700 u64 64) u110 110),Z2463,Z2463⟩,⟨Z3323,Z7424,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3633,(R Z7657 u111 111),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),(R Z4994 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z1802 103),(R Z5763 u42 42),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2727 53),Z6974,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3837,(R (R Z7841 u64 64) u111 111),(R u68 Z366 68)⟩,⟨Z1181,(R (R Z5235 u32 32) u96 96),Z1181,Z1181⟩,⟨(R (R u103 Z2029 103) u111 111),Z6094,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u57 Z2916 57),(R (R (R Z7094 u10 10) u64 64) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z637,Z4333,Z637,Z637⟩,⟨Z1364,(R (R Z5435 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2261,(R Z6390 u111 111),Z2261,Z2261⟩,⟨(R Z3078 u64 64),Z7196,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z897,(R Z4584 u42 42),Z897,Z897⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5617 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R Z6737 u10 10) u74 74),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3380,(R Z7465 u111 111),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,(R Z7508 u110 110),(R u1 Z12 1)⟩,⟨Z948,Z4646,Z948,Z948⟩,⟨Z1592,(R (R Z5637 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2605,(R Z6825 u110 110),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z214 65),Z3722,(R (R Z7686 u64 64) u111 111),(R u65 Z214 65)⟩,⟨Z1114,(R Z5042 u15 15),Z1114,Z1114⟩,⟨(R u117 Z1903 117),Z5802,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R (R Z7042 u10 10) u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3881,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u57 Z1244 57),Z5297,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),(R (R Z6164 u10 10) u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2940 121),(R (R (R Z7117 u10 10) u64 64) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z737,(R (R (R Z4432 u32 32) u42 42) u96 96),Z737,Z737⟩,⟨Z1392,(R Z5499 u120 120),Z1392,Z1392⟩,⟨Z2313,Z6510,Z2313,Z2313⟩,⟨(R Z3205 u110 110),Z7285,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7586,(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z4714 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u1 Z1668 1),(R Z5663 u42 42),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2660,(R (R Z6882 u64 64) u111 111),Z2660,Z2660⟩⟩,⟨⟨Z277,Z3760,(R Z7762 u64 64),Z277⟩,⟨Z1130,(R (R Z5102 u32 32) u96 96),Z1130,Z1130⟩,⟨Z1947,(R Z5849 u120 120),Z1947,Z1947⟩,⟨(R u117 Z2787 117),(R (R (R Z7065 u10 10) u74 74) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z546,(R Z4118 u15 15),Z546,Z546⟩,⟨Z1289,Z5355,Z1289,Z1289⟩,⟨Z2191,Z6242,Z2191,Z2191⟩,⟨(R u121 Z2980 121),(R (R (R Z7144 u10 10) u64 64) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4450 u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5543 u42 42),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2402,(R Z6658 u110 110),Z2402,Z2402⟩,⟨(R Z3260 u111 111),(R Z7397 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3586,Z7637,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R (R Z4979 u15 15) u32 32) u96 96),Z1023,Z1023⟩,⟨Z1746,(R Z5698 u120 120),Z1746,Z1746⟩,⟨Z2696,Z6905,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z335 4),Z3803,(R Z7822 u64 64),(R u4 Z335 4)⟩,⟨Z1164,(R Z5156 u42 42),Z1164,Z1164⟩,⟨(R u103 Z2004 103),Z6034,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R (R Z7081 u10 10) u64 64) u74 74),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z619,(R (R Z4261 u32 32) u96 96),Z619,Z619⟩,⟨(R Z1338 u74 74),Z5406,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2237 u111 111),(R Z6333 u110 110),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3037 121),(R (R (R (R Z7167 u10 10) u74 74) u110 110) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z859,Z4486,Z859,Z859⟩,⟨Z1487,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1487,Z1487⟩,⟨Z2472,(R Z6710 u64 64),Z2472,Z2472⟩,⟨Z3341,(R Z7430 u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3642,(R Z7663 u110 110),(R u68 Z165 68)⟩,⟨Z1079,(R (R Z5014 u15 15) u42 42),Z1079,Z1079⟩,⟨(R Z1815 u100 100),(R Z5768 u42 42),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u53 Z2732 53),Z6980,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3858,(R (R Z7847 u64 64) u111 111),(R u68 Z373 68)⟩,⟨Z1192,(R (R Z5240 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2046,(R (R Z6106 u10 10) u74 74),Z2046,Z2046⟩,⟨(R u57 Z2921 57),(R (R Z7101 u10 10) u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z641,Z4352,Z641,Z641⟩,⟨Z1372,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1372,Z1372⟩,⟨Z2272,Z6402,Z2272,Z2272⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7204,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z905,Z4598,Z905,Z905⟩,⟨(R u78 Z1534 78),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z6744 u10 10) u74 74) u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3386,Z7474,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7520,(R u1 Z18 1)⟩,⟨Z961,Z4656,Z961,Z961⟩,⟨Z1596,(R (R Z5641 u32 32) u96 96),Z1596,Z1596⟩,⟨Z2610,(R Z6847 u64 64),Z2610,Z2610⟩⟩,⟨⟨Z228,Z3730,Z7699,Z228⟩,⟨Z1118,(R (R Z5060 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5819 u120 120),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2755 53),(R (R Z7048 u10 10) u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z525,Z3885,Z525,Z525⟩,⟨(R u57 Z1254 57),(R (R Z5327 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z6178,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),(R (R Z7123 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z745,(R (R Z4436 u32 32) u96 96),Z745,Z745⟩,⟨Z1403,(R (R (R Z5511 u32 32) u42 42) u96 96),Z1403,Z1403⟩,⟨Z2320,Z6526,Z2320,Z2320⟩,⟨(R Z3209 u110 110),(R Z7290 u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨Z35,Z3563,Z7600,Z35⟩,⟨(R u4 Z990 4),(R Z4726 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1698 65),(R Z5667 u42 42),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R (R Z6887 u10 10) u74 74),Z2666,Z2666⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3775,(R (R Z7793 u64 64) u110 110),(R (R Z306 u15 15) u39 39)⟩,⟨Z1137,(R (R Z5119 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1954,(R Z5866 u124 124),Z1954,Z1954⟩,⟨Z2806,(R (R Z7069 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4139 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1311 u10 10),(R Z5359 u120 120),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2200,(R Z6277 u110 110),Z2200,Z2200⟩,⟨Z2999,(R (R (R Z7151 u10 10) u64 64) u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z788 78),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1469,Z5552,Z1469,Z1469⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6672 u64 64),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7405,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3594,Z7641,(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4984 u15 15) u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1762 u100 100),(R Z5753 u42 42),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z6935,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3826,(R Z7832 u64 64),(R u4 Z345 4)⟩,⟨Z1169,(R (R Z5195 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u103 Z2013 103),Z6050,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2878,(R (R Z7086 u10 10) u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z627 78),Z4266,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1343,(R (R Z5418 u32 32) u96 96),Z1343,Z1343⟩,⟨(R Z2241 u111 111),Z6342,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3041 121),(R (R (R (R Z7171 u10 10) u64 64) u74 74) u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z885,(R Z4498 u120 120),Z885,Z885⟩,⟨Z1498,(R (R (R Z5609 u32 32) u42 42) u96 96),Z1498,Z1498⟩,⟨(R Z2478 u64 64),Z6716,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3355,Z7438,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3649,Z7671,(R u68 Z171 68)⟩,⟨Z1093,(R Z5022 u15 15),Z1093,Z1093⟩,⟨(R u4 Z1828 4),(R (R Z5775 u42 42) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),(R Z7021 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z384,Z3862,(R (R Z7851 u64 64) u110 110),Z384⟩,⟨(R Z1207 u32 32),(R (R (R Z5244 u32 32) u96 96) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2058 103),(R (R Z6122 u10 10) u74 74),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2928 57),(R (R Z7105 u10 10) u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4364,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1376,Z5449,Z1376,Z1376⟩,⟨(R Z2290 u100 100),(R Z6438 u111 111),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7221,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z914,(R Z4610 u124 124),Z914,Z914⟩,⟨Z1544,(R (R Z5625 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6781,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,(R Z7478 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,(R Z7554 u111 111),(R u65 Z23 65)⟩,⟨Z968,Z4676,Z968,Z968⟩,⟨(R Z1600 u96 96),(R (R Z5645 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2634,(R Z6868 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R Z254 u14 14),Z3738,(R Z7719 u110 110),(R Z254 u14 14)⟩,⟨Z1122,(R (R Z5075 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1924,(R Z5834 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R (R Z7053 u10 10) u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z532,(R (R (R Z4071 u15 15) u32 32) u96 96),Z532,Z532⟩,⟨(R u121 Z1271 121),(R (R Z5344 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2176,Z6210,Z2176,Z2176⟩,⟨(R u57 Z2948 57),(R (R (R Z7127 u10 10) u64 64) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4440 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1415 u32 32),(R (R Z5515 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6606,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R Z3234 u64 64),Z7320,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3570,(R (R Z7627 u110 110) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4927 u15 15) u42 42),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1712,Z5680,Z1712,Z1712⟩,⟨Z2672,(R (R Z6893 u10 10) u74 74),Z2672,Z2672⟩⟩,⟨⟨(R u103 Z316 103),Z3782,(R Z7805 u111 111),(R u103 Z316 103)⟩,⟨Z1153,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1153,Z1153⟩,⟨Z1966,Z5970,Z1966,Z1966⟩,⟨(R u53 Z2817 53),(R (R Z7073 u10 10) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4178 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1316,(R (R Z5378 u42 42) u120 120),Z1316,Z1316⟩,⟨Z2213,Z6294,Z2213,Z2213⟩,⟨(R u57 Z3003 57),(R (R (R Z7157 u10 10) u64 64) u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z811,(R (R Z4463 u32 32) u96 96),Z811,Z811⟩,⟨Z1473,(R Z5585 u124 124),Z1473,Z1473⟩,⟨Z2456,(R (R Z6690 u110 110) u111 111),Z2456,Z2456⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7417,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3603,(R Z7648 u110 110),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z4988 u15 15) u32 32) u96 96) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1779,(R (R Z5758 u42 42) u124 124),Z1779,Z1779⟩,⟨(R u53 Z2723 53),Z6947,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3830,(R (R Z7837 u110 110) u111 111),(R u4 Z352 4)⟩,⟨Z1177,(R Z5218 u120 120),Z1177,Z1177⟩,⟨(R (R u103 Z2025 103) u111 111),Z6078,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R Z2883 u64 64),(R (R Z7090 u10 10) u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4314,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1349,(R Z5428 u124 124),Z1349,Z1349⟩,⟨Z2249,Z6350,Z2249,Z2249⟩,⟨(R Z3074 u64 64),Z7191,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z891,(R Z4558 u42 42),Z891,Z891⟩,⟨Z1507,(R (R (R (R Z5613 u32 32) u42 42) u96 96) u120 120),Z1507,Z1507⟩,⟨Z2499,(R (R Z6731 u10 10) u74 74),Z2499,Z2499⟩,⟨Z3373,(R Z7460 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3675,(R Z7677 u64 64),(R u1 Z180 1)⟩,⟨Z1101,(R Z5030 u15 15),Z1101,Z1101⟩,⟨(R u4 Z1836 4),(R Z5781 u42 42),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),(R (R Z7033 u64 64) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3873,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5273 u42 42) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z6138 u10 10) u74 74),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z2932 121),(R (R Z7109 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R Z4372 u32 32) u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1381,(R Z5468 u42 42),Z1381,Z1381⟩,⟨Z2295,Z6470,Z2295,Z2295⟩,⟨(R Z3180 u64 64),Z7238,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z924,Z4618,Z924,Z924⟩,⟨Z1553,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1553,Z1553⟩,⟨Z2581,Z6791,Z2581,Z2581⟩,⟨Z3430,(R (R Z7483 u110 110) u111 111),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3470,(R Z7488 u64 64),(R u1 Z8 1)⟩,⟨Z942,(R Z4636 u120 120),Z942,Z942⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5634 u32 32) u96 96) u120 120),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2599,Z6821,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z208 65),Z3696,(R Z7683 u110 110),(R u65 Z208 65)⟩,⟨Z1108,(R Z5037 u15 15),Z1108,Z1108⟩,⟨(R u53 Z1888 53),(R Z5792 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),(R (R Z7039 u10 10) u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3878,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1235,(R Z5288 u120 120),Z1235,Z1235⟩,⟨(R u121 Z2112 121),(R (R (R Z6154 u10 10) u74 74) u110 110),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2937 121),(R (R (R Z7114 u10 10) u74 74) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z733,(R (R (R Z4429 u32 32) u42 42) u96 96),Z733,Z733⟩,⟨Z1389,Z5493,Z1389,Z1389⟩,⟨Z2304,Z6486,Z2304,Z2304⟩,⟨Z3197,(R Z7256 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3539,(R Z7575 u111 111),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z4704,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1659,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1659,Z1659⟩,⟨Z2647,Z6876,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z268 78),Z3756,(R Z7730 u111 111),(R u78 Z268 78)⟩,⟨Z1127,Z5094,Z1127,Z1127⟩,⟨Z1942,Z5841,Z1942,Z1942⟩,⟨(R u117 Z2784 117),(R (R Z7060 u10 10) u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z543,(R Z4100 u15 15),Z543,Z543⟩,⟨(R u121 Z1280 121),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6229 u64 64),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u121 Z2977 121),(R (R Z7139 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4446 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1441 u96 96),(R (R Z5520 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2356,(R Z6642 u111 111),Z2356,Z2356⟩,⟨Z3246,Z7377,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3582,Z7634,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4960 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1738 u42 42),(R Z5689 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2681,(R (R Z6899 u10 10) u74 74),Z2681,Z2681⟩⟩,⟨⟨(R u103 Z327 103),Z3789,(R (R Z7814 u64 64) u110 110),(R u103 Z327 103)⟩,⟨Z1160,Z5131,Z1160,Z1160⟩,⟨(R Z1974 u110 110),Z6022,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2845 117),(R (R (R Z7078 u10 10) u74 74) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z595 u74 74),Z4236,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R Z1335 u74 74),(R Z5393 u120 120),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2224,Z6322,Z2224,Z2224⟩,⟨(R u57 Z3014 57),(R (R (R Z7162 u10 10) u64 64) u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4468 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1481,(R (R Z5592 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2465,(R Z6702 u111 111),Z2465,Z2465⟩,⟨Z3331,Z7426,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3635,Z7658,(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),(R Z4995 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z1803 103),(R (R Z5764 u42 42) u120 120),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2728 53),Z6976,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3839,(R Z7842 u64 64),(R u68 Z367 68)⟩,⟨Z1182,(R (R (R Z5237 u32 32) u42 42) u96 96),Z1182,Z1182⟩,⟨Z2030,(R Z6098 u64 64),Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R (R Z7095 u10 10) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z638,Z4334,Z638,Z638⟩,⟨Z1367,(R (R Z5436 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2264 u42 42),Z6394,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7198 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z899,(R Z4586 u42 42),Z899,Z899⟩,⟨Z1531,(R (R Z5618 u32 32) u96 96),Z1531,Z1531⟩,⟨(R Z2506 u110 110),(R (R Z6740 u10 10) u74 74),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3382,Z7466,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3488,Z7510,(R u1 Z14 1)⟩,⟨Z954,Z4650,Z954,Z954⟩,⟨Z1593,(R (R Z5638 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2607,(R Z6826 u111 111),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z218 65),Z3725,(R Z7687 u64 64),(R u65 Z218 65)⟩,⟨Z1115,(R (R Z5044 u15 15) u124 124),Z1115,Z1115⟩,⟨(R u117 Z1905 117),Z5810,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),(R (R Z7045 u10 10) u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z517,Z3882,Z517,Z517⟩,⟨(R u57 Z1248 57),(R Z5303 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),(R (R (R Z6168 u10 10) u64 64) u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2941 121),(R (R Z7120 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z739,(R (R Z4433 u32 32) u96 96),Z739,Z739⟩,⟨Z1393,(R Z5500 u124 124),Z1393,Z1393⟩,⟨Z2316,(R Z6517 u110 110),Z2316,Z2316⟩,⟨Z3206,(R (R Z7287 u110 110) u111 111),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7587 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R Z4718 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1689 65),(R Z5664 u42 42),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R Z6883 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z281,Z3761,(R (R Z7765 u64 64) u110 110),Z281⟩,⟨Z1132,(R (R Z5115 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1948,(R Z5854 u124 124),Z1948,Z1948⟩,⟨(R u117 Z2788 117),(R (R Z7066 u10 10) u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4120 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1290,Z5356,Z1290,Z1290⟩,⟨Z2194,Z6258,Z2194,Z2194⟩,⟨(R u121 Z2981 121),(R (R Z7145 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4452 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5548 u42 42) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2404,(R Z6662 u111 111),Z2404,Z2404⟩,⟨(R Z3261 u111 111),Z7399,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3589,Z7638,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z4981 u15 15) u32 32) u42 42) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1755,(R Z5699 u124 124),Z1755,Z1755⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z6911,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3805,(R Z7828 u110 110),(R u4 Z339 4)⟩,⟨Z1165,(R Z5174 u120 120),Z1165,Z1165⟩,⟨(R u103 Z2007 103),Z6038,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2866,(R (R Z7082 u10 10) u74 74),Z2866,Z2866⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4262 u32 32) u96 96),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1339 u74 74),Z5407,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R Z2238 u111 111),(R Z6334 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3038 121),(R (R (R Z7168 u10 10) u74 74) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z864,Z4490,Z864,Z864⟩,⟨Z1495,(R (R Z5596 u32 32) u96 96),Z1495,Z1495⟩,⟨(R Z2475 u64 64),(R Z6712 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3351,(R Z7431 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3644,(R Z7664 u111 111),(R u68 Z166 68)⟩,⟨Z1087,(R (R (R Z5017 u15 15) u42 42) u120 120),Z1087,Z1087⟩,⟨(R u4 Z1822 4),(R Z5769 u42 42),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R Z6981 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3859,(R Z7848 u64 64),(R u68 Z377 68)⟩,⟨Z1195,(R (R Z5241 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2047,(R (R Z6110 u10 10) u74 74),Z2047,Z2047⟩,⟨(R u57 Z2922 57),(R (R Z7102 u10 10) u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z651,(R Z4356 u120 120),Z651,Z651⟩,⟨Z1373,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1373,Z1373⟩,⟨Z2275,Z6418,Z2275,Z2275⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7208,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z908,Z4602,Z908,Z908⟩,⟨Z1535,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6746 u10 10) u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3388,(R Z7475 u110 110),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R Z7530 u64 64),(R u65 Z20 65)⟩,⟨Z964,Z4668,Z964,Z964⟩,⟨Z1597,(R (R Z5642 u32 32) u96 96),Z1597,Z1597⟩,⟨Z2611,(R Z6855 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R Z249 u14 14),Z3733,Z7710,(R Z249 u14 14)⟩,⟨Z1119,(R Z5069 u120 120),Z1119,Z1119⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5823,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2756 53),(R (R (R Z7049 u10 10) u74 74) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z526,Z3886,Z526,Z526⟩,⟨(R u121 Z1265 121),(R (R Z5340 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z6182,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2945 121),(R (R (R Z7124 u10 10) u74 74) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z748,(R (R Z4437 u32 32) u96 96),Z748,Z748⟩,⟨Z1404,(R (R Z5512 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2321,Z6562,Z2321,Z2321⟩,⟨Z3211,(R Z7292 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3564,Z7616,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4908 u15 15) u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1700 65),(R (R Z5669 u42 42) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R (R Z6888 u10 10) u74 74),Z2667,Z2667⟩⟩,⟨⟨Z310,Z3776,(R Z7796 u64 64),Z310⟩,⟨Z1146,(R (R Z5120 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1957,(R Z5867 u124 124),Z1957,Z1957⟩,⟨(R u53 Z2807 53),(R (R Z7070 u10 10) u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4140 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1312 u10 10),(R Z5360 u124 124),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2207,(R Z6282 u111 111),Z2207,Z2207⟩,⟨(R u57 Z3000 57),(R (R Z7152 u10 10) u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z797 78),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1470,(R Z5568 u120 120),Z1470,Z1470⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6674 u110 110),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7407 u110 110),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3595,(R Z7642 u64 64),(R u4 Z146 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z4985 u15 15) u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1763,(R Z5755 u42 42),Z1763,Z1763⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z6940,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3827,(R Z7833 u110 110),(R u4 Z346 4)⟩,⟨Z1172,(R (R Z5209 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u103 Z2016 103),Z6054,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2880 u64 64),(R (R Z7087 u10 10) u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z4278,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1344,Z5423,Z1344,Z1344⟩,⟨Z2242,(R Z6345 u64 64),Z2242,Z2242⟩,⟨Z3067,(R (R (R Z7172 u10 10) u64 64) u74 74),Z3067,Z3067⟩⟩,⟨⟨Z887,(R Z4502 u124 124),Z887,Z887⟩,⟨Z1499,(R (R (R Z5610 u32 32) u42 42) u96 96),Z1499,Z1499⟩,⟨(R Z2479 u64 64),Z6719,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3357,(R Z7440 u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3651,(R Z7674 u110 110),(R (R u68 Z174 68) u100 100)⟩,⟨Z1098,(R Z5023 u15 15),Z1098,Z1098⟩,⟨(R u4 Z1831 4),(R (R Z5776 u42 42) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),(R Z7026 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z387,Z3863,(R (R Z7852 u64 64) u111 111),Z387⟩,⟨Z1209,(R (R Z5245 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u103 Z2060 103),(R (R Z6126 u10 10) u74 74),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2929 57),(R (R (R Z7106 u10 10) u64 64) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4369 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1377,Z5452,Z1377,Z1377⟩,⟨(R (R Z2292 u100 100) u124 124),Z6442,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3158,Z7227,Z3158,Z3158⟩⟩,⟨⟨Z915,(R Z4612 u124 124),Z915,Z915⟩,⟨(R u78 Z1545 78),(R (R Z5626 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6782,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,(R Z7479 u110 110),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7556 u64 64),(R u65 Z24 65)⟩,⟨Z969,(R Z4678 u120 120),Z969,Z969⟩,⟨(R Z1601 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2635,(R Z6871 u111 111),Z2635,Z2635⟩⟩,⟨⟨(R u78 Z256 78),Z3739,(R Z7726 u64 64),(R u78 Z256 78)⟩,⟨Z1123,Z5088,Z1123,Z1123⟩,⟨Z1928,(R Z5835 u124 124),Z1928,Z1928⟩,⟨(R u53 Z2760 53),(R (R Z7054 u10 10) u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z535,(R (R (R Z4072 u15 15) u32 32) u96 96),Z535,Z535⟩,⟨(R u121 Z1274 121),(R (R Z5345 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2183 u110 110),Z6214,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2950 57),(R (R Z7129 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4441 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1417 u32 32),(R (R Z5516 u32 32) u96 96),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2346 u110 110),Z6622,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3235 u64 64),Z7332,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3574,(R (R Z7629 u64 64) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4936 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1724,Z5682,Z1724,Z1724⟩,⟨Z2673,(R (R Z6895 u10 10) u74 74),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z317 103),Z3783,Z7806,(R u103 Z317 103)⟩,⟨Z1154,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1154,Z1154⟩,⟨Z1969,Z5981,Z1969,Z1969⟩,⟨(R u53 Z2819 53),(R (R Z7074 u10 10) u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4201 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1319,(R (R Z5379 u42 42) u124 124),Z1319,Z1319⟩,⟨Z2215,Z6298,Z2215,Z2215⟩,⟨(R u57 Z3010 57),(R (R Z7158 u10 10) u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4464 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1474,(R (R (R Z5588 u32 32) u42 42) u96 96),Z1474,Z1474⟩,⟨Z2458,(R Z6694 u110 110),Z2458,Z2458⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7421,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3611,(R Z7651 u64 64),(R u4 Z156 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4989 u15 15) u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1787 u39 39),(R Z5759 u42 42),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2724 53),(R Z6956 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3831,(R Z7838 u110 110),(R u4 Z353 4)⟩,⟨Z1178,(R (R Z5222 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u103 Z2026 103),Z6082,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2884 u64 64),(R (R (R Z7091 u10 10) u74 74) u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4318 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1353,(R (R Z5431 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2250,Z6362,Z2250,Z2250⟩,⟨(R Z3075 u64 64),Z7192,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z892,(R Z4562 u42 42),Z892,Z892⟩,⟨Z1509,(R (R (R (R Z5614 u32 32) u42 42) u96 96) u124 124),Z1509,Z1509⟩,⟨Z2500,(R (R Z6733 u10 10) u74 74),Z2500,Z2500⟩,⟨Z3375,Z7461,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3677,(R Z7678 u110 110),(R u1 Z186 1)⟩,⟨Z1103,(R (R Z5032 u15 15) u120 120),Z1103,Z1103⟩,⟨(R u4 Z1837 4),(R Z5782 u42 42),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),(R (R Z7035 u64 64) u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3874,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1231 u120 120),(R (R Z5274 u42 42) u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2083,(R (R Z6142 u10 10) u74 74),Z2083,Z2083⟩,⟨(R u121 Z2933 121),(R (R Z7110 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4374,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1384,Z5476,Z1384,Z1384⟩,⟨Z2297,Z6474,Z2297,Z2297⟩,⟨(R Z3181 u64 64),Z7240,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z935,Z4624,Z935,Z935⟩,⟨Z1564,(R (R Z5630 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2582,(R Z6792 u64 64),Z2582,Z2582⟩,⟨Z3441,(R Z7484 u110 110),Z3441,Z3441⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40415 ok40415)
