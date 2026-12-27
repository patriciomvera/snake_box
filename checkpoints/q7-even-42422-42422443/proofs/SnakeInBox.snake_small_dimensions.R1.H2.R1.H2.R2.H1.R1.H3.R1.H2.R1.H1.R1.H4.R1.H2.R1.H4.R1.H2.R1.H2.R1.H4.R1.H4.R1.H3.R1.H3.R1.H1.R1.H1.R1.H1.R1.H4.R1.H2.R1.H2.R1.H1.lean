import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s36572 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 1153022669743390742) (lf 155653)) (node (lf 56628540203047) (lf 112157031759900) (lf 1044943972181082182) (lf 56628540203047)) (node (lf 4899528773) (lf 963883576800755790) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 1044959922616074328) (lf 1958091) (lf 1958091))) (node (node (lf 1646745) (lf 3539307) (lf 140752253567002) (lf 1646745)) (node (lf 97318390292621) (lf 8855464070661142249516) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523156041) (lf 1022401787203895308) (lf 44535523156041) (lf 44535523156041)) (node (lf 974965) (lf 7010555458514021908492) (lf 974965) (lf 974965))) (node (node (lf 792721505079378060) (lf 11677319175) (lf 990888686185218086) (lf 792721505079378060)) (node (lf 8855234388183685070992) (lf 1135019264605519926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1549304248486510616) (lf 138003474464790) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1040507) (lf 7305739393590442262542) (lf 1040507) (lf 1040507))) (node (node (lf 18143888236557) (lf 1026932871938015237) (lf 891813887597920312) (lf 18143888236557)) (node (lf 9224227824150620029098) (lf 131955086458956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 1022420481317765168) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 7010555462912068419604) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3342663) (lf 82469680971798) (lf 1204359)) (node (lf 3825541157) (lf 1117010363385823260) (lf 140751984640088) (lf 3825541157)) (node (lf 1044953874296258756) (lf 9372062995410194464846) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8389501005) (lf 5682263784414951669772) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7969822190140798730272) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 112161863598126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 140754333827084) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 855760901323079692) (lf 2056403) (lf 2056403))) (node (node (lf 10182728842672787832836) (lf 8926314550) (lf 990896382766727206) (lf 10182728842672787832836)) (node (lf 12685041829) (lf 1135026961187029046) (lf 12685041829) (lf 12685041829)) (node (lf 16711884953) (lf 138003474497562) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609606910140) (lf 1153029266276384782) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10805764239) (lf 1117010364258517078) (lf 855787289602146364) (lf 10805764239)) (node (lf 34638576148527) (lf 136353804124246) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798886) (lf 1022435875017654328) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195163) (lf 7969849205141493235732) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1613957) (lf 3490135) (lf 7969714100451206758426) (lf 1613957)) (node (lf 1400875) (lf 1144046255204073500) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9298276023513268551766) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 6936651388628737638412) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828891648401540) (lf 3473791) (lf 8560172043696106668064) (lf 918828891648401540)) (node (lf 97318524510375) (lf 9298086850338686091310) (lf 97318524510375) (lf 97318524510375)) (node (lf 120960776290500) (lf 124804099981326) (lf 120960776290500) (lf 120960776290500)) (node (lf 8523800631) (lf 5903624714399380570126) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910037) (lf 13691314252) (lf 7010609521500759752752) (lf 1677910037)) (node (lf 31339772698647) (lf 139650460008506) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020317460381850) (lf 138003474546720) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153061709118554302) (lf 1153003977911222292) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 158331889221648) (lf 138547391594598) (lf 120958896291900) (lf 158331889221648)) (node (lf 14161600707) (lf 16912449638) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642281) (lf 140754334220348) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 140752253517844) (lf 3326245) (lf 3326245)))) (node (node (node (lf 598041) (lf 3514795) (lf 7969840201240773361690) (lf 598041)) (node (lf 12550758563) (lf 117659287601196) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 9372026978707803340900) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129856716849) (lf 6789122472035066576908) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140973581) (lf 94566925910060) (lf 7010555471708161441828) (lf 1140973581)) (node (lf 26941189365801) (lf 981886979388424246) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441748119) (lf 124809334915092) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956300009) (lf 8560009904213916385294) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14563877013) (lf 16107044869) (lf 120958090985520) (lf 14563877013)) (node (lf 34638710399003) (lf 9371909862027747311674) (lf 34638710399003) (lf 34638710399003)) (node (lf 17248788697) (lf 140752723410980) (lf 17248788697) (lf 17248788697)) (node (lf 3416479) (lf 7010483405318030360596) (lf 3416479) (lf 3416479))) (node (node (lf 10773096719422698307588) (lf 918836583665713180) (lf 120959030509630) (lf 10773096719422698307588)) (node (lf 56630151028807) (lf 9150548943038434689100) (lf 56630151028807) (lf 56630151028807)) (node (lf 893003) (lf 124807857963078) (lf 893003) (lf 893003)) (node (lf 3211569) (lf 6936723451720333836310) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548871) (lf 3162431) (lf 7969840199041750106134) (lf 548871)) (node (lf 96218610196643) (lf 1144026463994478620) (lf 140752253927494) (lf 96218610196643)) (node (lf 5436416069) (lf 8855419053356566134862) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 127558584336488) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3441009) (lf 990882088712699936) (lf 1006739467)) (node (lf 103915728511141) (lf 11677384750) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434513) (lf 1022418279878557708) (lf 62127843434513) (lf 62127843434513)) (node (lf 974947) (lf 990893082486964236) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 981880385204600878) (lf 6936804525309719674918) (lf 1812127763)) (node (lf 1466419) (lf 1135020364117164086) (lf 1466419) (lf 1466419)) (node (lf 1777879) (lf 140754333909014) (lf 1777879) (lf 1777879)) (node (lf 2089211) (lf 8560117990604973473806) (lf 2089211) (lf 2089211))) (node (node (lf 33537051025421) (lf 1135019265209892940) (lf 140749837041720) (lf 33537051025421)) (node (lf 9224227823600260169882) (lf 117661569302606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 124806381568048) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326223) (lf 7969822183543728963604) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3490125) (lf 120956346155030) (lf 1597579)) (node (lf 7046897705) (lf 1080983764853276700) (lf 140753059414120) (lf 7046897705)) (node (lf 6107553867) (lf 9150566962934502342742) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 6493920523659648335884) (lf 16980517101) (lf 16980517101))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 846764696245076000) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 125356003328046) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1022405085873045518) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 990900779068473356) (lf 1728691) (lf 1728691))) (node (node (lf 10268876947) (lf 139647037456438) (lf 891803991053746214) (lf 10268876947)) (node (lf 12685090965) (lf 1144046255204073526) (lf 12685090965) (lf 12685090965)) (node (lf 52232909905947) (lf 140754333941786) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826438225983) (lf 140747018469390) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819062935) (lf 1026940570734198874) (lf 882808887366418492) (lf 12819062935)) (node (lf 1432213954964701238) (lf 14630568026) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 66527500755045) (lf 1044959920468590648) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490077) (lf 990899680093700116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3277145) (lf 6936714446720102334490) (lf 319495)) (node (lf 3020251147) (lf 783720900007936044) (lf 3020251147) (lf 3020251147)) (node (lf 12249124496039062568972) (lf 9298185953719744233562) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 6125012663782550487052) (lf 7449927759) (lf 7449927759))) (node (node (lf 9961593089371192508422) (lf 9060532229) (lf 8560181050895361425440) (lf 9961593089371192508422)) (node (lf 97318524477583) (lf 9150548926545760272430) (lf 97318524477583) (lf 97318524477583)) (node (lf 120960776175764) (lf 1022399588717477908) (lf 120960776175764) (lf 120960776175764)) (node (lf 17114800375) (lf 6124994650483552600078) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797333) (lf 14362001413) (lf 990896383437815856) (lf 2214797333)) (node (lf 93696104730989123407855638) (lf 9371864826031473524794) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853197) (lf 140754333990944) (lf 14832853197) (lf 14832853197)) (node (lf 17249067261) (lf 6789095454835348815892) (lf 17249067261) (lf 17249067261))) (node (node (lf 1319057) (lf 11543085084) (lf 140750105591868) (lf 1319057)) (node (lf 55530505150531) (lf 139654083887216) (lf 55530505150531) (lf 55530505150531)) (node (lf 132506789388457) (lf 138003474792510) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260711) (lf 6936669408524805292054) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187975) (lf 3457381) (lf 990896381961420826) (lf 1187975)) (node (lf 26941055131685) (lf 131952938975276) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232104501263) (lf 1135039055815114854) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 7969714092754625363980) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731789) (lf 11543830572) (lf 990895283120865316) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 13825065014) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 140752723279892) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 6936723447322287325198) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 16643981319) (lf 140749300285488) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 9298185936127558189114) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17181671640) (lf 1022421580158320678) (lf 17181671640) (lf 17181671640)) (node (lf 3383707) (lf 720657310548230164) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552483) (lf 14362001436) (lf 1153049060707205182) (lf 95119098552483)) (node (lf 98530627489893313900199942) (lf 1026932872072429644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 1044959921408114758) (lf 909355) (lf 909355)) (node (lf 3227955) (lf 990883187553255446) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 855766397941694486) (lf 286739)) (node (lf 95668787273862) (lf 113256543404060) (lf 118753564754000) (lf 95668787273862)) (node (lf 7047094345) (lf 8855464089352839921742) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 17181925470) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3359091) (lf 990883188224344096) (lf 10403029131)) (node (lf 130304812916909) (lf 981880382318624814) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396716465226540187664) (lf 1022425976460066828) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 811059) (lf 7969840193544191967244) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 1089590) (lf 1153022670817132582) (lf 14161191059)) (node (lf 1532083) (lf 117654589980726) (lf 1532083) (lf 1532083)) (node (lf 16711885015) (lf 1022418280818081818) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065756268) (lf 990895281644470286) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 33537050976269) (lf 1117005966346223694) (lf 120958627856440) (lf 33537050976269)) (node (lf 68723570860061) (lf 131955220676686) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108474179749) (lf 1044959919931719728) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 7010609506107596963860) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 140747555454998) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 125351171489820) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 9150611998930776129622) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 7231790286609372577804) (lf 15906676941) (lf 15906676941))) (node (node (lf 95117487743115) (lf 3441021) (lf 8560136014899087638560) (lf 95117487743115)) (node (lf 26941189316623) (lf 138550143057966) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352149) (lf 1022418280012775438) (lf 14564352149) (lf 14564352149)) (node (lf 8389566565) (lf 140746884251660) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256632912558071889926) (lf 918836587491065914) (lf 1153040263003439142) (lf 10256632912558071889926)) (node (lf 103366442500244) (lf 113262180548666) (lf 103366442500244) (lf 103366442500244)) (node (lf 12765696388194831515674) (lf 1022418281220735008) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544365527102) (lf 140752253468686) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 104464343318678) (lf 1135026961187028999) (lf 891816086621175868) (lf 104464343318678)) (node (lf 17114325167) (lf 139652607492186) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243881) (lf 1022424880169648188) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244321) (lf 1153030366190682132) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3440987) (lf 990888685379911706) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1135001672419295276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 9298239996915272777818) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 7010456379322219577356) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 229383) (lf 990910676015448096) (lf 9731956875)) (node (lf 131404458745999) (lf 9371927869829187059758) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232775720983) (lf 1022408384810631188) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 1153003977508569102) (lf 2039929) (lf 2039929))) (node (node (lf 5972959257) (lf 14630469637) (lf 990899681972748336) (lf 5972959257)) (node (lf 66524279136281) (lf 8855364999165921312826) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353229) (lf 1022420480512458788) (lf 16980353229) (lf 16980353229)) (node (lf 141304224751857) (lf 7969687075554907602964) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11208532131) (lf 1080959575597105180) (lf 990900782423916606) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 8043708269816829296716) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1117024664621449416) (lf 1022425980218163268) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457325) (lf 6493974572352735019030) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3424615) (lf 990900780007997466) (lf 1187973)) (node (lf 33538124849165) (lf 8855355984270085161004) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 1144052852273938534) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419347121) (lf 1153009474932572172) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5436088337) (lf 1026915281966759980) (lf 990899681167441956) (lf 5436088337)) (node (lf 97318524526737) (lf 835638) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108004270019068054) (lf 1022408384944848918) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136904835801273) (lf 747675609777618958) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10404369013426299748362) (lf 16912539772) (lf 1153024871048380472) (lf 10404369013426299748362)) (node (lf 105016045559979) (lf 9298276008120105762874) (lf 105016045559979) (lf 105016045559979)) (node (lf 17181638816) (lf 1022435873809694758) (lf 17181638816) (lf 17181638816)) (node (lf 3260681) (lf 7231862348601457147924) (lf 3260681) (lf 3260681))) (node (node (lf 15369281699) (lf 16107044892) (lf 1044942872669454404) (lf 15369281699)) (node (lf 118211393167559) (lf 9371972922318135263308) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133264657432618) (lf 15235514448) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3522871) (lf 1153018271696814102) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1153029266813255702) (lf 1204357)) (node (lf 3288670247) (lf 1144027563506122780) (lf 127558113624144) (lf 3288670247)) (node (lf 15638012103) (lf 1135020364117360718) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 6936615359831718608908) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 3506547) (lf 792721500716531744) (lf 11476787339)) (node (lf 130303739076749) (lf 7600896323561772761134) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586627) (lf 138003474382860) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 1153024868095590412) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 117656804573238) (lf 846767995719483430) (lf 12013756563)) (node (lf 12550824083) (lf 1144031961552699446) (lf 12550824083) (lf 12550824083)) (node (lf 1777865) (lf 1022425977399590938) (lf 1777865) (lf 1777865)) (node (lf 14020088513050675347516) (lf 855761999895183374) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020867438799912972) (lf 981902375437156438) (lf 7231979464182001549372) (lf 10478020867438799912972)) (node (lf 139100906021037) (lf 119861129461846) (lf 139100906021037) (lf 139100906021037)) (node (lf 1044961022799544484) (lf 1022421581366280248) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3211543) (lf 846758100114833428) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3342673) (lf 6789122479731647971354) (lf 565253)) (node (lf 12416589993) (lf 131948912361500) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 1117010363385954390) (lf 14698504387) (lf 14698504387)) (node (lf 15906480301) (lf 666609716973174796) (lf 15906480301) (lf 15906480301))) (node (node (lf 774698310208405636) (lf 3359103) (lf 990896382364074016) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 8855355985369596788782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832836805) (lf 1022425976594284558) (lf 14832836805) (lf 14832836805)) (node (lf 8121147479) (lf 1044956069225103372) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777044238822162438) (lf 1080966174076698682) (lf 1153049059096592422) (lf 10256777044238822162438)) (node (lf 31339772796967) (lf 12483084346) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020867820241098) (lf 1022425977802244128) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304358887615) (lf 6789077440436839301140) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1318945) (lf 1117018059967332359) (lf 140750105477180) (lf 1318945)) (node (lf 5570601027) (lf 138553766936676) (lf 5570601027) (lf 5570601027)) (node (lf 62129454227529) (lf 138003474776124) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195173) (lf 990910675210141716) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204817) (lf 3162463) (lf 1153022670011826202) (lf 204817)) (node (lf 11611234443) (lf 9150422824656682041388) (lf 11611234443) (lf 11611234443)) (node (lf 1062962225558880396) (lf 1117018059967348836) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718415) (lf 8559982881516640485388) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892706443) (lf 117656804573212) (lf 1153049058693939232) (lf 13892706443)) (node (lf 8781505959783715651726) (lf 9298276001523035996206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151174) (lf 1022424877485293588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164280) (lf 6125039686479826386958) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393367) (lf 15301927012) (lf 1153030368069730352) (lf 12416393367)) (node (lf 16711622825) (lf 8043744288718243676218) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451407) (lf 124809335046180) (lf 69825364451407) (lf 69825364451407)) (node (lf 1157564759124410608) (lf 6125039689778361270292) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 12013887651) (lf 119852807667740) (lf 104459913527358) (lf 12013887651)) (node (lf 15369576645) (lf 8043744298613848326220) (lf 15369576645) (lf 15369576645)) (node (lf 1117024664621220008) (lf 124807723860036) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3440943) (lf 990879889018322966) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1253521) (lf 3359083) (lf 990910675612794906) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 8043744281021662281772) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1071970524325265550) (lf 17181925475) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085498367919587504) (lf 6936723446222775697420) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456911) (lf 95666437537838) (lf 1153040262869221412) (lf 11879456911)) (node (lf 132503030833321) (lf 17046683702) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 1022425977131155478) (lf 1777753) (lf 1777753)) (node (lf 1121531562716496056) (lf 990888684574605326) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14698111115) (lf 17046757502) (lf 990899682509619256) (lf 14698111115)) (node (lf 103916399583387) (lf 117661435084876) (lf 103916399583387) (lf 103916399583387)) (node (lf 843875) (lf 1044959919260631078) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 6936723450620822208532) (lf 3244301) (lf 3244301))) (node (node (lf 15369347237) (lf 927853678659469340) (lf 140752253911108) (lf 15369347237)) (node (lf 963880284776317062) (lf 1144026463994691660) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941707) (lf 17181728848) (lf 1941707) (lf 1941707)) (node (lf 3277113) (lf 7969822184643240591382) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 7010609507207108591638) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1080976068271767580) (lf 140750776565830) (lf 88858040197222780681601030)) (node (lf 5436416071) (lf 8855401038958056620110) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 140752723837016) (lf 1958059) (lf 1958059))) (node (node (lf 1646761) (lf 3285391) (lf 140747823890458) (lf 1646761)) (node (lf 103915460059301) (lf 1080958476085936172) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434573) (lf 1022405085738827788) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 792710505600253964) (lf 958563) (lf 958563))) (node (node (lf 1204243) (lf 11678048302) (lf 792724800190939174) (lf 1204243)) (node (lf 1080961229026328720) (lf 1144026463994478646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691900403601495359512) (lf 124804636852246) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007707) (lf 828740402130911246) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477275) (lf 1026932874152804428) (lf 8560181064089500958776) (lf 33537319477275)) (node (lf 9224227824150620029082) (lf 136353133035596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 1022421580829409328) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 990888684977258516) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3375437) (lf 140747555340310) (lf 1335431)) (node (lf 7046766629) (lf 1135024762163740700) (lf 1153049062452035672) (lf 7046766629)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 5903624713299868942348) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 3449251) (lf 990893083829141536) (lf 1155085)) (node (lf 8707709976289488486540) (lf 113261375242286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 1022398488803180558) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 8560145011103226118156) (lf 2056371) (lf 2056371))) (node (node (lf 10182728842672787832836) (lf 9060532278) (lf 855775194974240806) (lf 10182728842672787832836)) (node (lf 12685041813) (lf 1144034160575987766) (lf 12685041813) (lf 12685041813)) (node (lf 16711885001) (lf 124804905287706) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606779068) (lf 990900779202691086) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12819112087) (lf 1117010364392734806) (lf 8560145037491505184828) (lf 12819112087)) (node (lf 69823216705591) (lf 138552827412566) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563297027211302) (lf 124809335210040) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375389) (lf 990896381558767636) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3178841) (lf 990879889286758426) (lf 1105927)) (node (lf 3154485291) (lf 1144050653250650140) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 9372062999808240975958) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 990874390789013516) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3506559) (lf 1153029267484344352) (lf 1171471)) (node (lf 105015240155307) (lf 9371873826633658515502) (lf 105015240155307) (lf 105015240155307)) (node (lf 120960776290452) (lf 1044959917650018318) (lf 120960776290452) (lf 120960776290452)) (node (lf 7986798679) (lf 6936642382528994508814) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 13825064965) (lf 7969840213335401267248) (lf 2214797335)) (node (lf 34638307680279) (lf 7896125300132025040954) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810651) (lf 124805307940896) (lf 1810651) (lf 1810651)) (node (lf 1148555360443678910) (lf 5903651739295679725588) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 158331889188880) (lf 139647037456486) (lf 1044956072446328892) (lf 158331889188880)) (node (lf 14161633475) (lf 17046683750) (lf 14161633475) (lf 14161633475)) (node (lf 108807751488355205353373736) (lf 1022424880303865918) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162407) (lf 1044916484390502420) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3375461) (lf 990895282449776666) (lf 598057)) (node (lf 12550758539) (lf 119858310889516) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 9298276031209849946212) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722695761) (lf 6936696424625011425292) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214731791) (lf 837764097616855084) (lf 990888686051000356) (lf 2214731791)) (node (lf 62125695688749) (lf 1080966172666970166) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415303) (lf 138003474448404) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956299993) (lf 1153009475066789902) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12416458905) (lf 16107217008) (lf 1044956071641022512) (lf 12416458905)) (node (lf 33539064422427) (lf 8855419042361449857082) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832836769) (lf 1022413883576811558) (lf 14832836769) (lf 14832836769)) (node (lf 3482023) (lf 720657309608706068) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 981886979388424220) (lf 1044956072580546622) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 9371909871923351961676) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 1022435875957178438) (lf 892971) (lf 892971)) (node (lf 3244337) (lf 7231871356900223533078) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 990895282181341206) (lf 155659)) (node (lf 783718705347707014) (lf 963883575726948380) (lf 1044943972181196870) (lf 783718705347707014)) (node (lf 5973286981) (lf 9298140911126400680014) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 17181728988) (lf 2056363) (lf 2056363))) (node (node (lf 1812045835) (lf 3457393) (lf 6494001599448057430048) (lf 1812045835)) (node (lf 97318390243469) (lf 918829986595913774) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 1022420478901846028) (lf 62127843418185) (lf 62127843418185)) (node (lf 974931) (lf 1153022669072302092) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 1026916381478387758) (lf 828753596270444582) (lf 10134659219)) (node (lf 3959873587) (lf 1144027563506122806) (lf 3959873587) (lf 3959873587)) (node (lf 14564384969) (lf 1022405086678351898) (lf 14564384969) (lf 14564384969)) (node (lf 2056411) (lf 1153022669206519822) (lf 2056411) (lf 2056411))) (node (node (lf 18143888187405) (lf 963883579015348302) (lf 990910677626060856) (lf 18143888187405)) (node (lf 1548349) (lf 119860592590926) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 124809335144496) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 990893083023835156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3539277) (lf 1044956069896192022) (lf 1335443)) (node (lf 11342766245) (lf 1117012562409111580) (lf 140753058463838) (lf 11342766245)) (node (lf 13893214411) (lf 9298140915524447191126) (lf 13893214411) (lf 13893214411)) (node (lf 16175177933) (lf 6789068428839538032652) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 7969840204539308245024) (lf 81000833945388945089052676)) (node (lf 26941189349415) (lf 11677777966) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569923) (lf 1022407284896333838) (lf 14698569923) (lf 14698569923)) (node (lf 1126035161941164210) (lf 1153030365653811212) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1220755) (lf 12482723845) (lf 120957419782182) (lf 1220755)) (node (lf 12416491669) (lf 1135043453861691446) (lf 12416491669) (lf 12416491669)) (node (lf 12765696389844703002698) (lf 1022407286104293408) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529118) (lf 972855591146553358) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819062927) (lf 1080983766262743130) (lf 1153029269363392572) (lf 12819062927)) (node (lf 12819325103) (lf 131956025983066) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 140752723574840) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522845) (lf 8560172037099036901396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 581639) (lf 3342681) (lf 990882088310046746) (lf 581639)) (node (lf 3959808043) (lf 8855220876281263800364) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 1080983764853375066) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 6493947545257412608012) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 102263507337244) (lf 120957017128992) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 981880383124226094) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 1022401787740766228) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 7305586271203111387150) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410069) (lf 14362386518) (lf 855780692532379696) (lf 3825410069)) (node (lf 93696104730988573316399126) (lf 7896134307331279798330) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353243) (lf 1022408385884373028) (lf 16980353243) (lf 16980353243)) (node (lf 141304358969585) (lf 6936669407425293664276) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 2617548835) (lf 1080958476085461020) (lf 1153049060572987452) (lf 2617548835)) (node (lf 55530505183301) (lf 138555109113976) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899561) (lf 104460249186366) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309863) (lf 990876590483390486) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253511) (lf 3506533) (lf 1153025968546758682) (lf 1253511)) (node (lf 24741897609229) (lf 136350985551916) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 1144046255204073574) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 990879888347234316) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 918828890909671468) (lf 846766896207855652) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 14362001462) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116066455) (lf 140754333892628) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185305) (lf 7305658328797149446158) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50029725442067) (lf 16644104312) (lf 7010609525898806263864) (lf 50029725442067)) (node (lf 94905178115550791936065562) (lf 9371972912422530613306) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14765719712) (lf 1022424878693253158) (lf 14765719712) (lf 14765719712)) (node (lf 3178761) (lf 8560009907512451268628) (lf 3178761) (lf 3178761))) (node (node (lf 11342749859) (lf 14630469660) (lf 891820483728162884) (lf 11342749859)) (node (lf 98531217785703672605851654) (lf 8855464088253328293964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 140752723689542) (lf 811083) (lf 811083)) (node (lf 3408183) (lf 1153012774138593302) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 990896381692985366) (lf 548883)) (node (lf 95668720124038) (lf 1080977167783411740) (lf 1044953867785797712) (lf 95668720124038)) (node (lf 7047159881) (lf 9150611994532729618510) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 140753059471464) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 3391859) (lf 8560036935707285307424) (lf 11476770955)) (node (lf 130304007577741) (lf 1080959575597170734) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226405969936) (lf 124803965648908) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 679987) (lf 990895281510252556) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 112159112134710) (lf 7010609516003201613862) (lf 10403111059)) (node (lf 1466531) (lf 1080981565829988406) (lf 1466531) (lf 1466531)) (node (lf 14564384921) (lf 1022420479841370138) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347516) (lf 846754801579950094) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020867438799962132) (lf 1144027563506122757) (lf 140752253812792) (lf 10478020867438799962132)) (node (lf 68723570745373) (lf 136353267253326) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497435301) (lf 140752723509296) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293461) (lf 846758099175309332) (lf 3293461) (lf 3293461)))) (node (node (node (lf 106501) (lf 3244369) (lf 1153049058022850582) (lf 106501)) (node (lf 11879653541) (lf 1080989262411497500) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 9298185951520720978006) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 666609716033650700) (lf 15906676909) (lf 15906676909))) (node (node (lf 112709673787531) (lf 3473789) (lf 1153024869437767712) (lf 112709673787531)) (node (lf 34637904994319) (lf 139649654702126) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832787653) (lf 1022420479036063758) (lf 14832787653) (lf 14832787653)) (node (lf 2023543) (lf 990910674673270796) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 963872583764852794) (lf 120957419896870) (lf 10256777027746147745798)) (node (lf 101167016476820) (lf 117660227125306) (lf 101167016476820) (lf 101167016476820)) (node (lf 104576584825607806998102042) (lf 1022420480244023328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457101795695841518534718) (lf 140747018584078) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 104464343318670) (lf 125353386098788) (lf 1153030368875036732) (lf 104464343318670)) (node (lf 139650796044462) (lf 15301656676) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500755017) (lf 124807186874428) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277089) (lf 120956211822612) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3473755) (lf 1153018271965249562) (lf 1630343)) (node (lf 11745468587) (lf 1144008871808253996) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629901) (lf 9298276025712291807322) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114734831) (lf 693631313797922828) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745239183) (lf 1105948) (lf 120957017243680) (lf 11745239183)) (node (lf 7010555477762724118670) (lf 1080959575597563950) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426915254343) (lf 1022413882368851988) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 6936669404126758780942) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5973155865) (lf 14630821978) (lf 1153029268558086192) (lf 5973155865)) (node (lf 1405154423445192728) (lf 9150512904345811009594) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 16980353229) (lf 1022424878559035428) (lf 16980353229) (lf 16980353229)) (node (lf 17249050873) (lf 990876590349172756) (lf 17249050873) (lf 17249050873))) (node (node (lf 11476967587) (lf 102258474139676) (lf 891817186132803646) (lf 11476967587)) (node (lf 13758931139) (lf 8855365009061525962828) (lf 13758931139) (lf 13758931139)) (node (lf 1117024664621449384) (lf 124807723745348) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3522861) (lf 6789122477532624715798) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253509) (lf 3457383) (lf 120956614475802) (lf 1253509)) (node (lf 90671650296583557193433100) (lf 9150503889449974857772) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405532684431) (lf 9298276037806919712880) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314353) (lf 7231862344203410636812) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5436219409) (lf 94566926303276) (lf 891802891542118436) (lf 5436219409)) (node (lf 132503030849709) (lf 16107044918) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076770979996205891734) (lf 1022418280549646358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315186392) (lf 1153012773601722382) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12550627475) (lf 17046683653) (lf 855785089639366712) (lf 12550627475)) (node (lf 105016045559963) (lf 9372062984415078187066) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752254075040) (lf 120957419937830) (lf 140752254075040) (lf 140752254075040)) (node (lf 3293449) (lf 990882087907393556) (lf 3293449) (lf 3293449))) (node (node (lf 11611218085) (lf 16643981340) (lf 8560262135479863541828) (lf 11611218085)) (node (lf 118211393151171) (lf 1080976068271980620) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958125) (lf 15234482256) (lf 1958125) (lf 1958125)) (node (lf 3178809) (lf 6936804516513626652694) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 891795195900248086) (lf 1335429)) (node (lf 3825541159) (lf 981902372551442460) (lf 17181671504) (lf 3825541159)) (node (lf 14564270277) (lf 1144027563506319438) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 639588118269378572) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 3252619) (lf 990888685782564896) (lf 13624270987)) (node (lf 130304812884109) (lf 7896044228741662457902) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107586579) (lf 124803965763596) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 855760900383555596) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 119855693643830) (lf 1153024869840420902) (lf 14161240211)) (node (lf 12685090995) (lf 1026940568519524406) (lf 12685090995) (lf 12685090995)) (node (lf 2040025) (lf 124804905173018) (lf 2040025) (lf 2040025)) (node (lf 141304224653501) (lf 990896381156114446) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805797015) (lf 1026938371845161046) (lf 855787288662622268) (lf 10805797015)) (node (lf 16980091053) (lf 125358687682646) (lf 16980091053) (lf 16980091053)) (node (lf 1062975421309026468) (lf 1022424879901212728) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227927) (lf 8560136008302017871892) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155205) (lf 3359063) (lf 6936696432321592819738) (lf 1155205)) (node (lf 15637815465) (lf 136347495743516) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 1144031961552830550) (lf 14698504331) (lf 14698504331)) (node (lf 9298240007367613317292) (lf 8559955859918876213260) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918813498284261508) (lf 3383707) (lf 8560145022098342395936) (lf 918813498284261508)) (node (lf 91277957880799342247591950) (lf 7896134300734210031662) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14832836757) (lf 124804099866638) (lf 14832836757) (lf 14832836757)) (node (lf 8121147447) (lf 140752253452300) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429659287) (lf 1116994970222804999) (lf 990893084902883376) (lf 14429659287)) (node (lf 31339772796951) (lf 131953878499386) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126020867820241050) (lf 124805307826208) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153061709118619886) (lf 6936651393026784149524) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1297054836503805968) (lf 1135032459483644004) (lf 990910677894496316) (lf 1297054836503805968)) (node (lf 13356277955) (lf 139653278580836) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 124807186989116) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227941) (lf 1153040261795479572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335889) (lf 3211615) (lf 7010609509406131847194) (lf 335889)) (node (lf 11745452195) (lf 9371783753541599313964) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472097464460) (lf 1135032458745266276) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718383) (lf 1153006176397639692) (lf 17114718383) (lf 17114718383))) (node (node (lf 13892968591) (lf 119855693643804) (lf 7010510435711887654948) (lf 13892968591)) (node (lf 8781505959783715618958) (lf 9372080992216517935150) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151126) (lf 1022425976996937748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 6493974567954688507918) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563877015) (lf 835589) (lf 120958090870832) (lf 14563877015)) (node (lf 16711622809) (lf 8412679170193105797178) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418639) (lf 138003474579492) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195139) (lf 6493974571253223391252) (lf 3195139) (lf 3195139))) (node (node (lf 8338730055520019054755) (lf 136347495350300) (lf 140750239694910) (lf 8338730055520019054755)) (node (lf 15369609413) (lf 8412679180088710447180) (lf 15369609413) (lf 15369609413)) (node (lf 9150666052578913616040) (lf 1044959921273897028) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457327) (lf 8560009908611962896406) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1384593) (lf 3391851) (lf 1153040262198132762) (lf 1384593)) (node (lf 90673421238059478307602444) (lf 963864885103083564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130855776895118) (lf 1022395190134030348) (lf 130855776895118) (lf 130855776895118)) (node (lf 1153054011731837104) (lf 990883186882166796) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805715085) (lf 837765197128482862) (lf 120957285679140) (lf 10805715085)) (node (lf 132503030833297) (lf 927853678659469366) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882073) (lf 124804636737558) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058409375531192) (lf 792711606051405838) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14698373275) (lf 927853682350473292) (lf 891813886658396216) (lf 14698373275)) (node (lf 105015911276715) (lf 119860458373196) (lf 105015911276715) (lf 105015911276715)) (node (lf 811075) (lf 140752723427366) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 990883187419037716) (lf 3260685) (lf 3260685))) (node (node (lf 8412490009117514285188) (lf 963882476215304220) (lf 1153049061109858372) (lf 8412490009117514285188)) (node (lf 963883583378350214) (lf 9298276018015710412876) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1941675) (lf 17181925456) (lf 1941675) (lf 1941675)) (node (lf 3309881) (lf 990893083158052886) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 7231970436092025864214) (lf 90119)) (node (lf 88859811084653856798556166) (lf 1117004865827602460) (lf 972886377472131142) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 9150548944137946316878) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 140754334449752) (lf 1859787) (lf 1859787))) (node (node (lf 7379454317793767374980) (lf 3375473) (lf 1153049058291286042) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 9298276000423524368428) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523155985) (lf 1022407284762116108) (lf 44535523155985) (lf 44535523155985)) (node (lf 958547) (lf 990888684440387596) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 927837189810274350) (lf 8560081975002093977638) (lf 1543675923)) (node (lf 1080961229026295952) (lf 963883575726948406) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12691900403601495359512) (lf 1044959918186889238) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007675) (lf 990893082621181966) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 1080976069681348684) (lf 120958627741752) (lf 15944730714125)) (node (lf 9224227824150619963546) (lf 138552156323916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1022424879364341808) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 8560081965106489327636) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204363) (lf 3391821) (lf 990910675344359446) (lf 1204363)) (node (lf 3825606697) (lf 1144031961552699420) (lf 127558113624158) (lf 3825606697)) (node (lf 5302231115) (lf 8412697199984778100822) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 6051198665889813790732) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143932939) (lf 3473785) (lf 8560118000500578123808) (lf 42333143932939)) (node (lf 8707709974640019669132) (lf 117659421818926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 1022399588314824718) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 1153025967607234572) (lf 1859795) (lf 1859795))) (node (node (lf 1243006692703223812) (lf 131950321729590) (lf 1153025969352065062) (lf 1243006692703223812)) (node (lf 12013838485) (lf 1135032458745249846) (lf 12013838485) (lf 12013838485)) (node (lf 16711884953) (lf 1044959918455324698) (lf 16711884953) (lf 16711884953)) (node (lf 1139548160517701820) (lf 1153030365788028942) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12819112079) (lf 1135024762768031830) (lf 1153025970828460092) (lf 12819112079)) (node (lf 69823216705583) (lf 139652339056726) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 138003474743352) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 8560145015501272629268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 122887) (lf 3211609) (lf 8560009910810986151962) (lf 122887)) (node (lf 3020251171) (lf 1144052852273938460) (lf 3020251171) (lf 3020251171)) (node (lf 100344827885064449117683724) (lf 9372081014206750490710) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 1153003977374351372) (lf 7584210991) (lf 7584210991))) (node (node (lf 43433863553039) (lf 3539327) (lf 891800692518862880) (lf 43433863553039)) (node (lf 97318524510351) (lf 8043744282121173909550) (lf 97318524510351) (lf 97318524510351)) (node (lf 118761350267028) (lf 140752723230734) (lf 118761350267028) (lf 118761350267028)) (node (lf 7986798647) (lf 8559955861018387841038) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410071) (lf 13825515598) (lf 990895283926171696) (lf 3825410071)) (node (lf 34638307581975) (lf 9150503897146556252218) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 1044959918857977888) (lf 14832853197) (lf 14832853197)) (node (lf 141304359002361) (lf 6125012668180596998164) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1297054836503805968) (lf 1135043454465704056) (lf 140752253845564) (lf 1297054836503805968)) (node (lf 8338874188302428700867) (lf 136355548954736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803301) (lf 124807321092158) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211559) (lf 140747421237268) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014184452) (lf 3391845) (lf 8560136011600552755226) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 125355869110316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232238784527) (lf 9372063007504822370404) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129454063665) (lf 7010483400919983849484) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473615) (lf 11543085061) (lf 990893084097576996) (lf 3288473615)) (node (lf 62125695672337) (lf 1135009369000722486) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 124804502634516) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956299961) (lf 990882087504740366) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14563942553) (lf 16107233392) (lf 140752253747248) (lf 14563942553)) (node (lf 94905178124558541550665770) (lf 9371927876426256826426) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248788641) (lf 1022418281623388198) (lf 17248788641) (lf 17248788641)) (node (lf 3514795) (lf 7969714097152671875092) (lf 3514795) (lf 3514795))) (node (node (lf 10773348921001831055364) (lf 13690830876) (lf 140752253861950) (lf 10773348921001831055364)) (node (lf 56630151012419) (lf 981896875798642764) (lf 56630151012419) (lf 56630151012419)) (node (lf 909411) (lf 124809335324742) (lf 909411) (lf 909411)) (node (lf 3260721) (lf 7305658333195195957270) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 846759199626461206) (lf 286731)) (node (lf 783718705347707014) (lf 981897974504865820) (lf 140750776680518) (lf 783718705347707014)) (node (lf 7047028805) (lf 9371927887421373104206) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 127558583386206) (lf 1663147) (lf 1663147))) (node (node (lf 1812062219) (lf 3482023) (lf 6789149504627947126816) (lf 1812062219)) (node (lf 130304007577765) (lf 927837185984872494) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418129) (lf 1022421578413490188) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 7010609501709550452748) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 1080959577006932014) (lf 990893084231794726) (lf 10403094675)) (node (lf 3691405347) (lf 981902372551442486) (lf 3691405347) (lf 3691405347)) (node (lf 16711885015) (lf 1022408385213284378) (lf 16711885015) (lf 16711885015)) (node (lf 2056379) (lf 7010609502809062080526) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477269) (lf 1026933971449659397) (lf 972878680890736696) (lf 33537319477269)) (node (lf 33539064438813) (lf 125358150811726) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598382910851810972958756) (lf 138003474677808) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195157) (lf 8560117993903508357140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3440975) (lf 140752253534230) (lf 1597587)) (node (lf 11879653543) (lf 1135026961187029020) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 1026938369630568534) (lf 13758980291) (lf 13758980291)) (node (lf 16175177901) (lf 6936642381429482881036) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 990895282852429856) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 131953073193006) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698569875) (lf 1022408384407977998) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 120955674951692) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253525) (lf 12483338298) (lf 140748629082150) (lf 1253525)) (node (lf 12684927125) (lf 1144052852273938486) (lf 12684927125) (lf 12684927125)) (node (lf 12765696389844703002650) (lf 1022408385615937568) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902529086) (lf 1153040261392826382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819030159) (lf 1117012563281772634) (lf 7969885255928744820796) (lf 12819030159)) (node (lf 140200551866543) (lf 136354072559706) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642343) (lf 140754334187576) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178785) (lf 891794096388620308) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3359067) (lf 1153011674895384602) (lf 1171591)) (node (lf 3959775267) (lf 9150368781461153497132) (lf 3959775267) (lf 3959775267)) (node (lf 121509793849485) (lf 1117012562409209946) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 6789095450437302304780) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961593105863934074886) (lf 229381) (lf 1044923081460154400) (lf 9961593105863934074886)) (node (lf 105015105904783) (lf 8855419035764380090414) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106587207) (lf 1022405086275698708) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783959) (lf 990874390923231246) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893717) (lf 14362001415) (lf 8560145030894435418160) (lf 5972893717)) (node (lf 1515577) (lf 8043708259921224646714) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 1022413883442593828) (lf 1810637) (lf 1810637)) (node (lf 17249067257) (lf 7010456383720266088468) (lf 17249067257) (lf 17249067257))) (node (node (lf 2885984291) (lf 11677319196) (lf 1153029269497610302) (lf 2885984291)) (node (lf 11953832472922519257092) (lf 139654620758136) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136905372803273) (lf 1044959920871243838) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309867) (lf 8559982887014198624278) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1384583) (lf 3359079) (lf 990899680496353306) (lf 1384583)) (node (lf 26941055082509) (lf 138550008840236) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364581849158054887438) (lf 1135043453861691494) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419363561) (lf 720652912501719052) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5435957261) (lf 963864887183458348) (lf 1153024869706203172) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 14630469686) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1108004270019068102) (lf 1022401787874983958) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141303956185273) (lf 7969741115451901263886) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 50029725442059) (lf 16912449541) (lf 7969840217733447778360) (lf 50029725442059)) (node (lf 94905178124557991190806554) (lf 9298239979323086733370) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140752254075040) (lf 1022425978204897318) (lf 140752254075040) (lf 140752254075040)) (node (lf 3211529) (lf 1153009475469443092) (lf 3211529) (lf 3211529))) (node (node (lf 11611185315) (lf 15301640220) (lf 8560181070686570725444) (lf 11611185315)) (node (lf 98531217821735768226848774) (lf 9150611993433217990732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 140754334302278) (lf 811051) (lf 811051)) (node (lf 3424567) (lf 6789194535126662774806) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 1153025968278323222) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1117005965339246620) (lf 140751984590928) (lf 1384489)) (node (lf 13490512069) (lf 9371972923417646891086) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 5903597691702104670220) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 3424627) (lf 7010555469509138186272) (lf 13624254603)) (node (lf 103915460010125) (lf 1135002771930923054) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1022435872064864268) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 846753702068322316) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 113258757996598) (lf 7969840207837843128358) (lf 12013723795)) (node (lf 1466515) (lf 1117010363385823286) (lf 1466515) (lf 1466515)) (node (lf 136903762043081) (lf 1022421579353014298) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711436586065756220) (lf 1153024868229808142) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10478020867438799962124) (lf 1144027563506122759) (lf 1044936275599802424) (lf 10478020867438799962124)) (node (lf 12685107373) (lf 138552290541646) (lf 12685107373) (lf 12685107373)) (node (lf 1062977070778040516) (lf 140754334122032) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3326229) (lf 7969840197942238478356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 172037) (lf 3260753) (lf 6125039693076896153626) (lf 172037)) (node (lf 12416524453) (lf 1117018059967332380) (lf 12416524453) (lf 12416524453)) (node (lf 14698537163) (lf 9371972927815693402198) (lf 14698537163) (lf 14698537163)) (node (lf 16980484301) (lf 7969660049559096819724) (lf 16980484301) (lf 16980484301))) (node (node (lf 112711552835723) (lf 3506557) (lf 855771895499833376) (lf 112711552835723)) (node (lf 25841409253391) (lf 7600977388355065577518) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832787605) (lf 1022421578547707918) (lf 14832787605) (lf 14832787605)) (node (lf 8523817079) (lf 1153040261258608652) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546404981246148614) (lf 1026922976333217797) (lf 140752253665318) (lf 84023517546404981246148614)) (node (lf 103366039732372) (lf 119859250413626) (lf 103366039732372) (lf 103366039732372)) (node (lf 121510733373595) (lf 1022421579755667488) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304358953199) (lf 1153049057485979662) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 104464343285902) (lf 1117018059967332357) (lf 120958896177212) (lf 104464343285902)) (node (lf 1597507) (lf 131956697071716) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 1022435875286089788) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326241) (lf 1044916484390387732) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204807) (lf 3490139) (lf 990893083426488346) (lf 204807)) (node (lf 11611234467) (lf 102266124582956) (lf 11611234467) (lf 11611234467)) (node (lf 1062970472097464516) (lf 9372063002007264231514) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194319) (lf 7969687071156861091852) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 112155286536199) (lf 1044956070567280672) (lf 13892722831)) (node (lf 8781505959783715651750) (lf 1135002771931316270) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 1022418280415428628) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 990876589946519566) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893333) (lf 15301640197) (lf 891809489551409200) (lf 10268893333)) (node (lf 11511308765289750265880) (lf 9298086856935755857978) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232909938767) (lf 124805576261668) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249050865) (lf 8559982885914686996500) (lf 17249050865) (lf 17249050865))) (node (node (lf 11476983971) (lf 442396) (lf 1153030369009254462) (lf 11476983971)) (node (lf 15369543875) (lf 9150512914241415659596) (lf 15369543875) (lf 15369543875)) (node (lf 1080992018976014504) (lf 1022435875822960708) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3359023) (lf 6936696430122569564182) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1384581) (lf 3539303) (lf 1044919782925271066) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 9298077842039919706156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130855776895174) (lf 9372081028500401651824) (lf 130855776895174) (lf 130855776895174)) (node (lf 1153054011731837160) (lf 990882087370522636) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956877) (lf 1080958476085460999) (lf 120957285564452) (lf 9731956877)) (node (lf 132503030849705) (lf 16643981366) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108004270018969750) (lf 1022420479572934678) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153058410315186360) (lf 6936768483318561112078) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698111123) (lf 17046741118) (lf 990896383974686776) (lf 14698111123)) (node (lf 103916399648939) (lf 9372080998813587701818) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859683) (lf 124809335062566) (lf 1859683) (lf 1859683)) (node (lf 3326217) (lf 8560027921910960783380) (lf 3326217) (lf 3326217))) (node (node (lf 125905692598437) (lf 16912449564) (lf 1153040265016705092) (lf 125905692598437)) (node (lf 7896134315035445444742) (lf 1117004865827815500) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 127558583386192) (lf 1941731) (lf 1941731)) (node (lf 3211577) (lf 7305739397988488773654) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 8560181045397803286550) (lf 1597573)) (node (lf 7046766631) (lf 1026938369496236060) (lf 17180639312) (lf 7046766631)) (node (lf 15638012101) (lf 9298239990318203011150) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 990869992742436876) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 3375481) (lf 8560081971703559094304) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 8855274920576303972398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761491) (lf 1044959917515800588) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 7969849200743446724620) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 119855827861558) (lf 7231979452087373643814) (lf 7748434236364146507923)) (node (lf 12416606373) (lf 119853613269046) (lf 12416606373) (lf 12416606373)) (node (lf 1777817) (lf 1022435873004388378) (lf 1777817) (lf 1777817)) (node (lf 141304224522429) (lf 855762000834707470) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805797007) (lf 117656804704342) (lf 7969849227131725791292) (lf 10805797007)) (node (lf 138551150198956) (lf 14362132566) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273252903) (lf 1022425979412856888) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277079) (lf 1153024868632461332) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3424599) (lf 7010483408616565243930) (lf 1220741)) (node (lf 15637881001) (lf 1117024657037197340) (lf 15637881001) (lf 15637881001)) (node (lf 8043708269824413548682) (lf 9150666042126304673878) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 1153002877862707212) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 882793493264105504) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 927837187595681838) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564237461) (lf 1022435872199081998) (lf 14564237461) (lf 14564237461)) (node (lf 8523800679) (lf 140746884366348) (lf 8523800679) (lf 8523800679))) (node (node (lf 14429642899) (lf 13690830853) (lf 8560118009296671146032) (lf 14429642899)) (node (lf 34638441930791) (lf 136351925076026) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020867820175514) (lf 1022435873407041568) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445881521099734106302) (lf 990874391325884436) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1297054836503805968) (lf 136347495743493) (lf 972880879913992252) (lf 1297054836503805968)) (node (lf 13624713411) (lf 16107044966) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 1044959920737026108) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260709) (lf 120956211937300) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598033) (lf 3318163) (lf 7231970438291049119770) (lf 598033)) (node (lf 12550791339) (lf 112161729380396) (lf 12550791339) (lf 12550791339)) (node (lf 1062970472097415308) (lf 1144039658134224996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040714415) (lf 6125039685380314759180) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 136347495137287) (lf 990883188492779556) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 12482723894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038389123694614) (lf 124804502519828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543862660726840) (lf 6936696425724523053070) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805780629) (lf 1089638) (lf 140749300170800) (lf 10805780629)) (node (lf 136351858360472) (lf 8855401027962940342330) (lf 136351858360472) (lf 136351858360472)) (node (lf 1576312102422495310) (lf 124805576376356) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3227907) (lf 6789122476433113088020) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 138546787041308) (lf 990910678028714046) (lf 1351717)) (node (lf 8412634141899923931268) (lf 963882477289128012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 140752723673156) (lf 909421) (lf 909421)) (node (lf 3522863) (lf 990882088041611286) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646737) (lf 3441003) (lf 120956614590490) (lf 1646737)) (node (lf 97318390292645) (lf 981879283612598316) (lf 97318390292645) (lf 97318390292645)) (node (lf 130855776862350) (lf 1022398488668962828) (lf 130855776862350) (lf 130855776862350)) (node (lf 1153054011731804336) (lf 1153012773467504652) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 11879456909) (lf 11677319173) (lf 140752253648932) (lf 11879456909)) (node (lf 797232803100295312) (lf 963882476215304246) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1549304248486510664) (lf 1022435872735952918) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2056315) (lf 8560081961807954444302) (lf 2056315) (lf 2056315))) (node (node (lf 981886983751221386) (lf 963882479369502796) (lf 7969885253729721565240) (lf 981886983751221386)) (node (lf 105015911276699) (lf 125358016593996) (lf 105015911276699) (lf 105015911276699)) (node (lf 811043) (lf 140754334040102) (lf 811043) (lf 811043)) (node (lf 3326221) (lf 1153012774004375572) (lf 3326221) (lf 3326221))) (node (node (lf 1368103) (lf 981896874993221660) (lf 120959567265862) (lf 1368103)) (node (lf 963883583311200390) (lf 9372081008709192351820) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1958115) (lf 124809335472216) (lf 1958115) (lf 1958115)) (node (lf 3359035) (lf 828744801116946454) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 7305757412386998288406) (lf 155655)) (node (lf 88859811120682653817520134) (lf 1135019264605519900) (lf 120959567380550) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 9298122896727891165262) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 15235514462) (lf 1859755) (lf 1859755))) (node (node (lf 1138699) (lf 3408241) (lf 6493992592248802672672) (lf 1138699)) (node (lf 103915460059277) (lf 9372062976718496792620) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434569) (lf 1022408384273760268) (lf 62127843434569) (lf 62127843434569)) (node (lf 958515) (lf 1153018271025725452) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 963865986695086126) (lf 1153018272770555942) (lf 1812111379)) (node (lf 1080961228892078224) (lf 1117005965339246646) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1549304248486395928) (lf 140752723296278) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2072827) (lf 828740403070435342) (lf 2072827) (lf 2072827))) (node (node (lf 33537051025429) (lf 1117004866700378188) (lf 101161378644024) (lf 33537051025429)) (node (lf 9224218816401005428890) (lf 139651667968076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 1022425978875985968) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293455) (lf 1153018271562596372) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335435) (lf 3457357) (lf 1153040261929697302) (lf 1335435)) (node (lf 7046832169) (lf 119853613269020) (lf 17181671518) (lf 7046832169)) (node (lf 6107537483) (lf 8855419057754612645974) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 6124985642184786214924) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217805837) (lf 3187075) (lf 7010609512704666730528) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 119858445107246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 1022401787338113038) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 8560172032700990390284) (lf 1859763) (lf 1859763))) (node (node (lf 1243008891927830532) (lf 136347495350279) (lf 990899681301659686) (lf 1243008891927830532)) (node (lf 12685090981) (lf 1135039055815114806) (lf 12685090981) (lf 12685090981)) (node (lf 1794139) (lf 140752723329050) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 120955809169422) (lf 2089087) (lf 2089087))) (node (node (lf 10403111055) (lf 1144031962157006934) (lf 990899682778054716) (lf 10403111055)) (node (lf 69823216672815) (lf 125358956118106) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243941) (lf 124806918553656) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473693) (lf 1153025968144105492) (lf 3473693) (lf 3473693)))) (node (node (node (lf 188423) (lf 3227993) (lf 1153009475872096282) (lf 188423)) (node (lf 3959791659) (lf 95669054717996) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 8855464095949909688410) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 5903651734897633214476) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961448974183116652550) (lf 125353386082309) (lf 990900780410650656) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 8855401021365870575662) (lf 105015240155303) (lf 105015240155303)) (node (lf 120960373522580) (lf 140754333843470) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986667575) (lf 1153002877996924942) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893719) (lf 13825531982) (lf 1153024870511509552) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 9298077849736501100602) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353243) (lf 140752723378208) (lf 16980353243) (lf 16980353243)) (node (lf 141304359002353) (lf 6493947549655459119124) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1319065) (lf 1144050653250650119) (lf 1044938474623057980) (lf 1319065)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (node (lf 132506789388489) (lf 124809335259198) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227943) (lf 1153049057888632852) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1106053) (lf 3424613) (lf 1153024869035114522) (lf 1106053)) (node (lf 1417261) (lf 11543560236) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 9372081021903331885156) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510992464) (lf 720652911562194956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957263) (lf 11543814188) (lf 7010609514903689986084) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 13690830902) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415255) (lf 1044959918052671508) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456473) (lf 1153011674090078222) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14564139161) (lf 16643981317) (lf 1044931877553291312) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 9150611983537613340730) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248755873) (lf 1022420480646676518) (lf 17248755873) (lf 17248755873)) (node (lf 3547567) (lf 990879888884105236) (lf 3547567) (lf 3547567))) (node (node (lf 10773348923201055662084) (lf 13825064988) (lf 140750239809598) (lf 10773348923201055662084)) (node (lf 56630687948871) (lf 8855419052257054507084) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 124807858077766) (lf 909387) (lf 909387)) (node (lf 3309873) (lf 747680006884605974) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 1153024868766679062) (lf 548875)) (node (lf 92370185240710) (lf 1026933971449659420) (lf 1153049061244076102) (lf 92370185240710)) (node (lf 5973352521) (lf 1026933971584057422) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 17181728862) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9597722763) (lf 3539313) (lf 6936723457217891975200) (lf 9597722763)) (node (lf 103915728511117) (lf 963865983540707374) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396576851988690042896) (lf 1022424876948422668) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811091) (lf 846753701128798220) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 102263507337270) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 11289668611578869858322) (lf 1026938369496236086) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14564384969) (lf 1022413882771505178) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 7969840194643703595022) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477261) (lf 113258758193230) (lf 1153040264211398712) (lf 33537319477261)) (node (lf 68723570860077) (lf 13825261646) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076771388835266596) (lf 124806381682736) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227925) (lf 1153022669609173012) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3457359) (lf 1044917583902130198) (lf 1597603)) (node (lf 12416524455) (lf 1144034160575987740) (lf 12416524455) (lf 12416524455)) (node (lf 14698520779) (lf 8855464093750886432854) (lf 14698520779) (lf 14698520779)) (node (lf 16980484325) (lf 7010429357724455305228) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000834017453136398098436) (lf 3416479) (lf 846764697184600096) (lf 81000834017453136398098436)) (node (lf 34637904994343) (lf 136351119769646) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564352197) (lf 1022413881966198798) (lf 14564352197) (lf 14564352197)) (node (lf 8121131109) (lf 1044912086343876620) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 12483354682) (lf 990910676418101286) (lf 1237015)) (node (lf 103366442500260) (lf 112162668904506) (lf 103366442500260) (lf 103366442500260)) (node (lf 12765696389844702937114) (lf 1022413883174158368) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902398014) (lf 120955809284110) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 87971266216078) (lf 1135026961791287386) (lf 990900782289698876) (lf 87971266216078)) (node (lf 17114325179) (lf 138553095848026) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243913) (lf 1022421581634715708) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211553) (lf 8560181044298291658772) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3391835) (lf 990883187821690906) (lf 1237127)) (node (lf 3959775243) (lf 11543167020) (lf 3959775243) (lf 3959775243)) (node (lf 121509793800333) (lf 1144034160576086106) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 6936669403027247153164) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961593105863866925062) (lf 1089564) (lf 140748226428960) (lf 9961593105863866925062)) (node (lf 105015105872015) (lf 9298140893534214635566) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775721031) (lf 1022407285298987028) (lf 52232775721031) (lf 52232775721031)) (node (lf 139654621749462) (lf 675618015739559950) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 3825475609) (lf 14362402902) (lf 1153025970023153712) (lf 3825475609)) (node (lf 66524279136297) (lf 8412643141396086767674) (lf 66524279136297) (lf 66524279136297)) (node (lf 2072797) (lf 1022418281489170468) (lf 2072797) (lf 2072797)) (node (lf 17249067249) (lf 693635711844433940) (lf 17249067249) (lf 17249067249))) (node (node (lf 3422855203) (lf 927837185984806940) (lf 891817185193279550) (lf 3422855203)) (node (lf 11953940559313576148996) (lf 139654889193596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803241) (lf 140754334236734) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375405) (lf 1153006177068728342) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646727) (lf 3408231) (lf 1153029267081691162) (lf 1646727)) (node (lf 33538393350157) (lf 139649520484396) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644899552838074382) (lf 1144050653250650214) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419363505) (lf 8560009903114404757516) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 981879285692973100) (lf 990896382632509476) (lf 3288604689)) (node (lf 97318524526761) (lf 15301640246) (lf 97318524526761) (lf 97318524526761)) (node (lf 972895731106496662) (lf 1022405086409916438) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956054201) (lf 990883187016384526) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 50031738724379) (lf 16912523388) (lf 990895284463042616) (lf 50031738724379)) (node (lf 105016045559987) (lf 9372026955618059157562) (lf 105016045559987) (lf 105016045559987)) (node (lf 17181671584) (lf 124805710479398) (lf 17181671584) (lf 17181671584)) (node (lf 3227913) (lf 6789140490831622602772) (lf 3227913) (lf 3227913))) (node (node (lf 125905692565667) (lf 835612) (lf 972885277557784644) (lf 125905692565667)) (node (lf 118210990497987) (lf 9298185946023162839116) (lf 118210990497987) (lf 118210990497987)) (node (lf 614443) (lf 124809065988176) (lf 614443) (lf 614443)) (node (lf 3473719) (lf 990888685111476246) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 990899680227917846) (lf 1138821)) (node (lf 2751782949) (lf 1135020364117164060) (lf 14764720208) (lf 2751782949)) (node (lf 14564270279) (lf 1117005965339443278) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 6493893502061884063756) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 3473779) (lf 7231916398394055458848) (lf 10403045515)) (node (lf 130304812884133) (lf 102266258800686) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107619411) (lf 124809334849548) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 8560136003903971360780) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 117656670355510) (lf 990895283255083046) (lf 14161207443)) (node (lf 12550824099) (lf 1135024762163740726) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043033) (lf 1022424877887946778) (lf 136903762043033) (lf 136903762043033)) (node (lf 1711436586065690684) (lf 7305766415188206534670) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10478020865789331144716) (lf 1144027564110495822) (lf 140749837156408) (lf 10478020865789331144716)) (node (lf 16980091067) (lf 139651802185806) (lf 16980091067) (lf 16980091067)) (node (lf 1062977070778040484) (lf 1022420481854636088) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3162391) (lf 990895282047123476) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3293521) (lf 6493974574551758274586) (lf 303109)) (node (lf 15637749925) (lf 1135032458745249820) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 1080981565830119510) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 990873291277369356) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552868493) (lf 3539325) (lf 7969849211738563002400) (lf 112711552868493)) (node (lf 34637770711055) (lf 918829988340924462) (lf 34637770711055) (lf 34637770711055)) (node (lf 14161584277) (lf 1022424877082640398) (lf 14161584277) (lf 14161584277)) (node (lf 8121147495) (lf 120955675066380) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044238889312262) (lf 1026922978548154426) (lf 140748629196838) (lf 10256777044238889312262)) (node (lf 103366442385556) (lf 125356808634426) (lf 103366442385556) (lf 103366442385556)) (node (lf 120410684874907) (lf 1022424878290599968) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304358953151) (lf 5903633724897170210836) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 104463940632718) (lf 1117018060839911524) (lf 103360401899580) (lf 104463940632718)) (node (lf 4765294659) (lf 136354743648356) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 124809335242812) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 140747421122580) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598023) (lf 3539291) (lf 8560117997202043240474) (lf 598023)) (node (lf 12550774955) (lf 7896044227642150830124) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 9372081016405773746266) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 990876589812301836) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 113258757996572) (lf 140752253616160) (lf 11745222795)) (node (lf 8781442908838841073806) (lf 9298239972726016966702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 1022420479438716948) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 1153006176531857422) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805780631) (lf 15301910628) (lf 8560181059691454447664) (lf 10805780631)) (node (lf 1405189058262794264) (lf 9371873833230728282170) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825364451415) (lf 1022435873675477028) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249018097) (lf 1153006176934510612) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013854883) (lf 117653515976732) (lf 120959030394942) (lf 12013854883)) (node (lf 13758963909) (lf 9371873843126332932172) (lf 13758963909) (lf 13758963909)) (node (lf 1117020815994978472) (lf 124809335308356) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3408175) (lf 720658409120333846) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1646725) (lf 3309929) (lf 140747823775770) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 9298086849239174463532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813011087502) (lf 9372081032898448162936) (lf 113813011087502) (lf 113813011087502)) (node (lf 9445818464107210014896) (lf 6494001588452941152268) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805715087) (lf 95661135872005) (lf 140748494864420) (lf 10805715087)) (node (lf 132503030849681) (lf 16912449590) (lf 132503030849681) (lf 132503030849681)) (node (lf 1108003719927611542) (lf 1022424877619511318) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315055288) (lf 792711605111881742) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12550627467) (lf 17046683655) (lf 1153025970560024632) (lf 12550627467)) (node (lf 103916399648923) (lf 113263388508236) (lf 103916399648923) (lf 103916399648923)) (node (lf 827491) (lf 138003474595878) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 1153011674492731412) (lf 3195149) (lf 3195149))) (node (node (lf 15369314469) (lf 17046683676) (lf 120959433162820) (lf 15369314469)) (node (lf 927851487757353094) (lf 1135019264605732940) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056429) (lf 17180680272) (lf 2056429) (lf 2056429)) (node (lf 3227961) (lf 828744800177422358) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 120956346040342) (lf 1138823)) (node (lf 3288670245) (lf 1080981565829988380) (lf 140753058463824) (lf 3288670245)) (node (lf 15638143177) (lf 9298276019115222040654) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 1152999579327774732) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 3408249) (lf 1153018272367902752) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 9371783754641110941742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794259) (lf 140752723214348) (lf 1794259) (lf 1794259)) (node (lf 2056419) (lf 990896381021896716) (lf 2056419) (lf 2056419))) (node (node (lf 1220629) (lf 125353251864630) (lf 855775194034716710) (lf 1220629)) (node (lf 12416606357) (lf 1080983764853276726) (lf 12416606357) (lf 12416606357)) (node (lf 16711885001) (lf 124809334964250) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606910172) (lf 1153025967741452302) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12819112091) (lf 1080981567239487574) (lf 990896384243122236) (lf 12819112091)) (node (lf 1564735) (lf 131955757547606) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 124806918438968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293463) (lf 855765298430066708) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3473751) (lf 720660608143589402) (lf 1351813)) (node (lf 8560118009301034123428) (lf 1135039055815114780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 9298239994716249522262) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 6124994649384040972300) (lf 7584211047) (lf 7584211047))) (node (node (lf 918828891447050372) (lf 3441023) (lf 990899680899006496) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 9150512897748741242926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832672917) (lf 124809334865934) (lf 14832672917) (lf 14832672917)) (node (lf 8523800663) (lf 1153049057351761932) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 13691297868) (lf 1153022671488221232) (lf 963853893275631750)) (node (lf 34638441930775) (lf 138550948364346) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224362949183415074970) (lf 124809335013408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153061709118619838) (lf 8559964871516177481748) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 158331889221656) (lf 136347495743495) (lf 1153040264479834172) (lf 158331889221656)) (node (lf 13624729795) (lf 16643981414) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642313) (lf 140752723607612) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 1044956069761974292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335897) (lf 3342687) (lf 846761397710192666) (lf 335897)) (node (lf 11745452171) (lf 113261241024556) (lf 11745452171) (lf 11745452171)) (node (lf 1695823) (lf 9298240002412830916708) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 6493974566855176880140) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 783720902088310828) (lf 8560036937906308562980) (lf 1187857)) (node (lf 1450033) (lf 927843783054671926) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 1022435872601735188) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496542763149099064) (lf 720654011073822734) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416393365) (lf 1106022) (lf 1153040263674527792) (lf 12416393365)) (node (lf 1531963) (lf 9150548933142830039098) (lf 1531963) (lf 1531963)) (node (lf 1576329145188270158) (lf 1044959919126413348) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3293443) (lf 6936696429023057936404) (lf 3293443) (lf 3293443))) (node (node (lf 55528357437477) (lf 12482723868) (lf 1153040264614051902) (lf 55528357437477)) (node (lf 1630279) (lf 8855401037858544992332) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 140754334285892) (lf 893027) (lf 893027)) (node (lf 3178801) (lf 1153011674626949142) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384601) (lf 3457387) (lf 1044956070164627482) (lf 1384601)) (node (lf 103915728511147) (lf 8855419034664868462636) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071970524325265550) (lf 1022399588180606988) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153054011597586608) (lf 6936768482219049484300) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 11879587985) (lf 11678031918) (lf 6789194543922755797030) (lf 11879587985)) (node (lf 1080961229026328744) (lf 981896874993221686) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1549287205854838808) (lf 124809334931478) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1024123) (lf 1153018271159943182) (lf 1024123) (lf 1024123))) (node (node (lf 18143888236565) (lf 981896877879017548) (lf 990900782021263416) (lf 18143888236565)) (node (lf 105015911211163) (lf 13691043916) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 1022418282294476848) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 6789194534027151147028) (lf 3162383) (lf 3162383))) (node (node (lf 56628540153895) (lf 1026932871938015260) (lf 108857960038470) (lf 56628540153895)) (node (lf 1646665) (lf 8412679181188222074958) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 124809066037336) (lf 2056431) (lf 2056431)) (node (lf 3391803) (lf 8560117995003019984918) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p36572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28de3858c490e1a2da451b816f1a521c2c624870d16d228dc0b7870918ce0e2c37e86a10d2e2c949c381a910aa4e1461948558d7e155c24b852d10aa218440288c306d217a43995387964a373a9c2c51109e12c963868b690e12319c1d18b24a707156460353819772188c532537f8d3e1a5c2e286f5064e165a9bec2f326f7195c16c537986d2201c2995377894a0f041fa5375843e07829b9c3c1077613029b8c319062e4c0298cc7090cb64c62403c807101a215a9b7c70507464cc29b6c70b0a961c7a965c707259520f6451883ca45f127c917487b8c82155c35f887aa4fb1c140b7927ca6d7203440353698fde4d9e4468872a5a717c49698802a59f1c141d192ce8e5b22e43fe868d8e021cb43468364a6cb49bc455536387ce37aa96cc57925b14d861388e80a6bf1af4323872aa6bb0f9c2cf535b88561152982c41d010948de217849f0a9214fa91ac70d246a0e1c91b831706324c129acc7b326af4afc03252358e1a1834130826324691fde44d87f6a6ab08dc2ec5353883e02123fdc85d0ff5136e24b84daa6a3142499e534f8e1a0eb43a0534d8c5619d297dc64125f51da63b4872aa6971904395487f90fe17c29a4c6530e754d1e366873aa6071c34354831706324c0c2a052d1895600c2456c70d0a761aa41c447618ec222b2427c4830cd51da638188b9117a1da43b088ab109e4b442f08716a5d71c0c213862125d54d1612e860ea6871c3412e83ad0cb61d0c34e8388a68310ac99fc0db08f54ce61ed8454a5f71c0c997933925f54cf624e84f0a6771c3412e83ad0cb60e0434e8742a673213439587690d0222ac38853379176213297dc7030a5e14b42f392fa8e631c0439853358c9a1cc2999c6530e814cc6360872ea65f1bfc45c88bd0ed21d84455884f265d4b0603292c106ad4cbe297852d0bc21a14388532d8942128c018532b8e1a0ebc3a144f581aa0bf2181c23b05f90bfe181807b05fd13be27a869b09dd4ca632787010d820e9c39653278caa183a992c437086600c2991c7010e224c863b1931f8e021af4323872ca63b15e42d1531b88564bb298cc3ad0e794c5e118822b0b2d4c562c1820c90f7490439548798ed221e42f847d78be20ae443d88af0fad4c4e38c93118be222ac45d88788ecb1d9442a530f8a3a0212986c6212617156438093090e2222ac3b4884d1172496a984c5590852193438086810d0a1cac935852aa60f22bc427530588764c0e21c8030a60310c42168030a4d749ac42743c38d56027c1e1811b00610e661cc8637053d4bfe2d385a0a5fb4b7c45f52fb8d161caa97cc5810b0600c297bc6bf0ab61caa413c88d104d4bd630c8483084a029c22352f38cd24bc645688af110d4bbe91c8884a5db18e495052eb917a1d8442788b90ed222ac38886850a554ba632092e78e021cb2972c57f0c5e165a971c0db04ba0eac16c52e184ba0b623eec57f0c664a823b1d2c71171119e2bc87ff10061d843b187d710de21fc15f85a308ce17c23b3c7670fb94b7e4518870a5bb092c15c52db84860b8c15c523fa47e17c296cc3e70b454b5e439888d107d4b0e39992c305714b562f8885325a7223443f5267a4ce1cca968c7030a561a1438a52cf86160d92966c24b06160db2395c7010e554b2e2a7871e904722e445d8822a5932134963c8bb11554b1644687daa5871f6c44688c0a5831fe495fc8830ee14af61dd83f6817300ec14780b8a57705240838121037e4ae63c692b791521eba95ac4a50a75044607481ba821f044408786aaa5670c441c052b18cae030405c862b012a097c30752af8d3a1aa427652ad8826103c86652ab807a057c04252a988324a72953c1d103f54306116822b053d42f685e90c108124332952cd39080634ea85ec411081a42f2951c41508a94a8638682570c1d4a76028929ca10f089c1119086a53f08941a9528da51a0b9a94ec20f005e0fe294dc0530832021294cd0d90cca433a94bc28f060d4a5614a928ea5274a3c05d8639053d4a46376867306ba02042ec528f807602e2946c7e10f7322a43dc528780a24a1a945c22b00a2074410742c7858e4a12944c051045e4a1e107801b01094a16028822d042120664538818a5071bfc93f852f06ce213434392818ed222ac38c527f8dfe1ff440287690eca22ac42a852d0a5e1a142f08718a4fb0dac3498530a4f7095c152829f070e024493cc0fd017549de93b871911561da43fe889106ca17b434a52778bbe178c34a8365112a228c4005275893e150c92bc70b24ad49ce92685ef08911456365851509d949c60ba8179006149be45d87fca4db1c0418586c106da4944396526b8ec222f2919d2330a8149a61ce91a4a49b18949265267a4a20da2932c3110669498e0d882cb035d49862bf8594a4bf1e6c44d8782a4bb077416f8274a4b71c0432684290e561a2c29552598e16129492bc4350a7149163859244a4ab07e4929c57f07b6166a928c8bd249f22bc3ff524d814e09e2925c41d0bb14926380884d109e1da43b088ab117a1c442ee872aa48f1dfc4538830a48b10d42528540a4871c0432782430e5a49062f888bd247f22bc43d523d8d5a1884389523b86160daa91cc8bb117148de29f86a9070d48d629f9233895612b40185231877e0ff2917c54b0a7148b631f8643181d174e03c807f060d17462e880830ba5) (ReplayFast.packedGroup 6 0x4fa05ec03b0179030601d80c08b2f15fc2cb45998afe16621eec04107b90e06386838087071c341c143858e1a0e121c3c70d070d166e2bf859a8e4b1c1c39247218e0e1c8238fc7070e3d4efe37f93bea46f1c2c91b45958c4e16529c8c62d27214c560289314a7a703cc201884682430194090878d0ed94f465e38ab105c629b29e7c3f90b020f0435553cd8c0e098c13086ab094f129c2548030a797181c30280a125f14f26016802508794f1e32385a0a78b1a6437953c3809a014416b53c18b8a1bca9dfc7030e02315a9dec05309dd4eee17d91a2a44b3c7c1589124a1f7489487d858723ed4ee6365850d0ded2b56327864715a94ede24e84c4a76b10dc06c80a0a6ff05fc0c58e568a2f145c27953198a4a15c2940c65523b310ac23d511d893e1aaa86dcbc107ce2e8a7accfbd03163ada6a4cf1d23b2118c8e948b98caa4dfa3fec6ff0ff921ce91c88628fff15e432586c50ffd2136358824b0fdf0e943f747ff840216823f7c64f0e5b1bfc3964713807a01043f745378d62186c105c6ff0e25019e4b786ff0082165437e820b2722255c473861b0d622444033892d048e0e3c29b871912ea1ff496747198d92352229bc30b2722239c1c78247008216544ab86b10c361bfc1cf928080cf01042ca89570d62186c32b86ff00e601c4033801d00ea01dc12e87ff06224ecc4ba838b0e3222ac45d884d07560e240b4817b12a646644a586cb0a6e1a9494382dd034e036c1fb84f68a6f183c0b486ab10e614dc4a948738c1e1aac21184950a611ffe36493188fa322343e847ef8a3613223edc03b008211722d1c1851a15082e4b780410b2a00f4033801b007e01d437e8f590e4e168c4ab88ff125a15dc327824b074a082c48883b30d820c2c4ae8201223a436c2c385a110de21cc457888d0ffe1fbc967834707160d3419b45a39eb21bfc020859500e201d44ab88ff0aee186c358864f276624441c583950d820e9c17e88e712ba090c1008719116622ac44688bb0fb621cc45c82bf0b46168439984690b4a251432a8676a76700f401f9264a06f40dc7ad81851cbd40d632a847c8e2b1bfc38a4f5992ea1b249a44e5da06a39740c28f58a58f3db47388185208d468e32a867aa333125c2ab852c8e5b1c4c963872ca17742ec8d1482f911a20ba85dc587233140ee2ab872a9d473e94751818b2175398e7278e63030a40ea727c17f0316393a940c3650ffb4a043fe53218dfe4c8438944df89be1aaa9d4c70504960e841b25391807600fc179825305414e26301867aa70f4b1440148959146125444a47d591761f52702c2171af137b69d480649bbf0b1416583889b5b195433a4d498ca61cf2438c5110de516562bf8594905b21c4451882c8b2b17142ca46fd9a921bf26bec50d09d9352601e80410d423422434c88d10d1342628d84c48193011406449598c8e167a494c7090e1a0b2c1d9476f91361dbc0324919907206f440587b4908f12443bfc95900c91bf6494869727124e1c2e785ff0cf61bf448c93b10cbe352442386f10efe35f263cc06518f20782675c6b10c3615dc199833103ba0e2c2c587131943219c45188b08eff36b40a78dfb01e203f407c8ca1198e022402280c90efe229c3d681c2908f37ec34b93b11a9203c43688e05081e054424888331136211c28349298d2e4e249c385cf0bfe19ec37e89192762197c368845f1bf6352407893b30dee381420781511bbe0fec4948ded01f2012c04292ab02b233ac9c88d089bbf37ec702840f08be1a8434b84cb0a0a211c44d88330926377c49484f301f249e60ac80849bbf10fc1fb92bd0052377c220927919414ece6fd93b30a2e021407c8cc708ca38429d9cdfb08be0fec6f684611c214ec69c9891d0ded4e4608284d50a0a04cc96bc8430f2f229c3cb4d7d8a4a0212491d36710a524760b19390923317fc2d285770c120134029847912321bc448e89291245224e45788930d2924a66fd8ded08c6331a491c6a1009e014c34b84f31316381426a8dec923b013c68449198c1201342ff805308f2013c38587090d2e1bdc48c8d09123a0d046d6491d80a235f248cc4f91252247449189150c8e15642888919092e0f9c96b53af80ca1dbc44d87e305d54eb60de9383a7061e6a9d5c8450f1b22a43c653a9a72a1db29d3c7b103894ade08281328eef4adc3bb53a5a71e2f3a9d1c8bf0fdb228c3f653a19146225644a8694a73f1e0c9cec89b108d4e6e3d69399914e1dfa9c1c89b0f61302e60593831855302e2ab855b18154e3e9c78b3ea72f4d9c40152d78d86136496b859ea72b22a43bb539382ca4e4607f8084a71f0e8c57b46fd8bfe1bf42e28674a71317fc9bfc5cd0ce91bf637e8dc126fe1c3459b537f97720e444f646fd8dfa1a5c95fc51b0ded148629086f698f31ee43b647eba49e1faa37ec5ff0dfa19ea51bc065257e212237ed37f270e4e2463c8a3707161bf29c6c065092625664ac876ea703211c4acc89b10651bf637885cd047a169437e895917664e3445d88ab0e2e4e041ad82fb01094e363848bbb0d7a191c3858ba70d421a5c43688b90b3e4d7c1ef855709da2e6a9c5c14d0ee301943b888831092141a9c4cdfb0c12010401d84591bbe32842208982a70f17fc33a4d29809a0b72624c0450066022407080c703ca30ce3c187bb91361eea592c1670109)) (q (ReplayFast.packedGroup 6 0x1cbaa4ac39102de49faa49d3cd070d51ae39f87410d3a51aaa48c5a50ffd523e364873ea91b023c018548b8c461c42569c64f15a521560b78854a7f318849fc548986220e1aa43c1f90b2d52163118a70a9074bf43ff54818d8a08043ff9369a6d20d1aa3fc5790d8a4e82a3ec311070551ee997872ea5231944948547984c60e125e9c429084e2f4aa3bc68f10ed4d669ac81baa8eb1dbc3c1547387761312403c8070a5d51c630682a2a8df0c2c1b3527fa4fe0d9aa36c22f042151ae3018380a8d301f41ee43c38e721cdc1e192a0a8cf127c96d54658a12518e24e84c2a8c34b24297545f82c60d72a2ec3d30981516e1888330a8b31b343a1545783f25156319859aa8a70e5c3925451848e0da2a27c3110d55513635a86ad2875512e45e87610e21512630d94478d621c42a22c2572565510e130826326595106049928ea87f07b414f543d82c6021296dc42f25b54db691785f926d950ee924852b0bc2179c38887630e5550e64068832a86f48e429585e70e5550d64348588a867127c26054318ec6082aa17c63b0c1d50b61dd83f4a857082c9b28366a853186c9855427893a1302a12d3070a55508e1e6881700c95086317871ea83f105c20c86f2a83b1abc2c4541b8a9a1152a0cc8bb282f1b5ca0ac83b1139504e12e82dca8230d34197540f8c5e4982a06c6f5083e1bdaa05c761113d502611a835ca59b109496654078a9a15a2a02c23d0ba9500e35785a90db1500626c883d10a14ffe3f3876ca7fb09741c053fb83f20cba93ed27d24554fe6964820aa7ef1d6c3c053f5826a4fce3cb875ea7e315341ed93ef893a142426053ed88564ce6318854d26714fae3189338a7d310ac23a53e78d921cea9f2c5a90b114f8e24f8538a7c3196c9a353df8cb61d029eec6210e214f6e31883db24c14f6631792caa7af1ab49e9c62126624b2438853c7a6ca0da29bcc82f10a54dd632c9346a6bb18d42a9871ea663125c989c4270a554b6e2a28538a59b1bfc125839126254b0e11d85d4a57710a429542ed8eda1f9c17652b7894a14e2958c24b06d94a5e11d85d8a527196439d5291848621da23bc60108ed49f68cb86d5244149ee1dd83f8a4ef48fc43744678ca2119a936c04b27a533ae37f8ceaa4b71c149bc487b8e0221ea91dc701258548ce386927aa3331bfc93b511d884e49f242ac70510a9393e0bf92ba9bbf00ec95849598e1648ca48ec03b252522ee361935c915f08e494848a98ab2496a453c3a324d9228e2bc93c691431c2c88e489b8e1a377a44cc18d1c9d225e02392b6912315e44ac488d84722472445c7012331145e3658516910700dc9ba48818c8a4b6a43fc3a1259921f6380933090db03f494b43698e0a0da22c4c5770b11167e2bc859e83c700dc0f141e5806e07920f0c03703c10f3601c83cc879f00e41e740ad806602b2054c033015102ae01980aa815f00cc0574135808e04d2099c047026504e60238138826f011c09b4131808e04c2092c0350249031e02280c68197011406540cf808a033a066c045019908160248204840f012410342038092080a093c035024d0f4601c83d083cf00dc0f34123806a048a432c70524750fae02583ea87d3012c1f443ed80960fb2397c7010e5d16862bc85a08f4b22bc3d24825915e2092430c8af10c91dd645d8774907722ec4364835917620ea409c88310251f2644187c88f7b220c3de477b91061dea3f2c8830fc91e164418784903f220c41a481d9106207a187c89b061d1d7644d875c9023226c40847c791361f1a3cdc89b0f351e3e44d878e901b226c40e47f1901a1fc23e9c80d0fa51eae40687aa90832184420482990c220a23d4c8610f5121de446887e90cf2234445485f9146228242ec8a310cd202e405885e902f202c40b484b9016212a41cc80b10712086405882084a32174128485990ba21da3f3c85d0fcd1f2e42e87ca8f7f21743df475b91521d6a407c8a9101d1e8645487a09013229c42c47e9914e20223e1c8a70f851a5644c86948f9b225c34a477591221a522f8c8810be11dce43e85f0861f1fa418742518f9a0942032c77500c91db63b980648ed71db4032475f8ed6019200ac75f00291d763ae80148eb71d6c00a5267874a193c380816f0496499a97fc63f0af24bfa99ac70126690d96382836486db1c141b643678e0a0d9a1b5c70506d51c4637f87108e2f1bfc38b523d8dfe48f2399c7010e6514be381852e8a671c0c299452b8e0614aa296c7030a5914c638185308b1715dc2c5458d8aee16322c7c5770b1d4eee31693ba8e331c2438c53d58c56468a3edc62b0fb51bf638386fca6ef014c9bb537d84a64df2999c70926654d263849348a69f196c9a753478e124d1a05cc0fd01714c5e2bf9316a57b014c95e439984ae0e62971c65d25c54bde32692f6a56b1c2c95a52b38e1a4aca953c22b254d4aa611892a8841b0144106420f80a2083a109c05104250fe602983f887fb014c1fe43f780a60fda1fac05307e90fee02983faa463014c918473f8e121cfa39ec7090e791d0638487408e771c2439d47438e121d0a108c051042107ee01f81fa8a7b1c2c29e453b8e1614ea1c4c70d0711150638585408a731c2c29c453f8e1614fa917c70b245d1c8e3838722817f00ec05f40bb807602ea0edc58303b50f162c083c481bb013406e413f809e) (q (ReplayFast.packedGroup 6 0x42c0aa813f09d20c7c9dc55c781060204ae355cf8462175a4dcc6d50b0e26e2ae6c00900aa015c27f83cf1027204c42455cb827e572601683f8ab8f0124779804b1e4a331c662820f0056075c09f84e989d213ac35549698daa25a2ae2c7af0f1a048aae1c7b103854a76040807f25395706117820eab7f042cadec155027d56ee07e928eab730c5c1308380ab6f166c11b9260ab6b18e415255578d5e555a372c6e50d5556ce027804d036d56c60bd93032b6125664ac8386ab6305ec4ac8388a6071aa498149598c1a09841318958ab5f1b0497355ad8c3616a4ab855ab898a113c26155a98c520e5c39055a7893a1aaaad2c5332b471d9446192f6a7f34fe4998467fa8621caa33ec67f0be619f2ad0c5791175567e9648530ab3b1c4496492baab37196499555998e22502ea0586d6a833190c2bc85ad2831565e41d88aaab2b22cc4338666a607150421d9302ab271294276503b8d7e40eaac8c5b70dad563e2a98724ab1b0f1c2c4558ba6d623149735589913e1b5aa0ac6d7282a167aac3d2e70bd20d92ac2c6d910be2222289c1c70a2615c2ac1c653268d560643c87ceaaff07242b8557d8eaa4d72abdc3e725ee156c460882f08d555e62d282df0cd155de1ed8594aaeb16949ed55738e924b2aaaec23d06b94bbe32086b50b6e4bbc97352558c724952a23c615288e5572ab8c8c1117e55be434941190be162c36c81dd28215576aae956b07222a5aab6c69d065d55ae30a8716aa9f553c460555d8c2a5574ab4c38b0e2d559e1ed86310b360cb42635565865a1322ab1c49f02f614eaaaec6150e2e1c441c986812ab9558634e8386aabb291c30a864104ae4acc1cf92e71182219caae85a50cd20b7c554955f83f218cc14f555daaba07e4554555daa722aa2430c861110d24a649488beaab716dc2c59559913e1b62aabc5b70b11227e430889ea86b50d44525555a4724b9aaa9c4bf066d223e3e9888eaaa30a9c15181ed04b200c2aa7c8670cd155361c889ccaa9705ec91b5549886a4f8aaa3c3db098d521e3199486a5df4bbc33355458ffe08043f8c8750fe20d2aaa1c13f2a83045c08a86aaaa7f10ac32e94a2aa7b004c005846301920fa4410c8210f111176a9b875e88af0414092445388ba17e422b444d88a61134307491981e22464247553b862e09841c34023847a008aa9cc6330b2d4e9e07893a6aa6f1e5c0985535806603b43af53538bf6183422d40238046006c0b39352aa67041c0bf8122aa63189c2eb447d8ac219ea23bc47708f954be3b687e705d11df61e688170ef952ee03f94baaa5b04c40088202aa5710641fd55298cb24762a93c65b07621d02a92c5f30c02116aa51c6392945548e2d38c38aa431bc42ec54fd8c2a53f2a8fc4070edd54760418304aa3717e4306829eaa3318dc3925517895e1aaaa8ac11901220ddc0be47cda6ce1f32a89c1190d5554460828122aa1f08ac106550d8b22176aa85c123001602a2a84c4e5027d541e08381850245541604880baaa07022406480ab272a1e02065c08901951a36382950310ee200c460868caa071a243489501a5ce53fe9288364a9fb4bcc38854fb846a07eaa7cc1090f061e6c099530580824c12a7ad35700ca1e74410813500260fa218ec655085611ec18e870d0e12533e06d83b2a543155c933492990be1b6218ec655085611ec315831d0c1e11d44948679083208f402994cf254203d494d92ab02c653d4a7c544d8aae5132a7cc09901ea4a3c12a94f7a65a1312a7ac44f0ad553ce2ee92e6a67b1dd444e52a18a9a116a494c655085611ec23a831d0c5608e407c94f312524cf495049298caa24a2a79c655085611ec18e823929a64bb4165874b076553c607280e321313dc604680c89db703c40738eda86ff00d401c80371ee10c7621586550afe0c74376823d0bae106423a431d8d321a7c2c1862b0856533c32a86792502013407c82cb01b206b423a94e5063a0dfaa77c65508f521662078df4906f216441b54ed82be0cd26b8cde31ae21674700492992524762a75c76d10b2170aa74ccfb09a237caa73c08101060d72a68c07b29a10c7631586550e961cdc18e933d0cf10c76a6d8053047a10642eb93cf063a166aa72c4a709e1538e35e931f25fa2242a70c69d0d5213c2a6fc11d0061534603c835c857b092c15e533d847210ac384873708f6534c99e94db08b20a0430794d129bb02041ae54db882a49ea99ec23900a610aca6783f1010a056499e54d990be22fa950c60f05860ecc95082fca9af072c0f054d5851607eaa69c2cb01f20bf2a67c041007611621bfc23900a610ac1d9870d299e534430792ed06f60dc41bf82fd279e01c4a4954d18b021a941fc847b035a13c2a67c23900a601dc03e841505fa11649508257072a0c4405a828b25f20cd40868386a99b0e4ca65c6230e2d0e1612b8384a993029c0cc54c781f60302a62c78d0f31530e0ee924ca983193c39954bf872e0c4439085fb070d52f635687148ef71dec3c854bb80f20c12a5cc25d071152de2138448a96b4f341c054b38c421c5aa58c603071152be35a9496a477193c91d54ad8bde0db2a55c6b7274152a62f1836aa94f094c15154a584a60b62a51c2530c1d52163109484a9431b2428d86f2a93f196c1d68742a93b07e419a549b885219442375499a64a183aa4bc7110ec6) (ReplayFast.packedGroup 6 0x11eab73c51109dd52ee11c94bb06b95b96232848ead23054c3b748118c5a19e21e6c1532d21002601c88110ede00241e656e381fa5ae2b70c0e101121194b3196dfa48e123ab6ec6030c1a11fab6dc5f30c060a7a3f2c7e50f655b660ec8264adaf027c04e860eadab0c4c01856d3805e07eaa87c1d12a1d5b4632a842b0c56183a3f5c30b06961fac1b2481390260f323a5c74b2691513e386944ead9f196c1d8873cad9b0c4c18a9324ad97109422156c9a5e219aab63c69b0ded497e31492ca85b73dc4084925e85a70b6c30182d2ad8b18bc39256c3a5665b062fd8724ad7f22f4927946ead675acc22a56bda5f20eec35583170061163e45988690b1d277636089dcad7703ecb5cc091251d5ade315823b260a1152b5ac6ad0cfd484605a82590141481612588a69e573cac908846324095ace31c928f08a55ac634d8538ad5f067c29e551182825442b56d35710921412a89c6270b2d0d561aa87fb0261046e08d95129cff038473f56ab8ba2494e3189252ad1b0edcb4656a98396080ab53c03908124d5a3bbc77701555a9620b8084ad470234b2f5675830200cc07881432ce95a4636a8506a9ef10fc247477d81165a42153c4410efa5a4214ec4cb2bc1008614e85fb054d00660128021003200aca7b525fa4be04c2b50c20d0cae1762409c81309fd5a7e0b3835cad3b4e0c0e1569b88320fe2b4cc44f01755a5e07d80baad2b4ae40dd569381f64a3ab48c0ed088202aab47c6cd2ca95a3620183e8a75b050c9d681328ff71fec3cf550381c211042329502ad17022407080c88e331d2c38c56898f5e0712b43c113027d5a0e0479682ad0b1024220818b13fa24642aa89faad0703d405d5681846e4a6ab3fc48f106620c44089399079a003c064567d821604fab3dc49f0a7559e632c8740aa3f012ca8f401f803200840424017802e007c042567788061184247550ba72a542ab3ac04726b159ce1de83dcace3224c437931cacdf012c1db9422acdb08f42eb5533829254cab35c11b093e05f2b34c093012a183ab33c035038a1ebc3d8878d0ede001c09156658b220f72b31c4650191598615b80c6acbf118c064565d8562031a090c0350241596e0448441015959662a78722acaf03d4947481b807603ec042480f88020edc1f483cd101e206ab2ac6590e85594e356820aaca30e6ca8c564f8c4e36b2b26c47108e6183ab15c107024509ee10d962a84e709cc2f1827aaa1b1074a86476d8eda592e3fd8352a757053409193ab09fd59261fd83fd00fa00a406e41e5842e072c0f25647847a08d42cb5645893a14342625643903a4d5c00183e8ac8303bcae742c581320b1406e55c5ab8a06f2b1fc2c9041a009c06e563d8072102c9ab4e21811a031a44cc8991c42060c7165623ac46063c0c18c80ac770a7c15280fd017558e6668859d19b558de26a8d04ac6b025c97c53a3ac124e8ab19c04d00d20b74182563181c632eab17c6651a7558b635283c7098958ae19e8352ac5316b45d956158b4e2fd2b08d6111bb610246fa4e05ac2a38146af56278ce61742b12c1510292337ab11cd130302322a960c18f193a323c64a8c7b082608a496056219b2e063c644561f807e00ec15252c180721b5402280e325811fe69ab86d50ff20d5ab0ecd9703063442b0dc0e92a47022c0544c3d81e6039465d45538aa60f72618c57f187a548c618561987621d0ab0bc6d5178953762bf823d29ba175aa76d4ed06b95856111821d1a95584e01c80371aa55846208840d1ba531e60e58c7899af335c0c681831995335e66b817f1a25583e07480f11925542e3c6950aabff57fc645818b19ad57fe0c695feac1b18dc1cd960b8a9e1c92b04c01f00d202eab03c32b053d581611c835cac0701240228cacac03023c06e50c1a182083aaffc18f18f93646aff8d91043235e2affc227043a358aafec79d026557ee69b817f1a2d57b6074808b2bd957e643b880306d557de51a8e12987319946c54c2d8afe30b461c85b7186d4bbe30992eeabeb169c5e255f3826657c696b84fe9473169c5df4a318b5a16dc5184a35947228d2af7d399018d57b605487778eee06f2af5c637259557a66d186d51bf9579e35284c0abcb161c69b4a399472578e2d689eeabc3050c09955df8096011c67c55dd8d4a130a6d5ce131c061b546d555db883e175a51cc57f146728e42d48a32abb3035423d53e18b06083a51ec2f9047a19da51dc03d27c128d62bf8817946a28f42d38a3a87a3019440b83d0abaf22f4aead24f06cd574e2bf806f00da1752ae8cc9703163382ae7c76f2b854ffe9ff82e6a83f1a64a0f55cb82f205d497c55c785e60ecaa84cde71bfe135468154a985e619da936c46324d94f8608693a381224be294ec57f146f020403f85d4938f22cc455886724de52a433349bf8c821ad4973493b8832573a02ac04700aa3b42493ca3709fd1e562f985fb05b1140e40e884883af18cc930405782b6542202ac0491de6012c792812f198e331402a805709ca13a4796830903ae0c441078213046208bc9f08f351e161b54493893b138e26fc36083a306964e8c98f405780923bcc0258f25253a571c02595cb1e490156ae380491de6012c792800700aa331c66286d12ba23b1c09287951096015c95495cb02b2056c37d405780963c9402a8057099613942818f2caba3)))) (q (q (ReplayFast.packedGroup 6 0x5ceabf9c6550cf15fc632792e6afdf190430a9430aaab555445557eda4d64aea15fc0c3057d5fae0da81b1012e03729a2c65726895fa604480e101595c5632b9714afcf106427757e5845a0bf2bf1c57908525e72bf0c7090cb64d12befc6cd0e7d547603e951caeeb0ebc0bd9774afbb0de430757db8d9a4caa9a0c65326815f662158458a7e74fcc0995797adae5e5a723c1911c8d5f5e3669618afab010401f859aafa71b3427656198cb6586285bc06900613e860bf97ac9d3b3a7485b818b1f415f462bc8649085221daa55c57929554976313867924ba165abe7c6050d555f3620996acaf0f5e1c1b557cbadaa1aaabe4c1512bd95f1e2f6869106c911b6241846caf8b0c441c457c3830a39aabe0c411091d5efe188973aaf7b0eacb9e57bb8d3a1be2bdcc42510ed4b36310865125995ede3288876af6b11842cf57b38c1a0a823e4c2030f921e72634c63f18d122061008880af6307742cb57af8c7e16b435b85a0a7374e6c0de4777811603a40c08776af5b041cae257ab8b5a1adc36c57a9ab42463433457a78c8619a2968c57925a15e9624196caaf4710ec21c96d5006207b419757a18c3e1622bcfd30108a95e763248878af3714c42f78368af33190cbca488f812205f2335c88f0cd55e5e08d817caf2b120c3334861aaae218433357938a6217ac9d057918ba65812968c6c3274105e62d2948682eb48dc96d817902ea4b42b91c3132e454e9e3b793a6ae470954b91578f8bf21834152578d807e00ec010578b8c2e184c5f757898856116abc3c69110ed5e16053862504ed5e0e03f807905f95e067cb8e93031642b2bbfc62510ed5df611c82fcaef706448565779877a10f2bbbc25706220e541c35445872a5112639c4290a65213e321884e98d316b43344c5f98e6317c2d48c6898db16dc63657758712180c30687432ee71a6c2a044518896114430754b9875a52e2bb8c6cb09e15dbe82a90a303023a22aadc6132ab55db60c6818f1c755dae2138530aed359a405d5767ac76024415257658c2616dcaab88610cd15d8e215933eaec303f4060575f8be6180422a575d8c6a4d6ab60d6c1070d5d6e3228668aeb30eacb98575780ca20e42475755a1363e0c0bf90509f173e2c82a81851d115d4e3008540aea34a9c16a82dd2e9f08cc420518d907622128abcefd08d2455a8bec23b060d3fe68c68ff909ae45f2ba6c5ad18b95d2e04f809108b522b6027804d036914f60bd88ad0c1a14f2ba4d5b70bb24982ba3d28f01f615aaba2c45308b601049805743a62e165c925859aae8318cc14485970b36107494b573f86ba0ccab38c2dd108303e418346958d8e15e41f396710d2a0d1442084dcae7b036c0d9533f8cba4cfab9dc25d07560e22b9cc42b0c564a04b2b845a8be3109c2f8887726d6214c88e5425a076125c2ab942511795cde04880beae6b18b433d543f84aa50fab99c5a5069a1b62b98c25d25655cbe06a847692b305ec4ac572d8cae0bcc3168677053e16940ee9728ae5717a497357298c361ac42c55727885e14f2b8fc2f32e3d12b629d853d095a10ec01844ab895610e429c5461884e5184a245725a9da0cbab91c1ed03b55c86315842f25b61a94307571fae360774b8ec58b10231694408571b8c5a095c14f57198b6e24a44df55f98496192c38295f8aa9f190430989bf0b6e553a9b4c20126d25c5e2d487feae2b094c316860eae27129496d558185c6090cac08276ab0b56143345711804e0954b1d5431a8624b9ab87c6c504024da4b86c5a70ffd59c62bc9670accf0524b3354f5808e53d2a49c70d292552d638694b4a4831c04920544b8c2a512a409c40b1025592e110964aab8b0524ae2566f880259ba1aac14506a958ce0369632ac87012cb2154198d8650629e6c70d27994f3e02993ceab171b04ac556e5881e5b929d6c10927595ad635a96b4acbb0234b2e55ed830257b2a9ec0e72a7955ee326957aaa8b1b14aa24e4f806a393ab80c30b2e0156be32095ae8a03056c28043cd88260f32b15c14b2c555a8e07396a2acbf039cb2f566381ce598ab50c2312d41596e073965aa74700ec9d1563f81f258fa51ec62d1479548611e9520a8071adca0154a18e9a528245dc64911755bee07e96faadef056cb7b570b88320fdab61c3972d8548462189210803304ac00c550d846e5432b32c41d2cc95c26118820ea93f1b34a4f54d7842e535aaabc6132aad586e0c0961aab431924ad040cb81c2032aa6ac23329a953c607394f09db703cc76d54858c2a5212451c6bd1145225e0a0889691231af4448487f8e0a21fa436c23910d957be07282eb2bde1f7ab83c75326b9497e3aa925eacaf023cb2b42c581f20b1202ac04500a9580607a9600ab1f18d4ac7542d882a50b237ec5f70df95c1620a92bca54f00fc95357038cba036c16e558b8746562c9675701848e0e8c1b252418af2490498f544ba89656bab6ac3152da9529e17994a68e971b243a556ff8ab214bab7ed26b0e6554062ee85e32a012c9611c8b24adf708cc1458306adf308ec2ed56f789ce04fa280c4e1027d13f627e80610a0112de25b86aa8a07133cb7b850309fd5bde267846107d153d6a7a964300021e7409a56f5808e051c3b756f3a4c207eab78c08300fa0bf432b8306addf08742c381cb03c55bb623280ccadd7195433c96e98bf2) (ReplayFast.packedGroup 6 0x4cf6a2495972e2d4bbe1e385a5281d48be3a79582919f0c2c9d4489f8aee4cf4ac84895977616dc5e4484f84960d9229dc617109d005629d801507464c7c4df98668bbf48bc2fc87248a7f227cc30453b8746005498f853f0bbe150c29d45e599421c422efc3a3002a4c7c29f86bb25ce17a444a85e50a77177c1d186bb002a4b9c2ee85e9061614ea2f2d67b086a05a42f2489587461aec00a92e70c9a2e54c3e89e68bbf27acc3e8bae8a7f1ab45e0453b8a760db49b588b70e2261ca29dc3a30d7600549b7830b0a52177cc394015802a14fc18586bb074622fc3f69579117a493c29d925f0a9e5b1439285f9245e2254c1e88e514c629a49778a64912b23344f589f125de27b229fc53b002a18dcb054015802a61a444a839113920054c348391117a1d8445f885f0a760e8c35d830b0a7e22eea2489ec8a7f234c46786ad24aa587c4f2972b13d5005645e83a3061600545d1853f175e231424b8557295914fe45e924f13ea60f4536897112de22fc42f853b0d761b4424f88bb0d5e2ee4a4394570c6614fc1ec85a5069a5344b2386dd255613e42a184c2917700545d188bd249e27d4c1e8a6d12e225bc45f885f11824d9c29d86bb24ea2e54b0f8bb90aee2f042d488baac3f127ca4397330a7d005645e924f13ea60f453688c110ce14ec1d1830b2c3e2314902836d156209042f185e92f462ee435788bd249e27d4c1e8a6d2c3e23149028ab1175e25b418586bb074622fc3f695790a762304433836d0482178c2f497a317724bbc5e382f30cae093412785ed10d21c14c4593a1069e126424d80150f7e0784b8e57a3aa9e557c1798bc6ac3f127445e924f13ea60f4536897112de14ec36885090a864adc26184ab0bf21834095812d31065814bd1453f83f2515c319925507aa4fecb888337062a5b5425f961f04b25d9c29f588b90be1aec36c85a5290e2ee4a018bc0b1130eec1ee54ada49e4c1ca565887a90e2ee2a54c62d0cae52a2c42c6410ccd29d630b8a74ab1b19e422a85a52b19526632a9498abe7051caf95719891211aaabcc049008e0d2a987c4c709860f64987554fa90e55e4aaf52ef874626fc45f885f118221a435d830b0e0a15dc357954f2e324bbcaab9591274203cc1a8834f0816125c49358638982130c1eb9862b1070a7c15181ed0062587c048853eb103130c263851907b952b6a568532af731884bdc587f8aee1874c3d572b8c42525c9ee85df0a5222ac91c926f2e5561f61c89868912b0e3cc34481390be22521dcc3510772125c409587b8e0a193c1258876912b15dc357889530e961e60f697108f83212c3e0555383f2554ca2b58778916123449345e587460c2c382836d114e14e440085e5112961d6aab9591078e13e426055918d5e5642c37c3b30365614620d84c6afdb61442ac97ecb0c704b404258618d5e18742c555d78a1215a260cc65d30c1231660c89f48a7714ec93a838b074661a4aeb986f30e622f4462924f30c561ce1d1931f178161be1c598692bae2eba29dc53b118b0e2cc3495d713e914ee1c595d730d20e8c29d88c5117a493ca378c1982de2eba462c3a30d7661ba29dc6bb0716575cc348543093e0e8c185853b02d20d9c9b588c525ce4c7c3268c18b0e34dac46288050eca125c2ab87330bce14cac37cb9530a22ebac36c49d0a1213bcc35d705098961a635d86ad259d616e2d695a0abaf0e6cc34925f07160e8c18595d714d2152cc2d89beb0d30e2c123958b0c8e1904c33d25f1779619692f8b90b0c705bca37586181b60b5ac2fc54b2cf555262a59548b0bb18a43aa91a2abaf0e2c1cd89c914d2575c531585b917a493ca3781692cf5575e0b795d7137d61660b7976ab0af17e429c579382de5e4ac2ac16f154d613e123984eb0a711043bb58518c9a156439958438c9a156c39952cf86160e8ca80820b259e610ac27c6412b1561362fc86010ced612eb4182d6b09309f4146860eae575cac1b647cd8af21f343ff52058c9e4812c23c24305c65e12c22c25705f9610ea809430a59f22ac2f4926f259d5dce21a9773252555563168676a9e71ff41b245dfa9e6177c2f295550e2121862db8860b0831854388583faf5e0ce4bd5583d871a5c02c1dc2472b150d1e10088010fda0d1a0e0c5ad0d764b7c42f97af067a1b620dfc1bf00b2070234ac6490d2960e645988b126ce217cc1a58378ec64bdac1ad7ab067a5ebac19c5ad10fe4e5c3ff583182b204faa25c641289560561259814b05f4a2c16a582d84a6557aac4c5b72b12555abbfc705048e1094bbf582b84620842c14c2012f5d53ce37f8893274222f445894f2b04f16b42cf58258d6a4d2ac11c88b24d749ac81d58218c8240eac0fd6d702f95e1e1c682470c325e1ac0ec5d11c25606e0489696b033036c32e933f0c1a0b62c0bc0c305b96056328842510f15ede21497b6b027036c0da58118c060a8ac07c62724c1603631682a0a9e753cc388580bac0206ca451c5a911455e762bc979cb013191c98e47ef871e091c31187eea78f4f1c38a580784960daab1fc22d2c7d57e62bc95f8b00b15fc953832eae5b094cb96561f8c1a10e421d961f0061600e0bd92b4b0031b34355432186421aaabffc17f1f295ff601f803d066949063239240aff70e2434e8742aff322d49ee57f78ec24f723ebc5790c9608043eb57f582f6)) (q (ReplayFast.packedGroup 6 0x219c0ca8bc90c860ee45a0824914de095c0cc8615048a0e2caa7827284930e4c122c19517921854356820b1162217c0cc86bb048a1b5c27c824904e72eec2a688b110be06545e48199048a1ab435d86d9069a0ee45a0831119d604ac09688b310d21c3c36887590dfe204cc3a833b093a04fc81642498e1e1b443ac854d29864712122c5a527b622520cccb87032a2f2435693dd1166219c3e888270c2a25dc4b992e5048a2e5c93a8bb1079e29bc1c980a70892111c1e3848d091606642d288950cca16640ee827283331ab49ee88b50f5222ac99b88b110be1aec36b86d904920d3cb5389270f661e4424b976b038605ac0928198879f1ab49ee88b110be22cc43483b916821aec1e786d9069a0c441ca832f27f60774c308bba879f0654ab2424597924bd432184832f4a29bc33383c70b4a075c44a4195832a2f0a0efc7652ff1065633683b91682065453783952eee18b412b976703ba07e49458bbb309616a4b948ab310c620ecb8b41958cda2e1c31083b916820c4432f86ad12f225d44bb89730d760e4c053820b116622c445a8869104e1f449b3885f0f520f3c5cb865521f62acc1228bbb0b525ca40ef97a1079649d45d88427088e092442380f107ca0652124c6bb06a21b6c0a8814d0331091612e80a70cbe1c342bf8627268a108c2248447078e10242cd926103ba07c42d28273249a526407985e90492091408184910b3e20cc1db875c879f1ab43368b870c420e4c10588b50f5222cc9b38827014e15e437f83b916821094948844915660f1c2408bbb0c4e0f3a240c3110fb90f3e3368b870d5a18841c9820b1166209c0538425088e12142408449078e1bfc2bc9291156622d43d493670fa20ee45a083110cbe1aec1e78bbb0fbb16a4ad08ba50a121274262811f032e0f960b4973a879f0f1c32485850b3649840ee85a504e6167c2d083e504320f3c17587e7102919b633687dd14de188c3568393041622cc4348bc30a9a114c1e383db27ca2eea650c4970aaa4aea336cbc30c561f74537862307261b441dc8b410d5a328410588b30fa24d9c051866d2cae0c4438686bb21f62acc12e925d2dc65cea92ec62b0cf20b5c2d281fd0462083c2d085830c925b445cb50fb84865c5c3ff8bbb0b4a4972336c6570cda2acc5e182432e2e09e4bd88bba994329bc1c986231942180c31e86550cae2e5c5598bc30486080487d933d0cfa16943ff886f0ec2082a99ec0a304860b7cb7182772f8a1f3c1cf87d5057143eea92854504162ec4bf188aa994329bc1c986230c561c344bc934d0cf6169465082f7267a18146ef820b116621a42a68453078e0f6c87d533d8c5619ec17b934d04764d142bf85d701021534b5b4ca194de0e4c3118ab30416328445950fbaf422eea650c5a526ce1ffc5e147dd8fba0ee45a094452eee067c4e3c54d0add1f761dc8b41072a1f745cb8257138e195c3378ab31786557c99e8bba938f25d44bc94452eee05ec5d88257072a18ac386819f02ee05cc97c860f260207b4a1f95b50ce6113422594870ad62eec87d85550a122e92408d729194251223eec3b916821ab432a842b0fba2f0c5dd861b28924cf44598ab310d25c7a400c0bf2cae025423d43b9802a27dc4008bcf07221ab44bb897306161aecbcf8a6f07722f2430a820b116622c4455886710be49bc467989110ca17a4ab289c70cd21b6436b840f01e60d441a793fe877300544fb8801179e1ab4bcf8a6f0c5a0e44185988f116622ac434926f119e2acc12982f3077262441b3839f26fa5a0c15081f910222eeac48c16902de2ec4ac6c5432cf5204617982530cae18b49be9683054207744089728877300544fb8801179e1ab4bcf8a6f0722623c455926f119e2acc17986571162217c45988690c5a0c2c38286bb087e49542a68bbb0cf215dc30d958d0b4a4e8421786d90dae16241dc8bb0b11f14dc91e988d977649545c3579f8722188c123820b115649bcc4688650a8605bc5d855658b4a521c44a52e5884e10945d89275172d200600a925f1792153c4bc897513ee0c2c38286bb2c1a29bc1c68247311a200c4008869104e1f444338813177618bcb6292e50b4a55945c3956724a60f6c25181f12f3d559630c80a7249a07742cd83c7296e2ec493a9799172d530e92983db2ac94b969ed92e529862e1ac46c247071a21940b4816f2cf62ec2b0dcded2c35612e32b825305e6612c151588babe6000449358838aaa4fe295cd2b9024d61f6315867ab0e704140905869884e21dac0ec57f303960163539804afc71c0cbf153458e1a4d12bbdc18b2ef55b9607396e4addb039cb76565d81ca5972a9ec4032a79610e35f9842b0cf15fca2758098d7a6022becc62b2fb15e2e30a978a8a03045c2805521883e5482b58c7492d6160f694d8085009a11da22ec04908b90f0e38683c2ab5b1ac4ad652c1829e4b02ab8c6af2ae15af602996bc8a7f16a429f9402afab16a463057a3afd603e40da4f599eb2434ab99c8cf272e60a21a3c30b068e233ab58c5470e3e17cc2fc96b10e755cae1c68bcf2bd629ba9a3c5f3268d4b4e12592d3119d51fea3f87728bdb214442b93a126d617b41b556b78c5619d4b5b867a88cf0804233571d83aa084ab0fc74f13e1560e329934caaf31d243a78bc6a81f1d3c5cf53a98c5e5f529b7c075007e00f4039835d066d) (q (ReplayFast.packedGroup 6 0x42de2c1858100e242dac91c2b11a59168e2d18cccb24308b498a591f9afe353c1368c889a9b08841128d4cb23b17f42fa8678b237160427283f8b233352c2c38d6ab22f15341ee55e5abca34aac8ac0d908f5644e0c68ce7097638222f2c5e50b11644631f86431835643e6f08dd108823242c86c0f50109642eb2b82d6987330e47044d939ac2364c1368c9e848b1d4c2d285fd0c0a106423a8244b2131344679590784624c52bd4c57f245b01f403d85d498cf086c9ab4c358b025c2a122c6a50afe14541228c5d18ce30549168c350c2a5ea2122d90718e2306c3588244b20f184c31f86691112221c96f87612892308cad08c44b20b08b4183574d8afe2eec2d38bc298df2acc1718a6e98cb31942db85a718dd31962bf974d18c9640e3328d92b203042c9e558ff8d32146c37c58fd8afe160c14498f3846607eab17cd452c5e34ba630c57f18c231ac34c98f2b1f735642c38dd6b1f31a94c7bc41b0985586e69b8c8f1a2e03a40a4961ab1eb1bdc20f92c2ac6b044cb1a58f38dea2f142d48e12a82f1adc35785a9282e1682c78c6990afe174411886f7083e1752b88c6572e2163be074814931db062c0dd58eb81fe5df2c74caa705c6298ab74c5f32dd1639e64f8ce90316351ac72c7532595638e364874d0e75513624b944cab2b188435685ad2b2a4f722e7c5cd0b9e0212c70d2171e5e118c90358df9e5211a490155658d5a5592906d21d241a118c799557b884a55ea63cc64d18f149c6214942489eb4cfc27a44ad895649c425657b58c465ed2b88c62d05e619eab40c03f2d0107be31981ef2e216376027805309ed4fde9fb80c8aeeb18e49ad575382f65dd434e86a92ea5636e05d80c10c5a59a2b52c0532d4951461c69450b02f07f4c0b58d992464b62c6bc4270a5d1fc63f8931c8573192c15c58d5871e091c1d298d38c9e1cb2c38c6bf30e163462f49784a6f310a4650937908dd52b60c58e8c86db155c24b9871295a0db445e85e90e6531ce24b8c728cd7185c32282e30cd65e12c67c73702355f2e343820aa5b31b0c96c443b8e16181421d97caaf9f1c2cbe78540868f1b141a358cd886e036423f53118aee186c9888536b19722ac38b47fd8ffa0daa8ccc68f0d061a243489198b12f15fc2eb54ffb12e22aa396c72d31961a1ca7f58cba5ce1a0439658c9871e5c02c63c3a32b5d631630a820aab0f1b04ac358c3871e188c1238805116a05bc105868706d54e1e30e86b104150ae61d088cf04024e1c15c58c1846e07eac5fc31704c20e22c5ec335066208d4a2f58bb87aa131a96cc64925b162e621c83c4adff10a4b7f58b7812200c2c5ac6930d0a17a42ee94f2b16706c404b81b4b16300fc01e8332ae7f01d401f803d00e65cfa427d365109d560e3a79582b15f16dc2d48bbcb15b01243cd5753aea61d0ac55d3650a6d505635c83e70c925052bcac6432f2962a6325859ea94f18b4a5358158e0a6052c53c58b04d219a20e6c1cd03c162960e98264b1470a04add58a1872227dac4fc60d08a9627607c82c92fc906560ca8af8a9fb16dc32282e329f92c5e00a8b16b13700545735899802a2ba2a01c3a53131228e45988b126ce217c451833d280550562d49414b1330e9c56e5897a4724ca2c4ac6233129623ec479328b12b0e9c1c99430af2b16dcbca589381e603b413b4b21802a2c82a1bd337286d623e97e971696ab2d5400a8b0896db2db400a8b26b0c30054580585787e611d2c25c64d0c9e2a6221ac43529dd5fe616f987ca9b31ad4c1294d92b215f8e35f8a20a59f0e3c9675117a28a3c44158911684d717bc13557b5848648fabd8c60d08e20b72bd0c2df05b15e7e12597b6a5070e4494153498e9e4d2285dd0bb21cd5c7e41387a6adfb174491556b78d822bd2b05c6410e6156662d395a0ab0b5ed4333556f8d260db22edc419046e176aab2c6b70c2a16b4acc555f8c2a5ebcacb8710aa9f19342ac872aaa7f155cb7e888aa68b10a49a24c63875e1cfa494c6b512526092224c5ad0b4e318a135c26b089154b632c8474a86b11d49f2c41707f14f4e36586f8a7830f1c260538581fe0c1a3bdc77b2a214d1632694248e8b1b243a29292a67b1afc9a552e5893e150c29c52918aaa4f4a92ec55727a543ee3ab93c098f31ad439548958ec21c5a40ac3f108ed204e3a4935c8fcf12749c247dd804e00ac0be42c1845a0754160820c8f8f536481d479b842e31e23aec79b0f8e54b236dc089018d19b614796e2890b106c020804d01f22c92240d4030b5250d21f2c0fd060d09263158678832b06545e783b9168209245d8854b093e0e5cc2b8724849306545e783b9168209245dd83cf8c5e0e5cb054351817e5cdc1318386867708045e14249832a2f3c92f83b916820c440ca8bcf072e09240b483870bf6582a124c6bb032a2f3c1dc8b41072e0c44ac78b870c3a161444a82491792109c35785770e0614c42978499178618fc19d955b0db256140ee88a505be21dc1cc826914dd0cee31f861d0d5e1aec1a68351065e0774c30886310ba21a441d8889114a167c33386d704e7101428142498d5e214cab78850848b190ca7e4195832a27da0ccc65526990656356870f07722d0438686d1032a2f243ac8615033209245378711048a22cc5cb9367178616b4c14981d2a7e2aca122c1951792185435687111166) (ReplayFast.packedGroup 6 0x358e34c857f31ea1bd2694c5831a1b08b41074c6b9ae201442fe8607075634a46b84c6198c217f43038c6b05ae30ec33b4c6b816631846c186a7000262c46b48b4118d6343430385fd27861a6435281ab035a358cbe78bb102de27da6c1cc610d4e0004c5886070bfa4f0c6b8c6a71b7d35a600086a70666181c2fe93c30d4a1a9c2c1858125160cb416b82d501ae06b40d594de9ac7358468a82cf0ae5358601e85830b02025c08680309a1b17f430382d518763732635c5a500021a640ca974d0dea1d5c5e44c658616091ca794c6186762aca2e6c0b32c1a0e5c63085cd0766650c17f8d828b9b065463085cd01660e5cb06838b00021a642bf8bc3177629bc4fb8b4117921b142d3824706160d94401936725fe07f41a08c6518d61bd4c8986f898cb00042fe860705aa0b5cb2b81ab035a069463f8573030233ba630cc612c1a000434c86a70afe17d42c1871f032a1bd437b98c109760cca2e6c5fd0bea173463086750bea318438f960d00021a64353857f0b066304199819509761bda630c751032917360008c610b9a36a2630c0b3072e00046cc83b3253a31842bf87530ba131860008c6118763432630c0010d3236a463086f518c93436b0686990bfa181c2bf858331821744a0692c33216647a67ac1ad023931aebd4917c9877160cb8440b3867630ec6d78c6b00021a9c30383871b2e02ccc5889a698d700046cb80b30d3217f435286070d4e31ac67a98b1065e0cc4945810b0352068c0d692f91a265f3c6998cb318e2021c0a780e305ae031c54f8ad1273205bc3d681ba98e31a9c2bf858331620cbc19894d5320131ae0008d970d4e0d046b3928b065d02ce0278051016530ee5e1833b0002181c353857f0bea160c197833103ba2acc5dd86770b4a6304b068bcf0c3664c4b9482a3294e217416f8bc91112265e31f86688cef065400098fe8ae7343467683411a210cee2c182a904260cec1d989971ad10cee15486070d4e19dc2b983870b06084c00086990afe2eec4bc8975032a0cec68689f7187634b407f97772f060bfc2e786f518bb159c37c4c3bb1fa05fc0c08cd11aea321c25f80fd051e6464bc182ff0b9e35e233bc97912ea269a2b9c2a9132e160c15482131ad215cc1b9838b0cee5ddc5e181950afe2eec15485830426358c2fe85f532861d445e7853711664d9c3ff85a50cf12fe62138b868cef160c15482131ac617f42fa97770cf6650a2b9c6070d4e160c2c0838702ee05cc4bc8975006109c66cb8d31031a588451d8cd4816733d41a08d66800315cc2fe857f0b0209c400080b3000e4d349b1867701020f72059c51b2789001e6358e1280036394c5085731ac2381413886990bfa1814352857f0b0264b4368835906b61bbc05983dd07fe105485b8565097e150c23a84ed17f235c4ca0993d02a2141c07896391092001c000935697f315fc62e8c7117f2313c60d8c3b0d624a42b1ccd710a0e21143c681252c72339aca1cc6f179142de138857f0b020f7403798e500821a9430386a709860ca409592f91b6e270c0bb8386816709c402086050d4a17d41eb854d098604acca190b70166116aca1c979010964b602086a50afe1604a68875926c664b41ae808100d60f742a69862b1cb06542fa98e4b28364fc6f0593db27a34e2beac45f2e0919de2fe85f5278a581433b4c6b98ca15fc5e297d518d5216642c8413082237ba42cc8591c0164fe6fa859d1add64f6696859d1a89358611a85830afe07ecb0681dd04e20f1c6b08bcf0b1f186c358858f289164ee20684131ba964e60b386ef06b962862c195c0a9bb0fdc6e84d618afe2eea138c2711ac24ec63ab81949ac34ec413885730d3217f435285f50cee1bcc6b09604a76309c42b9936382ce17f42fa851b2c0a19e26dfc9a72e7535860af84c484e309c42e6d74d179109c62c1857f04e208d40fd960d065615cc3528e131a121d62138cbc92e9a27dc2b98d5f1ac21a9c2e68dbd1b7e5834ac7929d071a09c45a0835119394a76b068a6e9b7f15cc6b085cd1b7a27dc35286070d4e17d43ac89c30dde0e1c26085650a9a3514bb39737031e32722e6c6a51b7e1c742e687589b7f1a9419484c69af757946a24d618ae615fc7098ddd1ac2161c5dd49a782e605dc97c4195832a2f324cbc33b156515cea6e86ed132e15cc19589a693872d04c508bce934f17d43908dbf0c0e17d45e7993113ee0a941c98a6e8ae7537411e8573253a574cbd493050d4a34224cbc5732ba65ea411e929d260a537435285cd865234222b9d4dd0dda1bc42b986990bfa1814352804f009a014c4e1847909e6265c9b189a68ae753743768583047a083c6bd993929ba1734376823d0d3215cc4ba93b08ae70cecc9e94dd0dda1734378993b0ae564f6c9c94dd0b9a08f495582f7156564ee352857f0b02645c684433b86762be2c9cd4dd0dda17f42fa867ab26f2d041d08af8b2571bb411e86990afe50149d8992ab26b107cc9a45a38b46062c0c08ccab26b08ecc4b58f38afe160cc7945538c0a15fc2fa85810aa664ce22d83dcb22727dc2b38d453226382438e8dbcb26325e430386a714760e1cc508b40b25f1534060592d8bfa15fc2c08083047209241ee59278afe08f4c9355abab560f72c95c5fd0bea19e4376867ab253322c6d884411b65649e20e85d6b24b320c697826d1a55))))) (q (q (q (ReplayFast.packedGroup 6 0x4446c282190f8a34dc0a4889b1b861f841588cb7009a318436d803b011e33d401846db98c21f14c508d6b0222361410c8049040a00d464786db2c3531860888d85314235ac01a804901961ee419d82190f8a34dc0a48dd3040a226c6e187e1056206ac65b47e19ba61f8410293ae91ef1c741ce489b8432012415793af0fc34a746ee47c59bae1c662b28ddc8db715fc2c1826704da53ec6a9411181961ee4c508d6b067608149ca8035022232dc38c8c8f01121f1469b87e1113602a41338dd731e663ac6a982a9042e068c2b186db19ee3754b7a8782913706140cf8d168fc31f1469b80ff022208e4c5085fd0c0e17d416e83051bae15946cb86748f8b044465b8719191e022406587b9314235ac19d8049040a4e5401a81491136062c6a9821726b11c660888cb70472032c3dc98a11ad60cec0248205006a17f4303857f0b06535407e8d53042e1c64147886d0cda0bf468b82a905ba02343e28d3702921dbc3c180c68f8b531c1d5957d07391c662c1857f29aa047c175c6a70669044606587b9314235ac19d878d009a1c641758d370292044401d808f25f2040c6b48db1031a048a088c035314235ac06587b906761c646a98217040a01241758d3702921dbc3d88c8f0316044238cc04d0472032c9ca857f0b0600fc0fd94d5064e099c6478db10322542ca9181411a2e58d467b42eb8472032c3dc98a11ad60cec1028d53042e0baca698dc3006a06740d08d1719ee041c0a0834508b90bae1758d6a8677374c2bf858301e6039c0768d85196e323ca6a8d7105d7354c13394d68197628408f80351ad601240658cf7028223dc102876b1ba603b464786a70afe160c07980e71b0a32dca6a8d69066908161ff857f0e32374a065c2eb1b86032c6478d932585032e3c082eb1b860cec3f08d8518c20ffc03b80cb02b258140278d6b00921f1408f80350d4e15fc2c194d51aa60cd40e5821710da08142e78ddb0b3a374420b8e209b271e0419d80e10db53186065823902b2013c04281a3035a00ec69b8cb7191e4bc436d40cb8b0201f407c80fd196e374c64780cb08be118ca6e47e185d6370c3f080ef22f91f866b5821906760bac6e180490fc200d463093631b264bfc3b54d9385be0564027857f07fe42dc6ed823d280a1bb4042865f007e00ec6c982e8a6c70bac6e18d6b009200d42bf92ff0ed60ffc85b966d1bb531860ac807b06ba35ac1758dc3006a31846ed90b718ba4bfe0a4917d834634da630c6ed1bb91c6620796111baa1bc4b36433b85d6370c63081a91a6e345c9788fa085d705646b5839f05d60aa419d82af196e361407c871900020aa41cf977d288a500a38cc2392c0a1c6418242eb9ad61f848be8d850432374c0798ddd05d64a762bf865f0cca376c37685d0a2fb377411c8d6b009200d4457917d1bb664e410e8e219baa05343b58dd31b3303c40738d37034232da6cbcdd91b861a642fe8ddd1ad6181435286070afe1bb4b3696271ba6106420f8d8505aa374423a84ed1baa0abc2678461157523de10c821d1b0a23dc6ed4d638996160426884d71baa4f946e84c5d809208743b548f78afe377437696268cef19dc47b834118c233da47bcc5d1b32376c6ee86d511ed31860d181a11b860cec65b4c5d9bba31841a6869918ba2bd2630c0ff0cee0aa411d8ddd0ce60c1233bcddd0cee053c0a98d3711ef159c6ea46778cee358c67b4677809e4a7401e810b25f2365c630821b03fa01242fe86071c4219dc47b82dd151123de04781a1191e03a469b4677809e00f408592f9010e086c02486771ac2023c06b81a11a2e323c47b8d3703024d6233bcdc303fa01242fe8607196e0b7433b88f728e93886027857f0b0606b40d181a9196e4f2c69b8d1701c653547104d9798c24a7401e821b00921814303857f0b060d0419e8cf71b86013c08592f91b2e06b40d480a11a6e32dc68b94d5029e4bc4710ce212c2651d2630c57f18c14bc607192c3835a32da94ec34d1b7e4a463538332a2fb15fc1ff90b7132e376a85bc3ff3276101c6e6d91b1ba136fe35398fd066131861ff8c612c2136be2b284c09b331b442bf96271bb9365e1a0833d19ee068c6e14d83852a595a6b8c08f2b75358e6b1834104360d4a6b4c08f0171358e1a087f30f2e1f0c1018011026131866ee8997847619cc2ea489bb1fa63cc6d88267031e02a2101c21b0682080a37ac3a3152d0cee2c182a9056e0cea33bc583018e5984154833b842635aa122c69931e21bd2059c5a92be9001e026805105b9000657c80b3073e000430386a73162001c1d08b4112f2269c1c4400795666394059839f0bfa181c2bf833b25160b5416f98f305e6001c3ac8677258609145e44575932e19a219dc33b00021a9c197838b31ca15fc5e78bbb0c361ac444d82df05e62f242ba8997a5e2631244dc0b3073e00043538979066662c42fe86070b06160416c80d70b9b04ac018433b80021a9c199832f31ca02cc1cf85fd0c0e0cec0288d2905b235841c4839c867700043538333065e6394059839f0bfa181c16a82dd009a358444d839c81672be419d8ab3016625d4635457597865d344cb40b397861b142bf8bbb0b9a2f3c358861b0dfe318416f80b3071615d45a0830b0a6e22cc45888ab10ce4e8493798b506ca091c53782f317925d343344007800215fc6b185d1000d) (ReplayFast.packedGroup 6 0x33dc23c8de90bfa15fc2fa8a11141e169c2d48a13142a35c63ab86749ad70504c394d63880a5a426b0c5e5142d354e6038a0a9a6f0e3c1054205826a08124e8c6a50afe1604176d8f707b9081630283df0bfa030c23c89e6826b032c09a82051a1627441768d3e9a2f186c358932099b3030c67b42ed9a76039c022857f0b0212e425f844f1a7a09ec66683dd255a05346a28035030e01f469980c104ce0a541478d2f210e58bc17649d19906168c25f8d3e840b04d4065820513a212fc66c4d0d9c26640c6fc4cd98196030c4e88cf719b2345c30285fd08f2343406584b91aa6061464a8c931a6e326a6a9c0cb097233746728cdf1a6f118c65b4d1799ee12e434c86a509d93436648818519b533de2fe86051135336606589d11a36030c68c84631a32181406585fd08f212e468e86990d4a13b46918cb7899e2e224e8c0c300822744b828cb700de0ffc20d98f92796040c0858c071bfa57cc67f4cb78c0a15fc2fa858132652ffe110892680ff0104352857f0b02020403f806b00f20594c3183dc93a318142fe80c308fe18142bf85f50b021054c9942058186032c2fe8605040a226e23d9704840b04d430280cb0bfa030c23c84f70d321a94102889b097a12fc2768d1f13a210fc6f28df1019615fc2c083dd083a5a8c3c1939d1bfa15fc2678bff180213f42d48e0893a327446f08de3196e491cb72489b8196081430285fd018611e427b857f0b02226caee841b07ba10fc68f8de513a337c407396a30f1220e4b3b489b8d321a9406580fb0972113c27680c12c1a15946f58e031a4e33a4267818713a1081607d8d231bce37cc1028dbb1136339401a8e070972113c13d8dff018238340a68295051e35746c7821f0cca49b244dcd23040a36ec6f38df30806039c27b857f0b0212f465b87891072123c21f83dd083a226a65bc0e71ee1226e7068df31bfe03ec34c85fd0bea03041478d8f0cf20ca433286f92c2e369a102c187040a339227bc45f2e0a044209ac0c3019617f43028135113611ecb8281110d3232dc36d86a5019617f430280c308f65c1427b8719008233647038de509ae33fa66cc5fd0c0a030c23d8699131633847038df119fe225c3ce819f134e1e143a18dc716965bb41d28000996f032c302857f0bea160465b98f9326532de06180cb0bfa181423d9705196e04460888df308c6379a65bc0cb09725c14352869909da066c6038b888bcb1ac430d85e4980f542460384cf09a233e2603cde309ae33f24e8c5fd0afe17d45ff8c01180e186c358820b116621a42c485a50b4e16a433a93c51789226e09a80450186032c34c85fd0c0a1a942bf8d43199a00d423d8d3b2e0a039c2328d39254a34fc25c8d3d09da05342678bff180215c438c8c83032234cc38e8c070c361ac4a2488b310d216242d385ab108d1c662bf85810122113ca3496988db7013c08989d086771bac2e8427b8d4a15fc2c0841d2b5504d60658135040b12fc70341358196181425f80c30bfa11ecb828111097a1a9434c970509da0434020857f0bea160c2c08dfd1bca133c600898b25f25d2c1ee8083083a38242ce820f1ae9044623284691bc1032e6eb87191ba6032c68b81111bb1032e102833b1baa09ec2a6804f0196336401e810b25f2021c6ec8dd3026a1b6c07884ff10864e749cc87b12cc606f465b8181113509ee6ec820519ee09ec3cb87ad1ba603c40e142058196081466c44f38d321a94027805309e5323e084813293a70134a46493b856657ba3e2c10b25f119de1b0834513a50d5e0268d608677032c25d8cd884f704246b18132840b054425d8dd4826b37640658cd9007a17f430285810996358c2678cf71ba2013c1fe991525f1044607880cb19b215fc25d8dd502a2103c0e187b10fee4e7409a8d9b02220cac6a996130ede141c27f821704461b442678d6b1bb624ec6e8413582a2160c09a82150436083c6b5413586a60d5c36a8ddb187635ac1a0833d19ee06a46e140cb826a370c19d87c51a6e375c33b8d8501de032c6cd814b03861ec46ee87f70ac209ec1ab8dd51ad61b5410241358cee36143e28d3701de032c6cd833b026a57ec0a581a9038633dc6ec87ad020a358c3cb95e08fc30abc19e8a888e331c6469b4677867604d40658d9b0b061f84647818b0cee34da3f0c0cb1b36160c3f086778cee34346b547e1867604d469b95fb031a19b46d8433b8196366c08f8225044236146df8d52826b374c0658d9b02961f8467b810502461e4409a87bd067504d608280471ba6032c6cd814b006a16043c587910f2e4d5c1ff9611080637441fc84cb026a0d0461d8d6a8fc3032c08f86a70fc20cca4e8c5830b0200ecc5b47e19ba6366401a86db0196366c0a58d71196e01143b593950fc21e44027811f0bfa181c2bf85f50b06160401f8dbf1b0a048c081800b020e00c468b8091191e02a413398c1254e376c33c8d6b05ae199415889d09ae31f843c88d709b2709b40f04d718196366cb1581a71a2d1f866e987bd0fc20cee07980e70676361465b8d6b19eb08b4630c2c926291f8601a8dd30db6032c6cd814b0fc24d5a44dd683191d1f860248d6b0196047c353928b06651b6e1ff840f080637346ea42059876376a045c08b01d602a2088c049314235aa065c0cb0f72047c01a86a50d4e160c2c08dd3040a62846b580490676)) (q (ReplayFast.packedGroup 6 0xfb60a884ff1086206446e80f101de140c6f08d8907da33d4c9f48dd89fe21243f296431bc11f8606589cb11e904d60098151019615fc2c08df501e204d4b82841529b6117c1ee84cb087e1f9209ac01302a223d409a8c9d11ba37d407888591bd2012c0199358826b37a40258013019623d46fa80f102a2216425f8ce7006a04d227bc0cb11ea2164009857f0b021f844de84f712d238046fa8c9d01e212fc2278ce707ba00d420a8de9009604d6493876b026a1e3436d95331a4925a606588f5137a13dc00987e110b215fc2c084bf12d236846cf8c8919aa03c4227803507ba10546ce804b124e1dac26a878d19e654cc36d8d1092d3032c47a84bf136626f427b80130fc221644b48a209503041c0904a2191ea032c25f8013144203c4281854d2d06324a4d9c6990df217f42bf85f5006a0d8466f8dbf0daa19e44d94969819623d44de84f70d321be40228969192a318465e4a2191ea004c065876b00ca1e3442583cd19be3254a9987191a3926f6303857f0bea160c10a89bd044e08a4111821d1afe353c6b281fb31fa43024dec2150b0636a410d820f1af113de00980e9019623d442c84f711ba12fcb338ce691bb004c065818b097e339a27bc8f50026032c27b88dd031612fc66a48dd819623d427b801301d200cc3f0885913963674025935889ef004c3f080cb11ea216446e84f7097e337a27bc01301d200cc065857f0b021b5427b84bf0ee2012c66d48dd802603a401986990df21f8406588f510b2062c4e589bd0daa23749ac49bd937a378a4e5c57f0b0213da4dec2290026062c074803300961dac3c68126936b1b541148770936726f405989b4932f10144934919844e087c1128d5f065636a2464cc8506563222463c4cf1be516f668f817f19c1010e021857f0b7a16a42da88c700c916f6021857f136623242de806491eb004c0dc856a8f8b013c3e247e5881e123c9c084fe85cf1f94173489b82a2050c67e4861809601246b644818d5e12023f0c1510b47053c6d0450381e258c222ec46312310d8601a8037199d09ee2fe860508ea580209ace012c6e37a203fc57f17e62fd42db8be88027032c430827b08ba04d42d1856700fe1a642fe86050d4a181c35381a5034206741c084f129b6301c42c8475002637c46f28dc71c0e36dc23083611695004e6038d1d1a3233b46918d1b028e57cc00985028ae734744cb8d2480ff01fc34c86050d4a181c3538539034a06840ce856709e20e2442c94db180e23d444d991d19ea58143f095e90ae5265e36a8d108ae728846148b1516be05bc2b948f581ee01fc2b3804d00821a6437c8359065263e4042489b90b215fc3f08c31185a16b42d48c2e8fc3380469287931a09168e13d856510c104d6065813510c209ec2b285a30d4a159c26145a3897e32fa22ec27b10c204d4065845d0ace168c65e81a3033e32ec67b8ca5194e103c6038793821257ca2d1c41d0b9a32bc3c98cb10bfa181c65a82d9320e1f84656445d90c209ec2b380cb10c209ec22e86a50aca130a22ec04d083a15fc2c085a307b909ee4308135019632a422e841d0b9a09ec3c9c6ed324d17362bf899684f7032c4308135195217346668d31029634ec01a857f0b02117420e83dd087e34bc07982250f26625c3758d3d04f6103c641889b187634b4024876b272a1e34056800b02491e4e6988d2f044a34ec0798ccd029600d42c0857f083a0f7402680410c0a17d42c18231046e34b4695804911ea34f425c845b011e00c408181250f221e4c9ab964b254a0d04c8d8cee91eb012469780f3199a00d427c840f04f6226c3cd45cd8afe160422e841d07ba01342d1c0410c0a17d42c184bf08b6023c2e6445d88ba12f425f856a88bb351469d8411199a354c64180ed0b4611740a5814d1a62121469e445d98ba34ac67a8d2d00923514111803700821dac3c6845d2a0e342a22eccf51a5a01342c18581012e58d40188cef020611741a281ab1a69168e69d8d53190603b46668d45082231746958223006e013402086990bfa181c2bf85f50b0634bcb178679324a0a8454088f5150602cc2d1963519de0504a9782a91a7e12e437c83590f36083469645a39906168c4e54d53811e03d4b4c8d3e996f1a94353811d0cda0cd262ecd3f1a8a31746988699097234f437c86d5196e12fc6df4cb78bfa17d4b178679178931766a28d3b0afe160c11a832b03f60c9c6668cb71a7a0534aee8c5d18c3113cb414c5d806a34cc13384110c0e17d464182a301da0644a858c5d18c234b265bc04d008218142bf85f50b02106c25c816707ba643422d4861826a21846a34a11847a4aaa44dc57f0b06099cc60992490c3032c44d88610bfa032c34c86050d4a15fc2c0854d07ba105427684751bd637e47018e0f08c232da4e7c57f0b021074c8b489b8ad2218625c84bd13a2010430285f50b06160422d8cc5009a023c01886a50d4e06840ce811c89ef1054c8b413589ee04d240dc61310c113de27b80ca8a2f37d42318de8840b0224af74135826a032c102851719b234e22a9c5fd0c0a11ea28bc0c3019617f4302889b018617f4302857f08f2283c30285fd018611e42bf80cb1422107435289cf0bae154c0ab81650a2e354a2a9c0cb083a235c2d2881b0aa635824e7c0c30bfa181c11d82311b0e35b416b82b1139d284606185fd0c0a) (q (ReplayFast.packedGroup 6 0x9ec07680591a76159c6fc427b85d60384076805d00060f1c3528cfb197637bc6f9824504f6346a175cc9301ce31ec02c8c8300ba0bac2b38c9e85d7000c1e38c9b18fe1a9464a8245190209ee1ab84c4848b13443c9405bac5a000a02cd60f07da03c401d8503011e33d46b78059048a346c02d87c51c9e3372122c5830afe53546aa94d704ce5b8a02dc0f119f60fb400185830afe53546aa805b0b0e37d42818cf51ade013401d808f25f235a46d980df0d4a181c3538d1b070e04740c182450cee3712122c23b00761a643528581059609ecb4d929b02c213c202cc0f10006160c1f6857f29aa355402d85871bea140c67a8d6f009a00ec04792f9020635a402c80df0d32181c35387b70f7a1e441228cfb2a6e078c1a08dc51b3e0b2c45781ab01ba4a4c1c394ce848b00ec175405b81e2160c1f6857f29aa35542818cf51ade013401d808f25f2040c6b48059048a371402d87b70f7a1e440f18cfb05d71b6c3e28cd7024633720f1c059068a54da02dc1cb00b6078c13395ba848b0fb4122823901e2160c2bf94d51aaa140c67a8d6f0396013401d808f25f2040c02c805b01be1a9435382cb035a534c0d5827b19f6047413392ab03c637cc20b87b71bde1e5c2688132848b0fb42818d690b0615fca6a81bf8d4e0cba065c6a5098d01fe360830b06d901861db83e880871f240984013aa661e343d781be80070914242804300c2004c0018229044e35fa009c411080e0cec6f040038006117417596670025000e122845d0bea032c00184b9097a2744302845b00260bac0a4803500c210fc03f8df10db610446c58c3919fe089c24980470efd010e030824508ba032c00184b9097a274400982eb029200d421f847906c21214208850929b630e4021938c890b032c00184b91c110d860308583042a083c6c842458006032c12286f1324d091622e85f50196000c25c84bd13a2181422d801305d6052401a841b0afe0d842e897a90baa1bac2868245042a08dca6d886108f2121403f96b91ab235d46f2826708061e6a242c01305d6599c20184d286c3117400982eb029200d403080cb000612e420d85fd0afe17d432f867b0dd6175c10a823106c25c1443084850ede134c2018df089a7032c00184b91bc9121622e80cb000612e425e89d1087e20cc23c84930806379222ec06100260fb607880ef1b110d8630285fd08ea0cee065833b00050bae065800305d60cee28494da85d7004c0658003097a17d425c89d10c0a336c22d833b00fe1b6c6648143087e018466980ef19ba100c175849310721ed40e1433b8196000c25c84bd13a210fc009806119a603bc66d8cdd08060bac24988390f6a06fa175c0610196000c25e8cd30afe197c3328ce90676339a030c0cb000612e425e89d10c0a17d422d80cb000612e4009806101e237c2030c2eb0cda032c1f68003097212f44e8843f0026117466e8ccb06c2328c2428789273220e43d681bd00c2123c66c846319b512160658003097a5a8c7b897d519b50d862c1857f29aa032c00184bd08ba333c66e82eb0cda0d841f6841b0026010435286a7009a023c67a848525f2334466a811d0092085c0a7991b19b6100c9d3445d81960fb4009804108ba013404792f90206571222ec3ed08ba160c2bf94d50196000c25e80fd0082106c592929088bb004c0a4804f00a611e422e81052b8911760658003097212f44e8843f002633e4652840308b90bae2c1857f29aa032c00184bd05d511e60658003097237c2227c40326ad0fb60658003097212f400995d100fe19b467080cb000612e4009818d1b6d01fe0658003097212f42de80128007032c47a89cf000613dc1f6807e826b15fc2c18d9129aa381203fc00300fe087409a84f70026017c02d82150afe160cc508cd1190e38140fd8267031611e203fc1350006017c02d821509ee004c2bf858319ce01fc0fd832704ce36f40c6844f193a11e6a859688889f13dc00183ed80fe15fc2c194d53142364209ac00309ee0cac03fd8a11c09000e06588f5097e000c66f80132c4a13dc3f08043019623d46f780f110b225a468e807f0e32325203fc0030026589466f8def01e21f8401a8e011bc6547c3d898ec800713dc06588f510b21f84021801302a20d34001843f097e01fc09a83ed124e113c66d84cf19c9113e0218151069a0fb43b5878d124e0544093818b1922133c64d413591ea032c42c84f70fc216042bf8003087e12fc03f844f07ba01f40218135002605441a685fd0c0a1c64b4180bb08f2021c269803512d21dbc68c8ca70f06597a269c1510afe336c6658ca308c65a8c3c18789273a1dbc41c84ff0a0e00dc4c6849109a61b4caad444f8086004c0a888c719ba00d4493407f8026140cb41960e8007032c47a8013103223d40658859026a1f84001807f089e12fc66d444f897e33742308ce480ff23d4065885909ee04d43f080430026054401a80650ede20e43d888c911ba113c4938771118e1b44249865f0b5a01fa46ecc93192259dc64d48c9b1da004a1f6c035006e00cc4648c7c8087628443040038026054406580410afe0fb446e88c7091e20cc41c878f273a141c0218003097e336c01a953300ca346402295df2c6a32e2001c80d2a3e000c1f585a90a9a2602463c8c71bc125a60bf8a8091bb032c009881981be140cb07808f2d31) (ReplayFast.packedGroup 6 0x3e04740818b2129019e3e388e10f8e019c3898963003a01c403a83050c9e1c9c01d803f0732239c171877f125a24441d9983b26c243821ccc7c700ce1c4c00e807100ea0c14327803b007e18dcbc6839905420e2c49682412b162442390c18520a5019e033925f12dd140e31485028e27019c4b745358a6a05f2281c7510e4101de1d288dc80cf00ec020872d08a600f4020872d099213e403b87cd0e5e140c38980670c8200fc4c386ad0eea53642d2859913051cb603b854d127d140e01d804108a6140a03bc7ef00ce185432087cd0e5a0d0cc2086b1135201dc46d88ef07261c5a396c72f007a01049ee87170d5a0e2c4d0872d2ff91fbe45592390e5e1f343f79329122e019c994889c8fdf019c320801d120e0d0c48447db82a6249a033c0670fb61cbc4cf47db803a019c486864f0fb60d0c3e689aa8e5b1aa4684406780ce0074430884d0e5a232446f472d80ce1f6c430884d0c42193c3f788f1126e090c1c7872c8fdf019c430884d11ce1ac43f788eb0726232a475c6b10fde14dc45592392652243a426c03d007e49941c5801d12ae23fc29b88ab24724ca44884067807a00fc033839524c9019e3168067125a0104a2b87db0c4200744ab884d11fd019e387803d007e01041c597fd066e4dbc35480670dde1312470c3a71221237612598d28fb7258c3ed893e8e5b0e9439648c9921623ec47c86b10f6920d61c7872c8fb715343ed47c7803a23fa3dac6c1259d16f601f80410c62166a2cac6410cd101de01f804128a900762de801d0f8e01da00ec01d008200f4b2287b5007e247c48b92530b2a244c4928641068620d203bc5bd00ee255c00e80410b2a258a03bc0771192255a03bc65f0f6a010400e803d2c8a01c403a8267060e25bc46e98c700ee4b8c49648dd8c321ed445e924f0ec263244969569276523263da8641003a010401e9645007e494c2cd863311da23ac1a187cd11dd21660238d6a8b7b16f400e87b5007a0104b2287130f9a15342a79449135e26944c48427284a191c4e045bd803a00f402096450b7a21643898d090f9a15342a784950d521ed436088ab119250dc4a948c98f6a22ac28188c90aae254a464d26f266e1ed44cc89a5084e14c4c6481692e7624ca42cc01d008200f4b2288ab24721ed448b88590c8e2482457c51b0eae1bca2dec01d008200f4b2288ab24721ed42de88e1122e4e44492889d8c82216681d88358f9a246a2dec8ab24721ed42de83a3318e4c7c45788f28b7b24b42de88e680e701cc03a835c8f8f4ea44ab4077928a4bdc4a5401d8e5e1f344a987c70f6a007403b894b0aae4f5c4b7472f807a010439747cd807a010424f8543098d1f1e01e80410a9e1f3426344f78aae4fe200ec0770f6a00f4020801d0a86153c4d689c509ee2684397c49d0a12131227bc6bf092e155c1a1943b0c821ac45e28861136d007603b87b5007a010427b89a1003a26dc43084c7178a127c397401d89ee268403b87b5003a271492f8859178a1cbe4d684db8c820d0a00ec0770b0a13dc4d0843f0f6a1ac400e925d1359007601e801d093e62021a1c427284901de01d804100ee136c4c34077807e010403a807706861cbc4c1859910c217623bac6b5007a010426484f7098e13e44be849f0dae1f1c4bf472f8076010426d4343807601041a184db8a9a114a1a1c6af0aee1ed435a88c909f214241a1889d115656444c2939124be23ac4c4861f0e210d0e4be87b50e0248e441a92f712f649d44bf8503092e136c39787750686244a464c03d008213242a1854f12fe2624a2693b712f9231e02393f4915f4e444b148959d7e47ec220921e90c300fc02086270b35216624f803d008221623dac7b512e91ef631088948f6b00f402095272c321a6c3da87bc90b3152c26348199eca39a40c290408fc300f4020896f0a9e131c38987cd8d525cfa3e4c6a9098d1ef601e80410f6f1a6c26347b58ac213123cdc6a909891e467b397c320851dfe1cb93b28e3338b47af81811e951b4e0a78f888cef036cb6e97028b7b0e549d9450392fa155c4bf44f7807a0104269c50909911216028804d0c1a180416e42e785ce070a23cc415311111760b983192e750fb607396a686c312c4355433b8502510213dc6c50f99017602e827b00b233bc00183c70c0a17d467d80e7194a5a0c22a85651a0d078e00183c72bcd017602e81e30197032c00141e380ba078c00183c70d4a158c262405d84f601742fa860500060f1c06f833b00060f1c30286a70afe17d42c182eb08ba5354197828f28365d8202ec1e304f6037c00183c70c0a181c35385f500ba067c0489505021a0ca41c084550a9205f202ec1e302ba09ec06f86990bfa1814352858106c20bac1f6845d0472121423d84f107fa301c02e847901ce37ba242c003078e18142fa84bb0a32115400b80ba88f332f42b38cc488bb30f465780e71b11017602e879287db329c0738d1a86c317d43028003078e037c13d833b804a506c05d41e384f6016435286070d4e15fc2c1833b1a16042469d80e701e632a469782eb2cae53546b4811d04ce0e1c0f1433b80b20cec69d40cb878e032a19dc27b00b215fc2c180e701e632a469782eb06ae535465b41e380b234ac67a8d2d01be1a9c197812929ae08e43db81e31a6a0b2c18283b30e965812175c03b0b0616044e9427b85d6)))) (q (q (ReplayFast.packedGroup 6 0x2a9244fc54f0ad1224e556863f092e1ae43818aa90b6e1abc2bb86d12dfa0ebc54b830b113e224c267886f0b3d1bd6a0186f515111d765c082e31541010e429885726d624c2005c2190eba1e0c063800b001a010a653c3af28d532960d894cf035d259e1d294c092ab08cc197493d82de5142495c69306cd242e0a9876c91cb05bc48548cd884e567c9ee489dacd202f2435c62107262274926482b8c4a1f4441380a724e520a6171975a8fa71c0cc344445936e0f1213cc44504f221aa2c7c6cb0a2243ea13cc033006e00d4466858f12aa259c414893d0c4225cc41587ab0fa6065c0b4816f12560c44bbb973b11ca23f412182789053163c4aa8967105125ce3108ca692cf23341c58391072624ac47281f924aa095c31997672eed20a62a6882892c3146c3a6895b8d921bda4a8c5c5290d250e1ac92aa90d725444b3851b12b649d42a1849f28665c14656894312920f9c435896112e64b6c49e4973890647f2435c95b12ce146c2a1943324ea5c14656894912860f9c3a589730ab6481a414c03907b632948d3458d875e4cca222c95b12da259c22287532bd62392222c7532e0e00cc01c925f12c224f430c854f284225542c6886b105211144a19275296e2542665c625296d332631687572776173c6d6458d8c26163265cc6fb2efa19f2222c0330072109430b8483088932de0e381c9010932d6ad092fd25ed32be2e2964e93430e9c4d04cad8d96564a2c7c0370072163a653c033007252da2c6c0370072169c2c647a58f4a22f2652c039006a0f6c929832d1f51328e38b92c91941324e3198257072a5ddc0fc92552ecd32460a2833f02621fec94f408b81d608646f6808a991308441098083005e0fda3e2c147029a3cf200dc01b0f89321e00d963498d7006c63549a78036269a642c01b3255173e00d85ce8877006c21d4c8180365a92256c01b095931fe00d986298fb006c9874c7b803660f2630c01b293105d600d817498bb006cad849598036256261ec01b2d9930e600d96d4964b006c5924c3380365af2618c01b2b9530be00d9550985b006ca214c2980364c0a541c01b29252a0600d94e49443006ca5a44a78036129a1e1c01b0785274e00d93cc93a3006c9e549cf80364e4a446c01b1119272e00d9370938b006c91a49c180364c924dec01b260126de00d932c9367006c97c49af80364a6a4d6c01b246500c600d8030810b006c042496f8c9e25ba4d5ce8522b611048a849a1840226824d4c09f0879228e30d86af2892228c99149a58e1260024d0d2d925fa610a4cfc655267e036c30682d905ba40d417a82f707e24a1c0e3813b036926663ab8568931b071c98c4131828a04c24c4c16f250524b6322892c889f012c22749878096358a4c2c55526f1260e37f97b493031bfc988436d8d7e0db24bfc6ad29f925f601b98ac92f7184cbca426b8bc609aa4bac6af282925be35f953e92d31c0cbcf496387225caa46ec48311b90fb602283ec92bb188c69b4957885657624a9c65d2f61252e356955e868f0e841a340618802018201ec4170079251610b96a890c31b24430493f875e5d4a49cc5512eb924de2a1956292670524b4249318e0a5e1a496c6192b01249636293689243190cb8c491f8dfe5ee248dc6af2b11245e38197b692271c2cb904911807259ba487c0512c651de630b97a48157006c20f823b272500ee9cd9662801f0894b204009888200243bc80ab000a003c01d490d85165b8a227c0f1089d0fa60a0810509ae0fa4afe490b87224f1a484c6cb2b4d241ea7f93dc907f125c26e949b105e20fa439d82510e6555a47fc49d0a1a130a47dc3972d8923e680d8463204123d620e83db0bad23ce96d9237085e5c4ca169377082e4a8c229856b0c725aea478c39d06ee0cca477c08f2d2d207626b93ac87d31e1440e80c9001e0fa2103c1cb03ca16a410348ed893a1b2c6be48eb80fa01ec2ec482d8d72190c1f385ad0b3e20b423548e780361a6c37996c7047a50f2471c0db0cba0eaca0948e1881210448f648df892e1554ace48dd884a190c23548db85660ac489048cb9df23bbc1578f1a90e31b2c438484d8c32090c17182748fc33e740c58e988e5b00a4016817c8b7b535c619965c8b3703940758e1c89cb051c0a2918a8603025c03ad46702f901ce466935880e3051c0994067900a4dac3b288b70a62178438b40578c4e17142cb4041877e5a6a01fc01b009e49e201ec4e52b92015a01dc03908821024a11401d8be6180c152401b909a007447f892d007a01cc00d801d0076010447f891106160e8401f834d2e1e257201fc03b003a23fc01ec9110fc2006c01e803f066e0e2cc5588ce8083019c4ba874b12c500ee426892c8037213400e80710076006c01f804100ea1cb447d89370b3616f4a2b8627041a243c49888e3060224e417188cb1672029c1008e768e5b0104396945712ad1cb601f80410e5a166c4ab472d8e5a239a464c8cf26ca48f2396c7e1071e21344ab86270e5a258a426c067109a25d244ec7d111661c5a426c3112e7e2134430c74d18c5213618886c92e7d1fbe77e914d056e44123e6d1e9056e44e23e3c55529291dfe30684588eeb1b243a692928ea3125c298472d803a23fc47382e30e591cbe0c5817f1c951cb600e88ff12ba24b448882b984960ae2389c20125b117c638185f08733) (q (ReplayFast.packedGroup 6 0xec424280849eeb012c0248fe49d9301240228ec89edf014411680849dbf3b7c7c682231edd3b7e11082291ee939a679f81f708f137f675f8fc71cd243626f5c0ed01c23ca23fcc2290ff11b4e6b186d290b33d6c845909d043a21622e0d0bd1bfa17043b54de9829605240a08fd28b8337ac6f4451f82ce08bc944851f06b916ee2e085bb0b623162688c04d1a21080e0e582029c47042471144079dbe487c20392029dbf1044201920e9d0708cc11c83369cbf0d6437c4e1b9c3603a40788e829c37397c076909881c7038c70d80ed01ce385270dce6701c23b7a071c0e901e2038c70d502f8eb21cdc0d84859a13242747e8841110b13ce60a781431e713bde1d881b4901f135c4074edba9e23b6c77b5021835e3bf40d9501b846608e41994fdb96722cc4ad08b328aeb185435685749f6b346c399441d883a4af27d4c09702013e662f997489f1f162c2ec4f898eba2972675c2e3155d240e48182e311d1074e026809903a626da137c65f27a233ac1374f8183da26da7b4c0e51dbd3d2e7a58a5d0906297a7a5c65f05c61d742418aa29e7f014c20a80849e4b009409f4efd8e1204fc39b95409df341d47d08fb49dc319947d94ed982ce5a1a0ddc14903753b2e1368a649d030114765412782925a540934e77880e21621e0d42d07ea0f042634e73ac32037240ecfc31eaa3cfc40e8fae84df29941718aa881533f6c8588ee11cde039413780890151257e4af85ad12d539a60a492b931dd398e20688589ca301b40fd47f988261fe2727c15b027d32460848c909c971bd45594e3d9ed621647ed4e23867e0d52548c3a3074a2a42710c3b7054d20862fa860508b1018623196a310420182709c15312f9380e19286aa9bfb01240228ed89bf337e489d821f21c937e6110822521c537b66f68df9044e08648874df99bda43fc10e913c9bdb086c1148225220937ae10e8229211937a6849821b2149378e164822d0419247607a965704aa24723fdc7fb06a53786a3c803091331c640c788989bbb029ca5b42ab855631a26edc1870312388a38cce630e31002e158800a8ef706040bf8e3c87d3100c23083e881531dec0544d6f88d235ba6ecd21b1d7611048fc4dd79d6a11048fa4dd5a41a11942308f24801310240044dd39d8e3ec47e284691f1e3b1c7ab8f411efa0b6e0a282da8e431c847434dd187a600c26e6c62304861bfc21486511b9a21dc42988b325761a14a454dcd8d1e1a0cace4dc78402252a6dfc3111b7e277a6e2c9d5074227326e1c5d108325c14ba44dbf8d3a36fc4ea83a12c3227326dfc9d5074627da6dbc3d50b3136c618889de9b4305f4c5c80309b3f125ca008ca086cb0e3c12386232f960d926cec1c905f9110e30b8867104e110c97786669b372cfc43f8af69b3315fc319860e906b091c41a4d97a4de48e418583a32b0d364621486431301363e31198d49b13091c1c7958a9b0f520c9944d85893a142c2624d7d8e8e57aa6b7c0e107d135b620982290daa5ab26b5c40f0f2535a635484c09ac705340a881531eb9358613f82912c99357e2c896d32cc935660ed80309aab08c40ed436d82de0db26a9cf4d207a062c7284d37a1723e8c0bf90689a3f40bc19f91949a371b0435e86bf162131eeb978c7a9a3306140c08f608a0f103c2834d1181f2021216dc34105b5341e6838e3301e2388a683c0ed01d23d8a67fceb720fa06147de4cf98496562a330c85310ae209c3e8936b088e5e14330893099ef01441188084801f053c0074cf3835611ea55ec6450c8618fc55e4ced8322063c7b44ce788f223b2494c5570ab2282a431c8631cca429c0c88f6090c724a40c6886299cb0e9c4e649e39d2a3e640c590ae93b3278c1d189d899c31a741c047e78d961f9a66fd05320ee19948424cd1871a334266ec6cb2fce1bca003c5fb0be6001a66dc039006e00cc7394cd9a50a076a66bc16f304533560b796fe99a7005c00f817c99a3091c31285f0999f161c20694ea95a70c441cb96c0925352b47c8443b84960e941b44439887210ea480c6ab09820f1c00148fdad7e631a452c6c92c31224e3aa95a8899b1ae496f885f2956167c26686d686330c640b9838291071abc42e941090c73d840c78e2e8cd7090c33547e3a62e08323efc54b2ca1162e11b823d06651626a1b88aa8a8f614426145058c8e1904569400d81ca1f8c3ef87bb2732220c00680c689030cbc189820c87970cfc0e19383026101c60a3850525ae01c2134c5b70c261abc2bb890111fa120432183cb15661c0435a8547154e10a4aa7855911825364494886910ce21dc0a985890b1662142ca840b043e09a424493fe8a8f0f2c55986b50902151c24f9467154225ec444885d10be61d21e5c7492d620f2c55344818b0a2a8c2408ab30e925ac44498aa689032a8c2db86af0d6a190493a8aa70a9e12045508939078e246c40d95572eca03cc43188692472229481d86d902a61f92240c6410d6a184c48088fd09b62a9424e850909822aac1e384811236206cbb28153044a61da656c1a109dd0f2e2c283cb26ba2a821e5caa90b6e184c357890111fa32b455893dd1022179445988b10796219c42f897b1546224c55986b509b662142ca86d92b22123410f87da995b109c44f8509154a136c559889315462aac2aa84831059224e32f865926ea1d045448aab1126) (ReplayFast.packedGroup 6 0x146428e829104fe0344180c65f0ba2122c70440d18e121aac39a87372dee0f2c307409b8a32197c04d830106363e3c18d839501961464384853d1fa2034229ec0cb0ace14743db84c71ce64084048966a887b545c22a430181360a5406585670a3a197c1808333212e1a742e88e7324a60f54b048c3901224082180c09b052a032c2b3851d290e0ccc879869d2a2a39cc81040d1850e114473b409b8cbe026ca90809b0196159c28c838b0e12197c1809487072a0c9c18d90f3218a0344a8b829707ba00b43968377adee40ba14bc63908b5034628c83c1290e43cc2b3851d09f2131c25180d1052e10f4a689289027e3dd42dc853d06ee4dfc7df453d8b760524770443d88a65d544d58a05140227ec4ff897513f10a5ea4383c108021edc2298e25069a13e476c961928da0d747ba8215052e122cb2081491f7d0dde0938fbe81a3521c068430181361474b024297af162af424586691112221c96f885f0ec23f6c1418edf17262f2c5d68bb704963642141c6dd0d021b7a068c48b21a9026e06585190e12197c1bb8737013603442e886eb0bb218cca2a806d05420f54a8b82591871034628c9296813714f41bb87370e720c04ac680cb0ace146428e870901a20a0c14b860f064207cc25084af08a610f404d8101002d034629e83770602521c19987c9062614740658efd1c4a14641fd85670b7240841d8804d042637b411f8f75010a034461c83d30fd23ce42dd921922c6216484c800e90b33dfc7d090568b7738942dc85bb0f6206f4baa937f1dc11fa62dc90cb10b2435433297548a7b0ddc39c83010196159c28c851d0e120a24148827f0c1e032ca4383331dfa0c5418987c92ce626f402681ae86ef146432f83770ba21bac2ec92970c66515403682a107aa096461c833286ef14641fd83010196159c28e87090a7a12bc1bb828305120a5ca4383210e6a183cb39843f0362122c2dc813f02061fa477c8fe31f86070a3f4d0a51dd50dde18085670a3a0ccc18a83768a7b0c0406585670a3a1c243e487b706660c842518377827e06c2180c519060217cc2fc82970c6618e4972837706e60ccc39683dd0f910dde3a1869d06650c0606583010f921edc1bb87090e720dcc19983212dae59aa1bbc3010f6e159c28c851d0e121d0c301865b06ee316cbd143778f6e032c150839506ed0ea67ba8ded0b7210042df848b21aa3ce4ae74377864207cc456966b1f520212180c0cb0ace146428e87090cbe12bc180950d0ba262ec1bb87391f1e5b5c61c806d24950dde47592970542027412980dd06df5a1c0da4301895e032c38483010e721cdc1b79487023643ccc0f4301a85a12bc06585670a32147438487270602095c1bb95170e6a5b5c307968707520f2e0da97a301f23f921d4d42d18b216e41af853d2ef210fc9ed848b21aa3ce40e192190f5a1ecc3f4881f0752347cb3b901d1f5e460c08283ca8603521c87996870e5a06d4c599881115a0c0421f8c3902060ccc14485b90916435479c81c324323f0e3d787b30f1a207c0928fc32cee3eba87dc0db21f543868708a6aa1f71974849426984d22aa2879c49f25b612acc4050e1949e0ee452a4fe7a1b63f9c57a50af93525de48574ceb99d629aa86dcb9309062e0a866c64132214326c5d80309fe73fcc8b58345221143162fc97b2a15f128426350759672169c59b502b95460b8c52f4fff85c6293c533973314a9111622280309fc705240a78f7e9e6f436c5ca46eb8dd6386a775c48b219931b68ab916698b7056cb434a758c2a186453a4449889231b462d4edf95422ac49c38aa89d4f012c02480451dd53a06119967105fd38c614482fe9c37107c9aa45bf806a00e40198e308b73386c76f44018b7216fc900840123e138fe0a1814f1ffd37a60258e80947337a479b81451eb9122e51c9629176d0a9e83a95ed1d5d02be1e380032ce650ba002c0f10cbe17440de87af0f624e5400285b90812122c0578ea6800b1dbc0248047000a38fc1538fe2a0230fe4a964feda15e050c0a78fed0cca3ffa70dc0ef1c353b7e70d80f301d6399a1bfcf39037a1ebc3c682c720560dfca888ede8b7716ec2dc876e9fef2abc1d08b3c9c4b00d401b80331c49398e23b8417212938f66bd992514c931668a491e30cca475a470cf691c7a398a2dfc40311c116e62dc85bf0b5e31627f3cfe722e640441a0911e9fcf43147fb833d1fcd431619f8345221542f619f8345221942de2fd989ea15f050c0a78ff6a11b089410c908c9f9b04744d94a398b6e28e20ddc1bb0f5e1e34a8895331f9939ce07a808f1ce5429684d866521a93b1607a808f01ba40bcb0c43ed8cca0fb476250998916121c5bb5097a8aa1742764c0471d91425632c909388f6422e23b843307f10dfe1bf8f75089e06f490c87af0f62547c3dc91eb22525bbc879444f81e206f43d887b30ede113c4704f75808e3dd2843c46922f53b6e0778eda9f1b3e347b14f699ed23b6a42cce3d10b13ce60a48f389faf100c4be4e77878e000c14a829b050e165cb39860e86df1c2439b836f0d5538f671e90c51fae3d8c73b90cc9fa31cd4a8b4e3d8cca38f27b4c0f31ed10ef61de80309eb73d8c25d90ca9cc73d6c84b8fd11cc64272820c04b008e407271ece3d080643227c6cf5b0cca3daa7bfcf7f0cca3e321e8c0370b0e10341e84fe585de))) (q (ReplayFast.packedGroup 6 0x14f486a8e3f000a0a9a1bfc65f0ba207ba162c28d002e146428e8291212a02a4a9683f92cfa49d42b3944505890a4628e828d2cfa005c93a87490a3614642b386590e12197c1f6844f0e6e0dfc09583950522607c817444f86460d821f6c5810c0a40421bfc395065a4314a9683f9058b1cb40d8428d802e196414682c5016a10ac9f480b729b65aca162c28d002e146414bd68321290a3600b828d0c725e22146c5190a3a005c162828d015254b414b834fa9b61eda14bc65f0a3a146428d80a92a5a0a5c1a780210bb654341bbc6332e910d3e11d8d10852f02a4a968709052e11e41804297a9b6075a054c471052e02a2146c0170a36146432f828d0f6e536ca9696732e8207e4862428d802e1464384828d2a5a536c180c7c9279d0a36162804d0a32147400b8301218a344411c828c860310dc06587091f020c82162ce63002d0af60c78e56853342b4735818920850a5ea9684772f1e08cc688428d987a0cca141c8db11950a0605a80b72d65026e19682a0812f008413f822a802f146c00b40738bea181c152402b85020a4c30740178cbe00ac25e80170c66075cadb841f0bb1005e2b38073013600aca8c84b102c259f4384865f002e025c762802104fe40bc115427f8bea181c151422b864a0d8204bc09706ae08ac12b92b30e6e513a115c10d02fa08ac05492e4802f159c28c8073005612c40b0967d013606bc00b822b04ae0ebc959422b812204340be827f25ca0c94a8d4017804228c4054810103e64b94042801714721cdc45640738e9214642b3802b02c259f425e865f00e603f47b7822b1d8a197c01584bd02c2159c039851901fa3dbc115967d035d08ae14080fd021a0244a8288592e460a34a3389bd02fa0ebc48740738cbe1464b7c87490ace0b7c01584b102c259f425e809b08a65e2c03980c301f2344416282ef04662af406e97a3054a009404b839f0bea0ddc0f7853d1b6219a444287d5057a2732039c5390cbe1464b7c856700560584b3e84bd013613e403981af02c214642b38749097a114cbc5865f2df207bc29e816905be197c77b97a3157a0c14b02839f0cd208cc443832f249e0c246d892b1139901ceb3e807b05e22af43a480e308a65e2c20082df04223dd40f7853d13e64354334888910be0a0c0a78073069e27520f7c48b03d3435475c818f238500ae14b851904560f04319802b0ace1474065809b0cbe5d241ed81ef03d20134b4189ff0546008412c825304ae1bac500810305323bf40dd95e313e50a662dc89f32bc64354ae28fa5139a277c1d089d4852f1464115865f252e521a146d6b3017508ae11581e901961c24b418e732c021cd43db844b29450a167c9817f20bd08ae2b3809b13fe00ac28c851d0cbe14e42e8853d045602a414b81e9009a06ec142807b027e00b401283dd06020372142c285010906ee2dc89ff21aa06ec40e4285a9a204fc08a83308457159c04d89ff0a7a197c2e885390a32147413381e9009a03e4b1f8d11058a2c9410a82ef046656d406e8e25005200941ee813f2f46435436e8f7506fe113c0748eae83d3159c015851d0196408208dc7b70e8500ae28e809b00565a1c0f486330122159c28c80cb0e12197cba483db2c125a0c0f78a0102361cdc0da41e9a1e6147404d856700562164b43828d012214640658285016e0a64a8d844b0f6e39cc51c806d042a08d411581e9137a040c090c6dd0cbe14e42e884011d4e316429e88e11db6071490c81210f663e141f68faa98b3197c2e8848b21aa470c0c68fbe8533159c38492ed294605f4c6797ea850b026c28e856700562164384950517d202440658285053242bc3074be9a9a20cda42cc7350e7239cc1b7428d8056032c04d87090cbe03f4b7d82812a0a0a342288858851b03f42b3851d0e121cd432d8739023604fcbf5402b81360a3428e96870ace008432f86eb0a7207e4054829725ca27fc29e802a815317e4a38402b9462146428e802b01522fa43968257075e33849954be9812e01344db9880815327fc86a9219004204040548029002e0f7410a8235045616fc5f440a9946200844ff81010152486462c84af036a0ebcb3980d098b327fc3db85bf1472085411a822b17d31b747ba844e9473007c995817c81533e34054909c805700bc013802b07ba05f43db932a946317ccc084a01936e4322146c5190cbe4a5ca43828c93ff28044ff8f6694035e040c7818d1c6d27febbd8e6a851b147404d89ff051a08cc50094672e960d74198945b062a05f2500c5190a3a27fc1198d11051a032c3848a01309259cc3db90f30e124f24995981e9403159c28e873906dd27fe28c85670a3a026cbc7968710b212bc068933b075e5e8a4bac3af036921663e48334902f42c47b581911cdd1fa62db85ad17d114f632f853c8dbf435483f817f1f7d1b7679c8a388b773dac7378185208914f651888168a73105c1fd43cb830a399a04dc74901350c063db961885d7196cc1740d18a720a5c39683dc813714742b3809b096203440958323072a09fc1bb82eb027e06ba13fc12b0e1202440be92e525b656f4302968304fe06d2068c09b01a212c419184bd28ae04ac2b3830106ef197c38483770d5503462588323065a0e5409585670e12034486292e502fa027404b95bd054206d42fa827f8e6e1aaa068c4b1064612f4a2b812b0ace) (q (ReplayFast.packedGroup 6 0x197c17f86b303ee169411b956d0716197c17f8453047e26ac5c18aa10c8a0ed211fc65f19d64f447c486ad281648f20fbc23f065a07dc0f4c48b03d2032a0ddc10d0cb2197cb9798cd08ee11d40be804d0356036c2fc860d13824acc04282ff03d60ca410a95b719b61744200848b0b7243547f6837f0385045e01e80af022e10ac2b081ba822f158408b41d3891602a208bc0af007a045c0ddc65908ea11ec0d5834f0e85045e057803d0a3a146421993e5086617e432c972f08ee01340d580850e861a7434d98812c8e07dc199403d807a02bc0028115acae196423d9529086e02fa01ec567000a13e42b0851d0a361d2401e967d03620ebc1ce81ef019727d44f7956513e500f605786590376032c01e93e8819700143a48567015e14740dd813f005a045c08a81d3009e158406586592042620406a93e518fa11d42fc96470661074e32c839d075e5fec30694348377158406587490a36159c05787090cbe06bc817804d01b206ec22983d31872545a0ddc0050e92159c057865f035e013428c80d90a3640bc2b080cb0cb21c240dd85f90c7611d418087092a2e0f5461c41bb800a1d242b380af03620ebc1ce81af009a147428c80d5010a197c06d82ff0a3640bc2b080cb0cb21c2413787c9098e56dc0dd964d03a60cd20ddc2970cbe174429e81ba84df032c0d780db009a12bca8b8c3d035e013406c881d0d565b64307422b9d7206248e14121a03e46148958f27023705142ed41198bf61dfa057c005015e595c08c81612cfa046cb9b96bb01220434a33897502f9046e08c81612cfa001405796570ace06ba08cc22b0cbe146c13793db05321474057811b0ace5a1c00296b900f65b8c04894670ac2032cb2b870918b206d477b817d0e6e53441088103023237b4a8b812084df1bacb55422b8ace001405796572e6e02fc012822a823715840658749015e0014384839d062209bc14c88e106f20af4228811a857b1c242f986010e6a10f214cc561000a032c2b3851d015e595c810426f8ac2001406585670a3a02bcb2b9737204108ae72781ae83df0a640f78e930302418a0f7c183057902be05781ef097a12ec22941ef815e146c002865f09f2158428e85670e92114c1ed85d103de14e422983db2a4a4d4c27c839d06220ebcbe288ad02e605dcb438c2d12ea08ac19394d10a3e076a115c65f06665d44ba78719091609bc36f40af845616940028749015e12c40b0967d0ace146409584bb097a197c28d84f90a7254842ec86eb0ba24a5c03682312e9217e42fd83c5075255b4b0c9867157a1c645188f4b21b626ac1da8b2f071a29721d4c323073a076c1d798b3006108ae05781612cfa1d242b385190976197c28d84f90a720ea4194822a87530ea405781612cfa1d242b385190976197c28d84f90a7208ae11581ef83de1c62115c12b097a12c438497490b3208ac2fd81f10e6e40bc95988ad316636821d4c0050e9202bc0b0967d0ace146409584bb097a197c28d870909f20e2c196839d0b3224dc1d789750c7622b4c5981b11366113c39a89a9005e1cbc16f989d091648647f383a9172a2e3c31f85748753190c24183a88e5f122c397823f03fa486486d8817172a55945c748178c86120c5bf941716f91cbe042820f01a62af42458fe7076a3d2c90c43b593560ea62ba8b84845712f42bf822b0b3102be05785670a3615844ff874909f21c62057c5610e92159c28c851b000a1c2432f839d06220ebc45683a9064e54841e083b50e6a1edca6880af06f237421dac0050a361d241ce8567075e0ea499586032f8a3b64a6883b48dbf347c84d43c1875e165c6db85fb29a25f1428f817302ee35621d4c0050e920e741d783110ac214641e085670cbe146c38483330dd61b7c95383a90d361cd43db9881015e00b41bc96f703610ea61ce83af01961c2432f9619110a545c17f8c5b07511b7e32f80050e920e741d7831106661bac2b388ad126e158428c80cb0a3a146c38484f903ee07c4397869b0e6a1edcc5d85931352408468887190dbe34e2397c39d06220ccc442832102ee26da054c0a9102d025e04b8ddb1ea90a46148872f030238a26edc18b1cb11c664fa89f313ce27a438c89ee9ba30ebc9a181b3036203740ad8f249a7334e46c88e3303023d3a6c8c17f0316394a69cd03f1cce06147ad4d2d84c6037268fce8503163e0a4d4c3791352183a670c5f50c0a115262ccc5b12e91b7ebaa86650dbd30b64de8dd1088928e6adc83191bc128c686591b5031e3ab2487c18f1d0923861b9839c91b732448a2489993920b8c4e64887856e4402442c39d110a181cbe24885873a0c44c5f97c5289e545c19985fb185a498472848598d5a237a40ec6a70d4a3f323eac18720851ece35c86b717391c6635694188bb70d0400545179a8634c469c8cef1a5a64f426b834116210fb60238de8876b196c39c86592fd50dfe3d890410edd0dde6f68f750edd0b169bf8f53030238da002c56100090a9e28b8cc2852f226438c8ddb1c8e3d0a148c72f1e8d0a36726818b1e9102a6bb68e9703163e6a04bc17f030238ea00bc5f30c0617f419082a0800b005c28c828d097a0014bba8296800b0a4400b828d097a1474b3e851b0a32159c13387090cbe42541bb83ed01521744a9683f9076a0b1439b8097045634440d580f92c0a3dbc66d821506fe) (ReplayFast.packedGroup 6 0x15ba08bc005005a12ec28d865f02ca0c04a90811682cb197ca108164822f00140eb85f30e82146c1d7802d09761cec32f83011c361744319811683af197c002851b005a12f40eb84bb0601075e20f97490ba105962e88300817b26a48fe402d800a05940169679035a398a016c1d702ca056c016813f004a02f407e854d017502f632f802d03ae05940ad813f004a0f04141820d11d607dc05e4283800a0594a93802d2c020f6c1768283096206a41bf4283878205940ad8005005a0f6c176813f004a06a432f834f05050f6e2b181d7800a075c2b742eda7be316cc0541d782ca00140d19679000a14e41e0865f0b7a083421f82ed005a4f7c942960127b6075a176c65f0b7a001417683c182ca056c00287090d924f9c09f85fd2a8107de25c81f6869f083447580ba83ef386c84b41d383ee427a0ddcdd531be48320b2c00502ca271c0dd41658ac6001401684af01f605940dd843f0cbe074c0cf873f291e59e434d87b7041a14e42a383db069e3dbc0ebc3c103ae101c6ea80e7091e20c49cc80cd09161f321a7c00503a6067ca4781bb0cbe0bb61068300857b039c0798efe83a700140dd802d095e10fca93865f036e146c10682ed27b614e407d81650cbe1464180830529763dbc10a840703ae486c6ea80e71ba600d40e941d789163cd20e9c3ed1ba6123c41982bd0edd002e465800a837700b4b4185bd0972197c28d81d3000a549c01681af1cc65414b9b853900f6037c07e88eb29a2075c108834f03761b74200803506ee570a2dec0050ade074e0168005095e158c0e944afaa4e0694b3c960083a700b407d851b02ca001432f81d30a324a5c70d8cf72a0a531c1339165226a420479885bd21f9074e002802d0a32531cb048301058a0a2c4468336824f18dcab9402d805a1534068851b000a549c32f802d041a158ca92873b0d3a0724180901b0609032e07580ed22b900b6093854f0cbe146c01680cb1c36548419b40cb8cbe146c093802d0ac612e4002952701960bfc2a181d703a61b7a1d4c7e12165032e28d8127000a158c27c83a90195049e016851b024e27fc002872309f2032a093c005095e00b428d8165033e1cfc34e8126895f001401687230ade001425785b985da59e2257c0050a3613e44888718824f0cc4a048334805b146c002865f005a4a4c34e8127083e3e3a093c02d0b7e001428d967905da0ebc949869d0a9e12bc2dc834f0752049c0dd45bf800a00b4b3c841b8ade0bb60d28e62805b0bb42a7877b0cbe001462d841b005a146c3e485d10b7e14f46fe45bf8ef6001428d802d0836316c32f87c9110e0e7413385d10a72549c1d48e31250a5e8c0d5865f01c617441d485bf0a3a581436e85c113562802443c65f0ba2549c1d7893f2f461b7c1d4c3a903751f26a93945711c25fac3a0807d1f311dee20d802d000a31f4176854f0a86146c002839d28ae176c36fc65f0ba214f48fd921f21b23afc7e389332455176e963877b0dbe3d5a257d01b0bb5106e25c82ed805a0346002856e805b001401685630f6e1cfc0cf8005005a146c2b187b70e761804301873f034606943e485390cbe131c05084a3110e37645008dd5122227e2016c51b02ca001429c952709f2197c25c841b095e072401681a5033a037439f802901321a74c4082ed047e3e3ca43402d8cbe3444016819f0e7e1d0434e85f30c023e3c38f839d290e0342016cd112a4e197c01693d92bd61744640402d8e12197c1ce802d252e3e3c34e80170e7500b61e3948707ba00b409f8a011baa244450a8a0f0f66246a688d5270cbe0c441ca8f8f19030bfc1804c7d875e316663187410d3a52c2500c40720463ac47db9203243a35bc79449ab9baa26ac500818b1d7a39f47558e8b04360d0420184d729e928067bb8f7d1fae3ec24d5ce4503163d022e0c0e31ce217049ca90cf2186596c77149a988d23c9a4bac48313cd0a36146818102fe38aa488d0811f82061475d43cb87963d3c6c8903e87970f2c6c881811c650f2e1e58f62921f0e341c88a6c9197408c896834123111cf661c833487530ea40c5834e85db508438f85f30e7a1a6c17687b6910f107c2ec85d11c3601b411881db1401221607680f301ce385a40ec4411221205e0c58e86815f02bc85a420d883e176411b96aa83ab0754106479182fe0634833477f8c720a1c30742bd8282052c8004291852240da141c1bb19be0a0c0bf82bc8e5f648c65446eb8c720a8a36fc18b1cb5176e1ce82892d3e0cca258cedb1ed1002e8ae912d2312408c0058f288243456c09080e51e4d002e0728145001510f61a2834122ed10ce80a8feb067a40021e0c48b243d0486090915a876b41fc0c08eb887533a1c75f86651d610dfe66f81bb2f5a0d3e7c38fc70cca3eda180d21b22ca199491442c5851e5d8215ecf870cca3f1a14cc2c50f210a0e66f81bb02fe3eda137c2831196221c8a4423faf8a0e720fbcf8702fe414a0f4cfb31d5a061483941bba532427a08bc39d2ad902be74d818b1f3d00f68a2890f21350016057803d0ace316c08b84bb0962043492b81bb31660014b61817c837719640d583af08f610dc0be4005800a02bc01e8c5b022a19642b3811702c212f425d84b124ae146428d81bb00a6043427c8743036a62cc87d93e50d3a03540be802f1902084c0fb8235065228441e081e883ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eae3958fa9917a4c1c7d2cb951f322eba5a6cb4d117a4c1c7d0cb3119422cd25a6d03b25ee2d327cfc6150c824ba4a1888bd0d0e57527cdc6bf02de155ca3d4f998aaa31ca7c7c62129e53e360b4958c9f0b0e4430a92e900ee3e0e45e8761288d3e06455933711621bfc24b97929eff156cb5a4f7db0b6565cb2949238aaa10a4299892330b53ddebec94db0f9124ae495979a9eeb60a48c687e086735eac19c84cc8ffb082c455933702de14bc29685ef0d261ff27b7c12b02393dae8c686669ed30ce436c4ecb874a3b2a7aec765116a52ca7adc42925aa32827aac4a128b93af6c1b94b28e3b3af475b871d1d293d2632783429e8f039cb6f8f709e8705ec62ed5b318b93d068df900f09a2472279cc4832af53cd69cb92d89e4f515c25f949c8bdb1c142f64c7382de31ca792c49730b13bf69b3949092031a644804ef98b4a2242779c1fd25b13bae35685370b5213344584ced9b2e22aa146c28d19d93b8e8cc92cc9dc30974c224edf8d5a125c4664edba9b6046241bc6c706164e822e1c4110b8620dc2494ed99f3a42cc0bf90669aa7036c6a94051a5c6238c02882f49cdb39b4c214d538cba0bc4a524d199aa63464732817f1c5d39861ce831303da0cca618c6a50d3230c2676cf5d1cc2061481c49e399da278a765d7f11cdb494421d428386020a0c703844e9c6338c48e24e39895a4f8c30681da99db33b4736818d1c713b1685987911f3a3afe25d91c486df0dbc0d94eb984c20c5c0ed4c318d4e30c4be7411b81ca046a159c2b3056e440a757c5f90c0219d2756c5ff1d57182423d45df8a96177a735ce6b22813a3682d8f91030a3a32753c9c108893a6e04d823e9d2f4794816919322ca3244840482180060f1c410448b89162ed4c578bc49d1709fc70180209c5b00d40198e2c92031a9c35289009cfb08ec37c4e7786560082738c6990df139ae85d90e71d963a322e4c5c90b8e0212727ce6b1c9e5baa737c5f90c0219e2735c6552125399e209840f2431340e60388cb1a05396637486aa9ca717ec301867882470534091489d81fa00ac44e4131867e04c2728c9b728ba00c2727c41908ed393608295f29c9716dcab84e47a8d2541271fc14702a63f4a71dc02b2cad38de21495a49c671a6c2604e31a1ae06347e049d78d7e1b044eb46e18dc21aaa715c49f09851fe60a987f89c5307ac19741d5845e075270dc6cf08712fee5a3986117f5385e35694ae9bfb19049358532938b05ec4e24c71874627521adc35b18e10e3e1c7890f14aa0e4c59f438f93be27241c789f49bd31a6c3794de18b9e1bca667c223199d376e54b954d15613766a248b9a9bab09540184dd382e65d9c0f68c6090f71ac433f46138aee184c43d407fa71e01fc57b4dd18d822baa6d0c62d264d36462fc86010cf52dbe59183b916c92ca65e28b6f07722ca26b7cd21193335040c08c989abf2cec0b78baa9ab3420c75e81851f8934e64ef89f3002a275268fc195166a2bb400a8bac9a233e8c83481851d3d3416329973499ef3b441588fea99c7195423f4caf995e426c0758e6a995f03bc0748e8498ef16a44084b7196760ee45794b2b98ee2dd41dc8b2c950b2a145b8970116550bde026805308ed0bd617a82f70109321e12588e485f70be417d808496c70e8c5794acd96c62b344678b1e8f7b1ef445e4373836a0dcc0d74c818c565fca638c35901093126984871511564cdc91c88a898672cec1d28aac840b0acc1024bed80060f1cb088d451bea327469296751a09296e9a3871e8397072c6244a5387e600c20ebc48303ad286630a92f32ad5280630a92fa93571854b64956a9353489415782b31de524ce7d38ea5030a41aa390c7211f0d24a637a99371c9523ce046803a91d710244be4817902e3e1a465c1092bc1221e215952c90531ab4a18400981da002201dc0f1007507d6a3681f48da70524369480f8e065f4229ac09f0a691fa632a95d88fc3186441447d58a8a23ca22bc14108ad1f3611b8d5e8f9319549f445cb8eae32ba0b0c5cb02c10f0e0268c8686fb0df41e147b7828e622a3bfc6b72b59081e10e82068ef7013c63847198c7e565236fc70d18650f0667183c11a811b762d38aee895f59a425745c181de03c48ad45bf8736595a2dec2a9076516e619f833d1fd1151e34c8697095f1dfc947445188565aca203c60d03b62702200d2171d6e11048fb43ed94b60ee45294295852a4a5403d81fa87b70f6c4948a0d0ab6286a1edca25145e155450c402d8fd200b2168c3c700060b441668450878305fc690437f93ee0d3e4f5855713d10bc617882ef01090c068e0907d0306434a176c2ed06023d9c0c18f5286030bb40c687d485db3e5c856817f20c50b6e0a781431ff50a0e83e8fbd02fe434a106cce1089e17dc304845483ef36e40c18d2083eb543c1098313065d075e8658fb303163ab20b0c1f52a71045e309861914c9034686b8ebb03024202016d61517d90016068802d000a16e2016c005005a0594002802d097a12ec0fb851b022e197c0b0952705fe5becb02828f03ae5d7cab6873a83af001401695bf097a12ec0fb851b022e0584b0284af01fa14647b785392a0a06ec0eb921b210240b489a8f312326123416d41f7805a0014adf84bd097614e46ec81d7a43640b4913920923f2118440740d1805a12ec06841658976) (ReplayFast.packedGroup 6 0x1af61c8880526d61d9445b98590a6e2f5cabb8c1484b70e440ba825b1712193435e85591ba20e449338aa48d7b2b1467c8b0c84b7096c2f885458a8a2a9a2f8c3910dea21522a2c55b0c9a1afc1c8824b074a499c4b388c1117a493c46797c7163a247c68b8afe8957156418583a324fd122631085f084b70e4435f8b8b25422a8a0bac175167e05d45e7817509562c5c0ba825b09562d549c79843117a493c9c7958d25ca127c0b4945109122944487801515091226306865705e64f0c70d425b82ea2cfc1d98175179e12ac58b84ab04b62e549c798430ab623046e58545084a61ec308958d25ca1834244466395ee26845e0448982d2156c35f8425087e259c24488c10716243cc3f976703f22ee22a2d4671709096e54a801515b105d62a2817504b656342a192e50bf218343318b4116662cbc75e8b308ccf1ab4483454584b656342a192e528ce12ac2fc860d0cc60654599854528ce2cba331c38b071e5d9c49781ed09591516310984b167a3dfc598425b84b612ac62084dd95d600545d0442fa8ae29ba12dc4dd095606520bac6570e1618ac96d842f0a8a244c352971508b6096ca20806902e91376255839125ca127ca3384dd0c9a156c33186212d6a25ac70d4663b1362e0a26ec39109ba52cc4558d9715d113765ea801515f513665648015151d12ae3ab89ba89130e9473643e38d5a093a1f0cac3157e0054546424f87223b8a0bcc3e302f22cfc1f0824f183a30fc6288f9910ae4dac2448ad72af2549a244c16f10fe2c9a127cba312da093a243c85726d6366a127cbaf1782093c5ca43e1967e2e8c5e3848707c2586434d92db17822e545e58b850c7e16b4c2d861709063daa1f0cabd28ce0f82243cba3178e1d34a4798e30c7a18044528005090e15141f0c70517822e545588af7170a15e412582010c2e10943b992df25b105e61f1817909122ccc25583e1184e2f1426c8ac7281e549a26cc6ad04962c4c1d088e489571d34a938b9f072218545cc8b9d17122a94575816f08520c2cafc4489966612245cf83e187222e7431f8b9d17122e844a4894d07c105e61f181790956136459d8615166a2cf442c8b3089b31d34a9384cd96722b745988a971f420804c6c44ab9676122425596190d362ce496d8b3d16621db459744ab967a2b7454b8dc7167105e61f1817909b213345e28b9117560e442558f98899b0e4430a84cd0d5a631445993670cc62e3c31f84dc8cc7328c2d8d85b175113761c886ad318a22cc9b386b90c2a2e2c5c787fd0b5a5594267859e899b18541c88b9319462eb20bcc3e309b213742d896190d364b6c1c88bc50d5a1bfc5de8b9115e62e0432483e70a864b94185923d24623bac8d788b1176a0e740bc84cc8b630e445e28aad15e6519c4648b8089bb136426e80050b62586434d92db0cc60e4435698c5115649bc459882711624b6cac6854302d21304a3783c703822e3c3bc8b7e8cc718541c88b931706120ca5988b3104e150c9e096ca8b631b1c1c8830b0c2a1bfc23386ad318a22c4455958d24de05a4467836703822aaa233cb93155e2efc12583a108ce233a26ec39115d22bc457a86ad30b6565cc6244d98e9a549ca47839f091213645c88af306161f1c5d544d98e9a523c1cf8391294225842d2834d09b21374ad08b1b10dd13761c884dd06161f1c5d444dd8c2a328c58e44d987222e3c5748347154512263a689ba890f5abc2b643e387c6121c5d243e18c2a1ab42d686b7318a15d445988b126ce219c42f97af0b3e199cbd586d704320f8424487da890f0f8c5d183e3090e13645ae8b4b16b2185498544d9890e0e445c48c491731121e5998487173e1af41c8958d02d23e7c1d18aea890f0e4461b958d02d2346c58883a31f3d093e1f386490d8615e424b855508523e644298851105e4d9c41e846f08d62484ad084d909ba198c24385b12dea25a44078783049e031a1f1c7d507c62f3a27dcca109571d9445a94bc87c71f545e48b41072212ac1f184fb132618546518f7d18a9264e30a8ca3189d13ee25584fa8edb120c38c44fb87220f8cac6854325ca48c43ac8f3087c7185486686ff183626544c98c210d861ab42d68575041622cc458936710ce217c26697af0b3e199cbd586d70616086c1f180f309f61db2255c4ab0722185460f8391181a125c0b7956b00ce22ac99b85310bde219458549bb8a861b8628d856889572e5c1c88bc307ce1c2c000958d0a864b9424f851b286648c471595bf13760e74191832d0956521c3708568895718342fc84ab28ce391cb3982a100de0b7c71c81fd25b221bc96f8761111214dc29d8bf0937746c48d684d1200d1f5679c8bc71e722cfc86687d518161afc7d547d5972a156c97b88c1105e4d9c5e083e7196a566496c88dd0b4a07f43ea9887121d1f563ea94872e462fbc4dd81748fab0e748d887d517093ce679c8b3b1e722ce45988cb50b4a3ef41c7948720e93ce61c88f391f6e2eac5b188549f6f0e448668fb71f7b4bdc45e8b1b8ec255aa57fcb1d16362bfcaba8cb49f6f335c5c54f399e72150c97292311722156c5de83e7240d3ce61c886bf2b1a519c0b48f9f07462ba45738f3915e1310662183b916312c5e58b8c409f6722ac6cb8aea9f632dbc62a4faf98420ee45854f31a412489c26b8469205a069c7984c1f99462ec25aacb55183d)) (q (ReplayFast.packedGroup 6 0x6bc0868534856b197406d933f2dd21824bcb86090cba5d8c06d81af2b7e5504aa189c1306201e47309769052d05e66298b2118ad05d693a88c5179e2e8c5588baf074a25ba08cc0c502ea1c2432c81790e9e4d2417b95270d3a1a6421a811908ce0ad424486ad167215e43a787750e121bfc5998add165e2a5c59a86210c96125c21384cd10de4c1c4128761130648fcbb5820b14aa09041c581890c5a34146d08f2703ea52dc6d682f9086e01042eb9723078e3a9c28c8018899b5c5c3ff84d9166d12263ba8b3c88cf1d3c20dd333083615a208cc7c908564a04b6893d529b638ec08c44358e9e4ccc21a81ab2ee50ad60bc874f26660e7c9a486b32a4e1dd493a8451056a1ab41c88467297a22ac244926f119e2a92244c30b072222ac7c0926f119e2a9a233ca89190e2bb215ac391155e2e0c5d68bbf233212220bcc45102f21dd423383b12c321acc59c8b3b167a2cbc21d86ad0569119e0bc877516762b7459e8b2f152e1ab49ee88b326ce60a459c417987221dd493a845102f20ec4b0c86b3099a2e843568b9f08ce2e72266d6190d660ec43ba84cd09f5119e23398c4899b0e4426694b3116622ac9b393371e4a2eac21d8ba889f70e445e2956b11564cdc5c18f251759114632c95290a9a255c9f480d929b611420bcc39102f22e845758aa511922de20bcc1790d5a0e442668621041622ac99b926f1e4a2a9c4678aec899b1ae4356839117022b9c5bd98c506163e020bccbc50c2a0e4437f8b83155e2bd45d68f25049619141d0842710a6466443b417582f20314266817489b31694b2744cd86ca06520bcc0c502ea05e41b2927509f62cca1b2c75706da0d920bcc0c502ea49d40bc836d09ba347ca268f9b07462bd21b6c0db2dd20bdc3ab898d1c9e22e417a436585ee263428d8cc92afe173c65c41798dea0ecc1c8836d06ca05e49f684d90496193c03b958b0c362c3a1b2d27506c90db617b8757131a3324934436587660e441b285f11a3d0d9617b8757131a33241ce91c9234a155c548417987222a9403b862116f105d60bc81751681093e1788c1882eb05e44e180c5174a49d40ba9763170e093c5d84175956649d41258af90d8e0e840ba4179818a05e459d927515e60c2c1d18bab06da2e7a089c11302f905e60628179166649d43208365117a1d8459a834328922cbc9f68b3686cb19042664179a4ea19040bc83911f6618541c8871682f31afc1b28cd72ec6096c0bc45458d6a1afc5af44fb966a513459e44cda0762cd2244c24b0c961222233c8b326ce10ee31f85ad2f5e167c0fe83df0ced0f8e28d940686cb0e441b28aad1abe2eac619987108750d961c886150c8201dc66b8aa6849f125c7ae985882f30e440bc8bb1170e125c0b788cd00ce1a1c1b3417987223e6c5d58b7b0f7a4ba20bac1750722125c0b7806706d105d65d58f85176103160bc80c50e9e4d24a9386b302ea2cfc5d18ab1172a2bdc79b8bc10ca2080498e886f260e493c7d28f8d10fd05d63a79333073e4d2435995270e96194c0ba8b3307222a945758b9d09f60e445c48aa506ca0f8c5bc41758e9e4ccc1cf95270e96194c1278467099a125c1c8816f02ea10a42aa89890bc6496a0bac39115462ba45c7817509f75fe415c4467966a0e445c58aa715da13ec5d4424f8e9e4d2434d95270e964b6c1278b3116722a5c56e8b3d165e080435692d9056b5fdc437424fa6921a6c96d874f26660e7c35995270e960ad41c883650d5a093c2bc846715ce2a8427dc2011e6a233a233c3910c424b341058a8911560c2c9378f8d06cd093e555824f16fd0d9637f8af51706188423342b5a5b605d61c88aa315d22e4c5bb824b06161ab47c740c582f205d406282b5179e0d9459f44ab87ce15e424b92bb130a3d6c42980c304824d9c77982dc86cb2ebc5d18c0b172a568c63942b58cae05d415a836516ca2d845ab8ca10eca22d44e1853709f62dac5b986270b8a35c21b2cb3516664d1459842b5856a12ac5d293b1032a0e445cb8ca10eca22d4c61853714de0d945dd44ab856a05d45d842b587220ad40b78545171212ac5754545872205bc42a944d11160e8c3b298c315ea293c3ab971086cb1714a5442b582ea2e2c5cc8d1f04b6610c45e8761249e0e441b2853714c625445d3425b87462bb2062c0c5167e03140bc817504b62b6c6228c2318ae3e640b7885726d621fc596425b84b6302c5d186bf172a3e643b288c312ce2ac212dcc0b18562b3c35f8fa912cd03160bc8175018a096c15a8b6516c22d5c5b989c309f50ad659a82b516962a6c2ac930b261a373430d8b4314ae49545ad42b5b09651349388b5284b7096c15a85451749170e34786890d2217b4298454587222e5c6508765116a630c29b8bcd0d5a620cc468a6e856b096c0ba8fb084b70e4412d8c49056a301455d86ad04960e9447242b587221afc2ab944d24ce2afa12dc39102ea2e2c2a28ac500ee363c310861b14f22f6492a8c24818b05e40ba865f0da2096c35e8a9f16ca2d845ab86510aaa10a465088530eca20bc9b388b5138614dc59c857907ce568496c949b08d6087415a80c5123e170a35ec25b1666096cc2581751699096e0ba825b174a0e4435e86c31f321d9445a98c30a6e29bc4a88bba8d870e445918ad1119e200c9b38713189d1af66068ac3092e05bc35e887f1615) (q (ReplayFast.packedGroup 6 0xe4c53143a5927e2e2a03fd85b17c9015e03f8bcf074a010402b807f17460c44b9d81690a4e302c24b8e3717290e9603f8bcf17462ac43318b94871b2ac41d38af6824f1ab4c20407f80ae01041c683a50081015e0208127008201fc02b8bb0823318ac22d4057862205ecaa59777172e5fd45c38ab314de110c0ca8425023219441218bc910d626040ee8057177511be1f3882f26ce11bcc0b92d8890f533453144678c422972221c38b0726110a228c5550e06192425543a5972e2e946508765116a51245dd8c93299a29ba1c6c3a508a2297c5c48393071911462148c490c9a0e4ca128a60874b5114bbb839f075605a41d28559265e4cd21d2cb8912de2a8a03fc04106220e9403f43d7a99652f4a598a7280ff01fc21b83d707160e4c531844391d2256221bc93717310f5e97b88bd0ec224dca658a62874b0104bbb817b288a0e7c6498b9917162e9c35f855b0c361ac4a4b438da996125c35f85570b110ad60bd8c2912b1049e49b8bae80ff24dc5c54079aa0a01e41b7404180fe010c0208283024e497c3a4865910261d041cf95270eea5ac4ab996590c220e2c59c8b3d16762cd456e8a55165e2a5c7ff8703084e090c3eb428380822d040208b33050601fc02180412c1a4d745978a55014e55242a792cb166a17cc2ab83d6850701045998041168201fcb06807f0eaa0104021954908862cec59a84db165d044ec0981132e790106021807f00825ac43a4952710260a0c093925f173229845528b79173e0e3417183a485071d2432c88130e820e7ca938775024e497c141816f056a0e345348a6b148e293cc198a66856b05bc15a84371e4a215c9b5893d28de293a21bcb8115ce2a84b998b7e856b29ac5c1845117890a0e3a495270eea5ac421b8aed154e2ea45d6925f2e662eaa020c04300fe0ad414187550c526174020819485070ad41418ba4874b091cbc287cf266e49bc88e4283856a01fc02183a512c60a0caf5935d179229bc2288b86874b01fc15a83a488a31864123816f1e4a109c0538660856b01fc92f807f056a010a1ebc8011d6d0ad6141960d056a0f5c221c6350aa224e4bc4965729b611da1ebc16f173e2de4530864105f3109c668838d01890ad6b06854f056a18d449c978905f2563a15ac54f0506155c0b783d717020ad453480a720fa5cdc38e43d78c82335a134c269155901066d6823b05ee0102141d275050501066d688b9131a173c63d80410fd10a0e141925f07da110a17cc3d70b7e0be2221cbc507722c7a21bc38d14c50e6e1c6983a86d30b8c552426984d22aba141d5490a9e0a0c965863706d217e499f43698cbe63a417f916485f349ec23b42838ea6552468f404380fe010c14187492a4e2ce417c836924be2d445ae8a9d15c6080496c886f260e32821b4d6b116690be60028749113d0a0e021807f24be2cec03f804316620fb417c828326ba0da2141c07f00862cc417c83ed06d22d040218b33008615142ac86430e5622f498388c110ce21a403f958f0852153c38384970a6605a459e839b0506295421b8b368507559ca61869b0ace0a0a21bc6190d5e16dcc53861284ef1864171824304ed0e6e1cd958e86d310a4321836916e62d245b084831942214c433844312f62daa1b4c6430ab2151439588c106d2219c214864316862d7c241897b08862d6a1b4c5450ab2190c39588bd260e125c9898b2e85f32cd4598946716822ccc59784832af62ce2021c07f00861d24a9396b10a9e55cc92f81272cb217cc308838b0e820e7c2b4800530ca2eac0b782f906d2200c402880f0eca3e6461b42f9848e092c52541d78c521d5438f404380fe497c02181d707da2ca20ebd25f0a9e59440eb935d27b24b2c2fc83ed25ca2f1435a8b91086e0be4aa74437802a2c7a0ebd25f0ea6075a17cc64d118222f49838cd517ce29fc62385772efd075e5b88bc4808701fc2a782f92ca20fb40eb92cb0bf24b9402141d787da153cb2881d700873ebc021843687db153c3a986e080870ee4321965116de05bc21483ed00863e6458c44378c8631546218a8702de10a40218f9883af1d4c2a796510e0e617c2ef849f28ce5cdc7d78bcd077210dc261856703ae2c0a21bc00106461b3c35543a58ea6065217cc07f074a10dc2a796510dc20be221bc54f2ca21d4c17cc2f917122e640b784290ab219045d08a61304a230445e924f12610be617c855b25ee22f49838c731a3d0e96c2f936d02d21d4c3ef84dd05f24b94211864125ee230445e924f126243821b6c6b50d822c5217cd89917250ad61c5838d2a3229a208ccb9714de120c33540c58d06170a03fc119167e031403f82f92c321a6c06d952708ee398ca6d8daf05690be608c80c500fe49d422888c517462ac45d78b85090e3c920bcc65531b65a0c75541758892317a03fc0c5023249d40ba8b2b02f205bc03f8ba282eb0be40e381c902ea1b4413c836d0a361974bb180db24ea4cfc2a996e908ee1824306843721160104a6d976901060e9421a8baf0106146c368816f08ce1a6c26084c50aca1bec194832b2c76243c9c2905d1da63f24832905f209241844428cdf008a051c667446782de146c37c86f30aca1324194832b2c76243c8314435ab7e550c34d84c4874b1f740cf820f12a50be60ba851b056b036c93a82f7267e154c23b856b056a536c34d84c52b7e) (ReplayFast.packedGroup 6 0x14ce95786a930d514160d1844c89f756e43ee444d8d9a4d4219dc0fd0676113226ec1851f2d136e63e8040899b06147dc44c9848e1c14bce44ab830a41ea02bc04100ae1d241d787410be655ca24acbcb167e0ee457b446f8a7211ba1c6c38d179d123e5de82011559121e0208057075e1d24b3c445db1d22eaa1d3c3a715d9110e89b91971e66046c8184437892e37f208ac11515410fee52783a7148d0dbe1b785590aae300a1b7cc090ab6309a1b6d09b20a206047424365845a4e1213bc75d14e104565c383a715cd015e020805703ca1dd41d796790e9e511413b8115057755e457b8bc1179629b455882758b5a3dd208ac04100ae07941d796790e9e511413b959b0d321acc49f86ff288a59e43a78775057604545238aad155e2a945448aab0726532c2d6894b0d5a125c45894ab10be3da208ad4452cf21d3c32c87750e1a09d41b2842b110e045430783df25661844318838b09161c5cacb98a886cb192c2bc948506ca1ab438888b326ce219c1b68a6909562e021b6c5ad30521f8452743658dfe2f145358b83072610da13acbbf177a299c30a839305c6090ca65897f11662ecc3e88275308e07749298b7e85772eac5d68443175216b431f98e90ae9045644381151db50796020805703ca0fec17b836f057611741b28f43179e2e8c5368b85175e029c2ab84971d424c4c1c688530eca4b8cbac87d111860b7c1c598d120750d961b28bcf06da0eac1cf82f706de2e8c558864f24ea2ebc2ab84970e6622f49839313170a11762a6973887f7010402b81e507f609dc17f93d108ba121c020805703ca0fec13b845d073e2f1c57b8bc1156229b444092c511824ca2243cf4317460e345d78557229511760f28bce886f029c213892c87f751141d58bcf0a0a346ca22839f19264b9c4609367178e2bdc5dc8bc12e1a2ac215dc6552cae4a0440042ab8af2192c3e941e580ae01040f282ab05760fec22e82f706de136c21b43fb8082015c243827709b60fea243c041056b5114bbb819f0ae20ad42b7445d81b6238c99f903525523aba15dc2ab03290ad61ca84bb24ca516c0f9969e8557015c15a836500ae010415d80570082133415583fb926e0fea15ac1e500ae0d9402082bb056a1bfc5e48ab314de18543228393048649d45d8848708ba1f3c3e888b304161a0c43c93ed17f11176c23845c890f090c3228615177615dc29b88b30fa611761f18b86856b0104a228c932eee05ec0cf8169174a2ec45e48ab3092e132443793072ed6271c5c341e580820c4402b81e5056a1d6417b836f090e31ac22e92e311c65d8cbac97f52e764cfc339838b02d2108c4e081d10d9e544ca278495091e2bb45d68ba911462e9a243c04100ae079415a875905ee0dbc24384db89b62abca268aa489b70db432784db1742298457586ad3129136e2ab944d0ed213661c98a6a890f1d6421bc2f706de0db421b9275154d10de327927508862bb45318bad074e188c414436faeee269c1b742b58082015c3ab84cd056a09de1d580db25c609dc47142b58eae015c02082b5055714141558b9f14d21afc2ab83930ed10aae30a82ab117a1d84a24871707262984532834327da2972155d82105550ad63ab82b507f72bb45539329117a1d8424342b5aa963d0ca42839f05ee0ad41c58717115648e421b86bf25d20fea266d44519265ddc1cf83ab02d2346c28284cd25ce22f4c1187611bb11336bbb817b288a0eac1cf8c9315da2a9c5d58ba72b5e23049b3970d1751079602b81e50329123eacf83d686df19543868257072a5ddc316931b1ba50796020875703ca0aee1d580db25c6238ca2282778ba608b49c2836e83cb1d5c02084cd32862f24559861508be19145378393048655ac4d588b30fa24b149b38867308e09dc42698930cd21044247883310621eec9cc968b057607942c284c8899b1d5c6498ab317922eec26495972891132657c8bc32e1a2eea1b6c6bf06d912ae12187d287f72bcc9948aac85572bac9948aa480af010402b8861075e24fc155944507f6549c62c933302d22e8c244cbc717962f045d78497124612221fdcba30e9e2f1c49f83af288a21845e58baf092e2f0431f84ab0cb609749a1816907f62e52255c5ad127e1d3c5d782ff27a212242aa83e722ce54ac8aa44898b5a2b0453b87e111124b7cc148b0888df4dcc1fe43fb8852155423788530a650aae02b8041075e24fc43082ab2c32549c99d93430d661d3c1c58169288a0fec2448ba1281e52f445593371166219c9b38615171210a42978b9d074b190c1d24489891252f4455933719422e443568497297a22c437f88ab266e1d442f593a11942217c4599367171e60fc574448989562f121fdcb990e9e2eac1c58bad0d5a631445993670b622e2a1d2c5ad2b090aae02b8041075e21841d2944509124ccc1559445099251141fd448990c212243a7886107f613265348b91155a15546e643fb8c2a0fec255c615172629ac1c98ca285570aac5cf4489a81e0aae5d08b890d5a610445988670c2a2a945ce894b0556203a1fdc6ad11be1854356871111664d9c5518b8f30522ba21d2c93f17320ebc49f9445074a3164999817305fe2eac00298e922be45a426884cf1fe2456409f808107f50e9649f874f175624fc1d7944508860e9432198e9091215d42d68ba8891324fc4308bac8887)))) (q (q (ReplayFast.packedGroup 6 0x1d343a987c10d3217f435285810a823a6c09589d1035a13c4b4d8475180e0f6c50589fb143e120c6f9492d8652252244dc89b12a11c0e4a485710e9a1d5c3e086990d4a1c0c1948e712ba60cb451d85a3187624b44b5801b130256fa4b5c6a50c0a15044c6800300721a642fe858100ba13c44a6969b26ae11d43ce83db12d5168e4bf85a31a7926360018409081637ba106c003078e1a6416284bb041926266c08d0f030634ba4c1c237065d23de4d388f69303023c27685531869063e0c78d3c925b24b44b1496d800600e49ff908d044a58723e0c51b0d3e24043e08565125e153c4b6492f8d321bdc37986a509e624bc276496d8f8215942fe93e703c91f064a487c100060f1c34c85fd0d4a181c353857f0bea16042b887530eae1d34000896d09e613b4278898106ae154c61a83f70df2397c03e832b065206a4c5082a514420b74183838f0dea39aa4c0c9490d4a1a644b684f1003613b43e086070c220ca473893b5186925fe0a981511a6125be6a18d230302326a4b6c5710e9a1d4c0f2496b9a86340c69149639a9a35fa497d41f19091f0628d869f0f82252451d96090a9a2402344ce05129a1a223e0c69f125e1f042b289008f831a7c480892f0e9a1d4c3e08e710a9a5a0c2a98c3512711f0649789490e9a1d4c3688003078e1604376832b0a9a5a0c2a9893907fa0fdc26587e700fa628400d832901823814043826712b2258c69e8d452bca34ac27e87c103cd258e0a88d1d030636d24acd60300060f1cb0880390dbe34f46a28d3b1952039cbe646dfac06000c01c80590dbe249c3c189539bfe37bcb318cbc92731a9434c893892a334f40a38cee8d13017400183c72c2200e4bab8def29d21a224a6c049008e33c24a4c6a500060f1c684492f8d3217f435293e70de61bdc11e857101f6058c49789af127313b40f2418f992a063c6da492fae0e5834060492d843e08646a54611ac46184464181891a15248e31b8724924305bc597427d83da09f463041f783ee35020c8cec1032238521f2d01b07c9244e245981c921f01bc03698968957351c674817f0316349c3368c9e877b3ad42558fba85d304ac1de9426801b0034174487f873a08fc188973b1a5911161ce823f317e111222bd4c508ad10ce219833f10fd072e2c381ca91d308a410d822121bd239e0c08e7a919326dc26144cd9d66133483c4791abfe320c699819119990e661cc86651d45100e8f191dd0daa45d21f5c40307d650e4248443da24a10f480a471d9db21e4438e8f6c8a6f14dc76e483390664342463c67d2a6219ea45ccbfb17f9229669e8d1d0302325244fd2a307ed223e36584ef09e2014c66e88e69117274c1c448878fce21c44768419007d221651c817700611076b22841d11d916260b985892c89220628784ee8e171c2c0ca487f868a444243cc3ab10ef09749bd486dae1619f23f4c54d30351db63f4819f02ee56e41c0869d0ed91fa627780530fd121ae2a69682904b20947f990030682444a40ccf931d1e062c85447918f22061c82347bd893a51cc277472f88ca3cb238ec1831ead1b863ca871c8b771b8440c43bf8e5e34ba04bc0970b750a6e14d96690f7a0efc018411b823646421f0c3e1153121664d4914f220e0adc77f48578a1215c242ad1591dfe454c030905290a317ec9c4484d8caa5ba433d483db05619f2419c1811d6520a620491f48fd355843f4480581fa2012412cff3067e0cf47f0480f807200dc878480586765da2111c22307a1200624e84c12e0a13ba08dcf2f22c240a408d91328897112cbbc45b9a17a16e47fd47ffa2de45147888e93040b089410247e989e21aa454147338e6641523efd16f20aa0624744445ba6a6116c4e583888fb74df4a20937a85cf03bc17347d788821f92222c26308891f5673c8f790316423a3e7c3f709dd1f1e38697dc8b6316c472e47bd850e0a6c30747b799d62f123b9c40f04890bde17b8a5308ed1db6277805315011da6073875d88ca3dc226ece9309ba418a140c453137a0a02399cfcb1daa414408d904e8e3b094c36982a08e171ad4b5b4707808e1eda381c28f10da39f41f246fba172060474f46378c6e18d4b9b44e38a1215aa26fc4e309bd02f605e846108ca3c8a348c1b5036604f444744138daa5f32206c6910826484c20691ee8dc31b8471a81811ea11b860c5817f1ca916c62d88e2703023d122d8c18b02fe3922142c5b105091b7e9ce876f09fe01240228eec8d23103c34846d3a5160b4a0a5c6d31ac6052a36bc2130422009c03d80dc8c27184c85546c782a238fa2f8c5f11fa91b0e23c92ae84cb0374132964c8d7b2cc45c983b915d119de04886768297052c85046b999b20a820a5c14b029e3d92348c409082247ca344d6ad2f9a102c8f846838442088c78444138816104c8f845ed8bda450a2dfc5bf215519de3ee8a81027a05f2335d0a720b605fc7c8466995ee2bb45748c4915f1198e2328f468c6318c47af814d2155198602480451dd118c60a881491f290a1614290a88c275ffc8304611ac4634ca2f8cf3b031639022f6d16d20123c3c08d91148bbf103c46345d387f629ba2e1c9291d1916fe7ca818b1d2116c62d88183031a3d3a2d8d03f030e3d8a2c4c50d093a1b2c27681770dbd1616b479245035211322bac49d30d65f4a2a2c40f124d14de761817f1da5) (q (ReplayFast.packedGroup 6 0xc6fa8009193900ee6a28df51c1a00ec661405d837a20840008003078e1a64352857f0b02226c2b884f100b607140a883570aa60ff4603805d13f6282c50e990f02220f2465e8cbb04e6330202ec5710b021a9434c84f100b600040de81c502a20d5c2a983fd180e226c02e898d031e0a840df98f306ee09c469488e903c50ddec7981350d4e08e4a7641bf8b021a9434c84f106ae154c1fe8003078e10840c78c072bbe160c0868031010e226c02e898d007215fc1e88271037e4a9c1bb87f90f061a221e8c3570202160c2c0810d0062021c4c68003078e15fc195815f255638f494482150dbd0a8609a857f0ba21d3c0f241519136181c3538387071e05420e2c6a50d3213c444d805d131a04d400180390c0e15fc2fa85830b0209fc0399627065643044a687710ebe1dbc9cc87b1054204341ab80310aa6021c1fe8c070a2e0714344818f082609c2150c57f026a09fcb1386070bea160c8608771129a017430883d0837b000409a805b147615c40de801b02aa153404782a1077f58143bd42a18036023c2a986a70afe160c150832f077e07ec03d80c0877f1a9c19781dd00ca1a9c19781f302aa042c3b582670b4611642a9801b010e263400183c70b0616044c483f7084224641fe84cb041e580c4b686df077d0fde09a857f0ba230d43a789388543042c34c86a50c0e17d42c0832b053e030403e83f709da60c20dec05b1476153437b4065826a15fc4f789f513da31dc4f94001826a15fc2b8857300b6019400d8329010e0cb4000835701c606f4b1395bf09960a846948e048d1337d4706966319850a862d1898d0542124c09a80030afe011465e8cb1137232aa249c98d000600e43af89272732254a150c003007238046618045124d06f619686070bea0a8447b40018b46006c09a86990bfa181430386a70afe02840de962719ea1dc424981ad01ae1d0c1c4823f0002099c37a8d151a6a5f246464493800622946f780091929078e0018039078e249c02481e32b9906f630385f50036181405081ad1d3501962b886a50d3213c444d805b0ae6263409a857f0b061604032810d06ae0ca40188553010e0ff460381bd2c4e34a428b87710dbd06f62c1858100ca04340188087026a1a642fe86070bea06f433c87590e86026c47041bd8b021a9434c84f106ae154c1fe8c072bbe0ca444d805d131a000c01c832d12c6249c61d86df1a79019644d805d131a04d400180390afe1a24b1383291a5225343b880650ede2fb441c87b10eee197c3be81bd1a76320c22084928efb226c02e80030072019442588a512de249c1e699088eef15fc09a96271a521dc42458bec8d13226c4c680030bfa17d419486890cf21ddc6a28df51a4a614c64e4777826a15fc24546898d4a1a64278889b00ba000c01c8581065a5a6c4b195df180e1d7c49387971a7a33f44658d1c8ae715c402d8a3b0ae6153416245738652168c19689630ae6006c04785530036021c085815508b2263409a800300721a642fe85f50b061ddc33c8759027e586426582130d111dde35386a50d325f3c09a8003007215fc2e88c3b186a1d3cb0184ed12720f6c9ac8d428d13580c36f89271a7915ce19683290dee1a9434c84f11136258c09a85fd0bea06bc2b98e732c021d640d881e50cf20b3c4b54573887e1a9434c84f11136258c22c898d000600e42fe86a70d3e160422f93e92d364f3c04193e1129a1a243af97570ae61e5c69d8cfb1bde53a446546f7ad0606ba2e6c1350bfa15fc2fa867b0ba234346d58bc489e704d42fe857f0bea0b1433d85d11a1a2f141948daa83c764646bc41358a3604d42798053009e1f042e641358a36078c09a86990dee1a7c48087770aca04d23bbc1350d321bcc49785fd27ce181409a8c85283e11d43e08c3108151bde2b286f68ee31dc4114821d1ac91dc66d4821b1af11dae13f81f32c12021405889b28b0f00144f841358a3604d2205c3db1c1d022e00180391b6a344c3818c8b1aa236046b3840b04da012404545159206259222cc0591a7603cc69741358d3204d437b8e710a2a1f043a985a50d4e0cbc0ee857f13ea20444f643d1800600e43b59359272a34ec685877d1905054600183c71a6664a464587771a2504d628a8949065604d4039898d0f821b4400180390b0615c43a986ed2b8238140a8835701c6161cb01877111361c0c02789a7071d05460398003078e18142fa84590f82181c3538387071e34ccc948dbd1aa21c0c02c88d507a104d64a481e3026a04342a693a2826b15c437687530c0e1454353838712920cac3688003007217d42c195c1026a0a7cb2b838f0962580c6d98dbd1b0235443818665199d04d637685831292570409a832b0f821b4400183c70afe160407e854d2c125a0c05d89430aa6021c21083fd099625642c381511a76350c6bd88d91951161e2a980030afe37bc6ab8dff1c0232f42c388d988ca283a381cd3302a236d22e6cc0711b114564c687c100061a7c2b887570e9a2524381892d1ce2574c28a810d06ae26cc4808543010e154c61a88ed07b637cc6f38e21193514564a4892d1ce20cb42d187030ae225442e68419000618143a687c10bfa1a942a0851508ea0f6c6f98c9b1b4e3574110800892a325244968e710ae21c0c4a8496392c6353410f8d4e92a3181c2fa87572ba6000c1e3860508b2) (ReplayFast.packedGroup 6 0xe0c0d997c52c92183422242eb85d62e4c2aa8ba0877f1ab4c2088b110be22cc43386152aca252c38c8c692f56012410c848d049d0edeab5944907260e445b3945714b10d5e21386150dfe6104466947711650d2e052815086731ab4c2088b110be1bfc31f85ad0672252a138c6b704e10bae21394610a5e1d9445a956b07262edca2b8a6a849f054c2a240a5814a27c400082a1093a591436583bf289e2f1c126c1c517922e045798b3b19da52ca052c00106ae12d41df80a5049a1b2ca2789f713ea19044ea89df07463624a2589c90d62515c4f6424d896a150c17583bf13ed044e985805913f102961ab84b5077e150c0f2812d11da1b2c9a88377025e0f0c0528113049a2ebc9c786410ab205bc57b86c1318e0c2c90288a711fa22fc120838f0fda2e546ed834b07e207f4127424d896a1b2c1bb8b3e822712d41df81e50d9604b41bb854311da047c30a8113072201dcab588ab116a4cdc9378d970f522bb41c8855902de24ac0cb8ae715d22a241cf80a707e2354c5274113966a1564089956b28920f941c74113915648e456e8b31265256bc54b839f267e5cf404f8112814b12d40f2812f07862ec45e784b503ca1b2c1bb89c311da0f7c265811f076e22cc45588b5105e4cdc93787a9079205bc0cb819301d225dc5c38033084e616488e80a5093612642f4824b049a1d6c3c0885b018e11b42af43c9896a0794365837716810f0e47683df0d960ddc1e183c9175e0f4445e87612ad651241c7839107cb515c59b43d1ac164d2c12d86c115c10f2632083c9271e1cc446088bf117a4d9c3f69307249e0f440b7852f0a5a17bcab743d1968e2b9498986c10d260d241a68b391df24f4a1e4c059124228021e1c6cb06ee270c5d883c317fa2dd49d28b2d084e05bc403946e878723b41ef86cb2ad60f0c45988ab02de4d9c99b8b4926261a2c59c863f0b3e16942d386f916d60cac2cc43c38c2a55ac45593370a5e14b421386850ffa2d221dfc70929420e644b043b7aad651241c9842f17750e66000831f1cb10dde000944e83ff07fc2d0435786ae0da63a6857086af4edc150854313ee0bae32082a793d627941a189e8854307944308040852728b45038343144509fe0248c6684e755ac455923926964cf43608afd00b22c32138c63f304d08369458e8105d5078ec6389de80f35a0c03c81b283bf27a42ad89e6838b0e4459d41bf873202ba0ded19b08ca3c320c8c00106221b94a2d418f86d229820a8c7590ae104d65a984831689044635a97e2819b064476e40a18c821934509408b85265d82039c1430385019644393b880bb155c21b405b812a112a02cd2eb26961a04213868b03be14aa00bc5ff002d01162a380ba8077155441f402d804e247200dc5551b3d000e3118834800300ec000856700350006022800100060f1c67081350afe075c2e885f50e4a1a942c08df11c0e38240168441192e5a0c65f855308ca0164c7d832d3101016609a857f181e304c2d68c10805b04d42bf802d17d602cc5f94045800200ec2c08d3f00b201142b7805b0a124f9202dc0011c0e181470480031be210242fe85f51bca11d41db846100b6197c33c849107d620c42ce93991aea648467a82a9019a32fa02dc0011be21184704805b026a1424002875880b7000c1db81350afe2f141f585a91821011600180011be2102409a80390afe64d420f8d8b2cda625c6d182311aea0124007403b8d3e0004480401b9c1600062a785fd00020134302805308fe1a9434c98dd026a243c027857f0036158460389a3133626744c585a9054d006e2fe8001009a1814029847f0d4a1a64c6e873b198a04440f288d68003000425d803b0bfa00042b08563026a17d400d99350cea01143c895f6808b158409a99350ac617f42fa8675026a12acafb401b807617f400085610ac617d423e98e7003500ee00084bb008a1a9c2bf85830076535419a403b80760002022c0010bfa158409a857f0bea0114106847d122501162b081350bfa1a9c2fa803b051e64d433a83e4807715842fe85f508fa04d42bf89128003153c000401b826a15fc2e895f68003000401d804500b6066c00d86050c0e068405040458002159434c86a509e2016c02283570a86154c2fe86990e76022a022c0010aca00ec02d86a50c0a150434c84f10b06160409580310bfa1a6439d860703ca4ed4032403b8002159409a803b00e6055c36d805b0036017404783bf0089022e0f2806480e700043f480010d4a1a64278803b0bfa159439d86050d4e1a7c2fa85810a82016c02e804503ca019499f84752d364f3c33a951c80cb17f434c873b081501762a694c6808b181c2fa96070b9900ee000805b0aca15342794001800206f402e857100b600ec4c68045078606fc30386a703520e041c74045803604d400186050c0e1a9c2bf8611070e0284022962731e633d4702838f1b66322c3818008808b184409a85fd0d4e15fc2fa8583008a168c197980531821dc433c8a3502a1011630386a7070e184419598a1071e022a01dc01b010e05544c6813500060f1c2bf858104fe01ccb13832b0b4601941e180e30aa606fc022803b146a529c17d99210842580c3b883fd0996124a022c5a3000600e41e3818f04e24b046548d45008a26d20dfc003078e36cc645992919665b846dd406580e60774308806482a3))) (q (ReplayFast.packedGroup 6 0x21e318926528b6206471685bf0f9a08d494594e729a2103c27f80a90faa00fc4218049043a17c43cb8545112e341a00ec351052d005e00085710eae00642a184bf0966079447686cb08f2513c063801707160e3ca4381f90dda0cda00bc00103ca1f9c09d813d09661b2ca2788ed08f20f7c26584bf0da200740b0948703f24c142d286ed083a037c06a814b06660cdc730845f13820bdc99f847b061202c41d986f530de005c0578e9d29c605a416f840f0a0e1f9459c884906ce207c401849110ce185c2ca401d80020794365944f0da20e7431880cd052e0a1400e86132d0602fc34880e7010e141a066c001027a1b2ca278677035214d443186f5267e5c12063c00103ca1f9c09d813d0d96513c47684790da2270c12680c702c2521c0fc93050b4a1bb420e80d5066e39844e082f708f602c431e801705be062a063c9c303ca0e7431880cd052e0a1400e86132d0602fc07385070366021e0438843018e0eca066c4cb034e19dc066424d849a31d20c5ca19179d033631889e3103216fc28388431012157c2328e19019a062c761419187160642138c6cb289d031e9cc82a9018d05662c5924a8203040416b928b0666539c0ac9288803b0a5cb4185368033006400e874f0ae100662a1801913ea0e9400e85710eae006413883e507f727cc1f9c9df077227521f2c9f313ca1ab435a83e513d64c344f343e5a7ba22ac91c89d507e6241c1cf899f13990e9600c89f5003a15c43ab801907ca27dc1bf89f3074a188470b89d907df51344f443e58ae21d5c1a5c9f7022304441ed834b07c904461bf811113e61ab41d2924927ba22ac91c935f0e56179c32789cd2f7a05a42978a2686971ab41a58c79117a1d849ee83a5874a27f21f2ca0514564c3450a434b941a282c9eb89f8825b193c7da40198a8615c400e8757025a00641c789c328ae12540cbc39115ba2cf459b88a316710066096838b03ca006424e8571003a1d5cbac8197032a2f2c57b8bc11562361c2d285a9301e2ee20cbc00107165d640fa944f0d6607941c981950696065c527434b80021c343168257288a515cb91839f18c20fcc45e876128922e9c5be930d1719065e1c9834b14ba199c523412d8ae200743ab812d092a00740f285710eae0064096819703290f1698f839f133d065e00085710eae1c2c68f8c490d7a0f0ca5e88ab2472065c06d933f08ee182429a8c3d09d232920cbc6f507c904b600081e5276e047c00c849d0ae200743ab8311289e1acc09683c507de07945d78b85178229b421380a70af218941fd83ab2f7e267c0b48b95032e1e94aa743fb95620e3492143efa76215c2096d3b7025a0064265862d072a5114a2b9777135a5d640fa81a902ee06ac0f981ed065613bc330803107de0bec2eb84b11bda17b420687070d8e249c01c9004878b079408f849d032a0f0ca5e88ab116a48e43d483c5072a00040f2849d289e1acc1f983fb0cd24ca421797bf02d2065c21b8b7b18922dda21bc0a714c64c3452f442f822a2a9c9868aa287f700041cf849d289e267c1fd8115014e065c0b481b1036662fc27580d91d4d0fce98f92e707ca19341d5899f171d0f160008195289e1acc386975903ea0f941cf92b3081618341e283f309d219a4bd188251ca608f419594ec881756e444243e5a63e5fc455543c3975a2e0c57a8bbf261a52cc5c988ab24724c7c994839f133e2aba138c27103290d2e26c8bca813718b412982f30136529a138c01d014b1d5c2b8401d814a09c41a585712c3e55e40008709178a150c1e1849d0d9a5f5c9db89a5289e380c08f830906460714a5e88ab116a4cdc93787a9159a2cec0b7892b300e065c1cf80a30e86007455c80a714950f0e00c85430082121c1d78311288a0f0c0b483e487ef309c60492d918950f965e286ad00820ebca2294850e2222ac99b848717560bae5e98751281d09c617589f500020d2c2b882eb014a0aec24e86cd2fa626949a883df07922f2c5c28bc10c2e16b413892df11125e645ca42bb8a862ebc2438041075e511453a82bb0cb62f045ca845117450bae052854305d60d2c1f2849d13e65f4c1ef86ad308222cc9b383eb84e227ba1f2c9eb13e627944f486ad308222cc9b393d707a327bcab284cf04e10e96504944d13f50bae0008615014a150c175834b0e1201fc24e86cd2fae4edc4d2935106460f245d686ad308222cc413886717162dec24184250a76111c16f83d131d101fe0208487075e51145d686ad308222cc4139367074a2f4403f8bd8874b2e2c24192f50e3229f2175c00100320d2c17586ad308222cc9b383a5093a1b34be993b7134a4d441ef83c904e22dfc000849d134a0c8c38486cd1c061ab4c2088b310ce209c30a8427171e120c4bd92f52f3214ec22385a505be028c2cc8e8b14c90e96356984111564cdc459886726ce18540208487075e0c44a2283c302d20f945bb842911be14bc2988bdd0d160e921f2c6ad308222ac99b88b3104e109c4b9875107c90f0e1d783c287cb1ab4c2088b3104e0efc60092f514f50bae05282eb17050ede2438be119422f52175c00106961c2400c8615014a109c175849d0d9a5f5c9db89a526a2513c19183b71166209c43383c91726120c29d844705be33ac1e8c0a31d150f2632c9655187a06b423d42eb8082121c1d78311288a0bac0b483c3a686) (q (ReplayFast.packedGroup 6 0x4b4a1fcc6172f310fde2148623099222ac4ae43eb8e92549a1e4c3c903c90f9635686b52fdd0f5600b856a87a3067cbbb43cbaa02365cc6543c5a94a24a21b7d50f09010a0e311820a807b153c01e8723072e0a0c28480408507497c28485870a9e00f438f85f927b2497c28d850909f24b944fb837f13e227cca6c89ec807b00f43a4851b050624dc1fd4283850600f43a4854f0a362b4c1fd4283807a1d2492f854f0a36142427c816913d627c44f989f713d20dfc02e94d90846109c4f693eb13c900f63a4856724be153c284836f05060f24b288937072e248cbac82ff08ba00f21b7c7490a9e14241e4836f0e92159c92f854f0a120a0cb289453072e5b0c2f985f90c6a18dc51889ff2eb206ac23d84bd05fe00f4ca1855708023d2c13b436f8e92153c284836f078a248c1cb8282878b1d242a7850907910dbe3a4856724be153c28d8509078a0dbc1e4cad305050f1627c8f59097a114c2008be117be2f8ca6c828311f62f6a1b7c5270e92159c92f854f0a120a0cb289453072e5b0c1d585f30bf206ac17f847b007a063c1b799428787121c0f24293885653bc32a862b0e121d3c14991a2876f5a3c1fc43a7872205bc83143a584b237521c6c1af03620ec406e437d89aa13448c043698c46119a1b3c51b002d0d8e1f3801a86c3189c2e4867486a32704c2b803084b7096c59a434b8af251fa19dc6cb094e0dda19bc5ad16710c861e380a8802f153c00b431b93ea27544f789f11b8e27ca184cb07182e080455f42f981360e7213ec49d2fa5019643893b9047a0192000c00104f90a6e000829a85ef000426f426580020992175c00106750b86000880482f300040bc42d7800210d215dc001113900ae000802a854f00043724293800238ea146c001089d0a1600084ae84ff0004bb4427380023582138c001134909ae0008908849b00041b0421d800231820fdc0012dad070600097e0837f0004b8a4191800212da0c5c0012da10546000964c82970004274413b8002569a08ac0012945044e000837c82230004450410f8002043a080c0011bbd038e000860e81bf000435540cd8756238c97194453209031e30a9884815f0e4459e40a1ae22272204bcce513a9005e2a68016803b2e4c13a8aa280330c444454017803a005c00c84b3014215c44fa874d13e648bc04b97d307be1ab438888b326ce0facb0f40a18a86007400b80a10ae227d44f489eb13e6279435693dd11664d9c9eb83d12c3d02861b4801c812f18543108a02803b005c00e83fb003a150c00b89f713ea15c43ab89e513be27c44f589d5084e18841d181e3289627bc45e868524824c1c3b0853106c652ca00ec543002e025c00e80a113ea27dc1f28150814327dc1a58a2d14460a4c9a2864f142e5ef44e6401d8002025c00c84b30a86005c1e3857104e21d5c4fb80c713ee0dfc3ab801d2f7a273432782a6803b02844fe8a291436283400e933c8143028405785e10c2a509450f40afa616044c5094097803212cc25f8543002e05a42b880970eb202bc4fb83e513e902be057811113e902be5128a45141228bc76f8a42812f05a43ab8589012e02bc063ca3f0c820a4a057c37f0e1a02bc514819104e502be50089f0812f1c345208a25148a28245178497084e14c43b288b5032255aa03fc6b50d82276a03cc5fb0c0619d200bc001002e1c2400c8543097e12cc2b8874d00f2132c36697d72fa626940579351289e0eec23c83c90e7206a40d68c3900fe016c04996691b32164c1ce8be9018101fe0008313289e0f2c2dd829701c6103c1ce8321063618cc712814b051a1f8c27f85b104fe212203cc74d0e9e12fc020848706220ebc0ac8079288a01fc0d993430706025c1e58d1910fe1b5c01f94d10b620a4414682af067a1994549407f800201041d79445096601e43a7944f0e9a12fc18881590e6a121c2a183c702d205cc0bb9779018e0e2c1bc87c70c760f542c980310666076cbc881fd00fe55e43a682ba80ff01041d79445090e1d343a783d7116622c4455882726ce4cdc03f82eb07ed01fe02083af090e01fc0df80cd01be1de41db97af17b9037e5828c0518021ab40e040cd890e125c650976b16ed031e0b9944524ca516c20584fb046a02c2057d68f0ae9029e32c97fb29b61834a96403fa036210200ec8230ef1005e00b8543003a00fc24a408782de0be201fc5710eb2065468f81e5007e1ad4043839102de0054a5e8ecb0cd22a24455899f266e49bc1cf892a810f1ab404388ab266e48e44548b2f15ba1af44838a97078a2ce2043d3dd165d00fe59e83910785007600c84bf003a07941889777288a0e5419a817302ee06a40f687bd006100760008019096612fc2a180170ae20c44a2786b303ca1d64043838b2eb24994a2d801d0f9a08d4a7394d12efa39bc01f8e5330da4acc32a8cf2810f0f1c04397bf032a03341c68ad525ce29b44608827175e02a45c240878ae21d640f284cb078e5cdc04388e1018e0654066838d15aa3a7405792e7118229b45c287d1104e029c312882b1c5e39946ee803704d605340788acf13625e141708544819b0f5c4598827019a174c06a86231bba045206ac3a7154d033645592391166209cbf8931f25ce2b2c5248ab70bba3772063c00106f205dc1888657133e61b4bbc81a70f8e19c408040b187aa07ea054c0a71995) (ReplayFast.packedGroup 6 0x7644e6838b03ea077418581f927f627b449289ee83f328f4a2f969f0ae107761c589e1167208048888a3d2e4a07740fc853f13d909966be802283b3277c1a389ee815f27cc0578bca805748bc1498f7680470da40158747004500ae1b4802b0555008e1558369250203643e48709031618ac9a0874b0cb2255c0538265005e076421d977d29ce32049ea83b700460c7221dd8a5073a0cba1b4c2ab102609da155c41b08fa10ec053838f07620e7c21d80a708361d2c0cc82ab15622abc54b8a4706d21ab463242aba4ea123c265843b014e106c0cc84870556124c24689f486371d3c18d44938e9627ca155c8b3115649bc4678b3f165e295459a836904860aac59c448f8876029c20d8199091e124c24688ab24de233c9178b3289271d2c9a486cd1741123e9178ba2891b0da4b29443ba4be106e1f5841b26ea123220dc74904ed0fae32f827707d61d249ba43eb8cbe09dc1f5841b0cbe09dc3a4865f04ee1d140cc86590e821c8c1d7838b090e27344ef89f32e6627ba20dc65f0a9e09da0ccc41b04ee1d24249402ba50210ac32c870903321d049ea93750476534c0158f7687232b741c889d488371d3c249431ba6ea106a13bc31b0932029c59d8277178d09ee0e289f084ef2ab45de864b15e60e84185877504ee2e7c3668509093a4d44be9812f07be10ea13bcbc50d5a49d45d58aad177a192c579848f07420c2c382849725a209ec3ec88b10b4a122c96e93dd27da521c13b449986365f5c246c48713e1108e61c80de878718e412a80e286371dd4246842306362f2c4fa8bc124ea0f0c46297d730662ac218dc423091a126418d8bbf13e62abc36283c30722092c1d082010d9a1fac097935086371ab424684990c2a108c185849b2d1e16141cf831b0722074cc2a942a8937123424c848706370c6c4e64499afae121c4f489f3067227ba246c42315ee2bd4356848d2fae5a3c2c28a89073e2bb412588e513a9124e9ba848d890e2752240c7b7084d10ee36282010fe1108e3ba8423014e2cf459c80a715ba277c1e197d71296080454b4423814e2cfa120c43b25be222406d842318d20904bd044238af218fc21d886f247e108c99f42bf86160e841258645306616b4c14820102d2551443a812f0ece0afc0db40a7875e59e43a780a688ff3a7c74282af1cf5029eacd869b0cb20ebcbed848108fe59e42b284c1014e536c0ce847689031964bed84870b0d11fe1d788ad07a911f63a7967888c714e4a9586f288835c14a13442785fe00921e2c853118222a20e9c6150d5a0e440adc84f04150176213805c82af103ca9a4137abe204da0a4c32301bd04fe08585012dee037a06ac1d12e11032e9cf84fe819303545d84025a2ca00948af8509004a457c2b1915d08fa3fc425d8f8701923bfc0d381d3213e03c4bd690528193427c8b4847d1fe2056c064968720a503260a4817f11e5009623e8ff1009e13e400b9169004a132c26791592b7e45742078f87029a03242318e86819300d423e8ff10336414c8b4915d02ae032c0c281c90342015477f84651ee2540c3c191530ede085479f402588fa3fc402784f9002e066c1e2847d1fe2013c27c8017004a3a1c064844103423bfa064d05322ba103c7c3810727550096829847d1fe2013c27c801722ba103c8b481a11dfe0af4232808d01921e0c9ce80251f0e053427f402588fa3fc402784f9002e45742078d9503423bfc829916908ca3d1c21f9697004a0f140ab81a3097e453c42a8dbf029604fa1e2c47d1fe2013c27c801722ba103c8b4847f03423bfc15e84650336414c04680c90f064e741e284ff02a644fa23fc47d1fe2013c27c8017034211f47f8804f09f2005c7438eff0882066c390444188fa3fc402784f9002e45a48ae8465081e066c25f905322a611047a3447da2ba11fc8af840f09023bfc23e856f002e014c8ac84d52a7a57ca23fc47f08fa0592240c04d08fe11f42b784bb002d11fe23e909f01e23e1c082847f102e571223fcf8708fa15bc435847d020a427c07895c508fa11fc265909f025e06348a38373008111fe23e909f01e2050cb4e889688fb457423e9053021245942b1916922be134420795f288fb457423e9153033a3bfc15e848108fe12347c391690ad20fa48ac850928591236240847d22a612f42b4447f8902067423e915308fe11da240c47d22a645742b184bf22d2457c7c384d1081e393223fd5d729b511f68b4915d08fa10240ce8eff057a1194b3f447d887e1104c0d8e8688f75a0c08a965688db0d4c3fb95c2878b0f148b24467821a0244b5d981b0a9251140be43c588c61fa48ae856322be103c8b48329228e0cac18f9053048a3fc40d081a30706453c2a7838f00825b6cbef83c488c73e1c2319053020e45948b4856322ba457c0a6840f024a09143c58ff12732068477f82bd0eb9118e8b2819d1dfe45a48ae8465057a606c21f8f870ac6066c8af8ff1029a13443f2445988b23c1c8c384632301116622c8f0108c23c0a22cc465210d0df61be8ff888af23e4767444f82a635b2225c75710e2163c36583e30eae1bf495f8ce7093a14441cc93b687c71d5c1f144478a1a4f4a222c5650ac613bc02084db297e079221bc4db079110d632e970486df144400242eb802e15b2170c22d06dd022e17082eb011510be22b8896883b013c9de44018e0a))))) (q (q (q (ReplayFast.packedGroup 6 0xa6407b81a1010a028c08481a51a220cfc1a28f8b02c601cc26580d525120ffc28794e7099a1b4403840d59cf606147bd407380e651f402040a39e7a061472140858532068448880a30ace13343e280851e79028e03181850532068472189110ace13340a6808599fe04dc0f4407380820f24b619777090e21fa031c2991cae3d4c0d08fcb00e6018c2664073823e028c67f84d1085d018e2b38910806b390c7428e571d3e32447444013806a004c7a08063006a46fc009900f024639347ce4063806a46fc20791b8806b004c80781231f3a041425790b30956571401a8073236500d62578123239246e41d4803500c642cc2558013201e3e74082814108c2135c1f481331e2a1e74b41881f29ed01ce09184af0e3a0ea401a841700e6243407e8085095a43b2039c035004a0864113821f2236472c06a90ec806b12bc85984ab0026403c0918f9d028200d402391b909621dbc3d88072896312bc85984ab0026403c0918f9d020a10248d595c5095e048c25c8e30824746e475f91bf081e004c8078123238a004c8078107097646fc0a384bf235606742a691c91e823c54c0d8e9901c211943eb4467833e119a091d067048a4722083c16505d5004e09184b1020e42cc25995bf18b63e740099066896712c40838c5b1d8912c6083885682470bac083d1c92372041c23281a11e29041e6e081070336419c25791bf2372103c09184cb03423c540738f710f0620349ce91c5097e46ac27f968d02a646cc8b8831f0295041e25791bf237247247ce814d03423c5407384650336419c0838f710f061e3c0924123833612bc8e481a1034656fc8338f9d020e46fc78a91b901ce11947b887830f1e51f40208122895f158c8e244ad844245c2255c0f12371129e36e8af289370c54197413b89ce04ea058c02f016112162be857b27ed11ae0dc83d480db08ec0364307a0360c1a0c6c485030606347a644638d9612741bb43ed913227c20efc2f104a618e4375829f016e07cc021411190be2174c3a86a91105031e1f689f5018e27cc4ba871913dd031e1b789f7018e25d44f3842507da04440ef930d13d5077e2a184628223127436581110ab2126c51641118c860444460882f08d60f7c476411193ba1caa063c3ed03be27d44ba89e7018e1acc212864326962304417846b07ce27a2063c9e9261a146c97b957b1182219c06385a50de61be421d8a2702220c7c7154463893e1b2c10e92b686df129c1b789e70d921d342b48017291e06940d181bb0fce118a253c97507da27bc4fa871913e5126e10e92e487db153c1f689e7084a25d44f9849b094e1d2452d89ef105a27a2253c9e707da126c25396b113d5129e2aa89e90e92296a24dc9f313ee126c2ac855b13d627a4c0183f2893727cc4fb8c791182219c4bd89ed0c5e514c1fd449998e2277a09bc40f09a204da249c0ff058a0a3ca208551047d102e18c840a87cf279c1f389ee891f18b428e851905f619e2246c1b7036203dc06e406f816a01ba242d03d030e3d8223ec51107a90a0e1c9828288b7117421344578ac60d9a21dc5650ac20f520adc30b02b5045602781148847150c2b44007800e108a1eac00707a90bae00382ea874b001c1d24351800e0d4219dc00706750d860038360802f001c00b4367800e0d9a205c00708150066003801885d3001c1744439800e232214dc00705351076003845a8503001c1404407800e32da1dbc0071aa50eb600385c88743001c4e24369800e39421adc0071bc10d1e003835a85eb001c17a42fb800e0bea178c00705e10ce60039744863b001c2034305800e1cf215cc00714710a4e0038c2c84eb001c66440ab800e02aa132c0071421093600385ce843b001c21c41f9800e12b20ecc00718fd074e003821c8227001c61c4085800e2c92037c007185d01b6003930480d7001c0894069800e273a029c0071119013e00389bc809b001c4db4031800e00c2021c0070109008e38486cd0275007632f874904ee0074b0c97d70d922e545c78ae917120ce45c9401d8cbe1d2413b8023075e51145c78ae90e9a0072011c65f0e9209dc5988aa315d20e843a68b9517262cc45518ae90616074a00ec023003a297a003c007009a1d24021404d809a07644a7404d809e01340298477128d010e4698007009a014c23b81d900860e5cb2c404f92f207e497b88c1105e0134029804f0ab6115c469800708ee07640218069072e3cacac784d511ba2502034c03d000f076446981e500d2234c0ec81f9009a014c23b898f00860a840e08915000e2644a22890504ea297a034c8d303b207e4026805308ee01ac034806d00de010c15081c1000e1764a228305049a257c636424d80d614520fcc06b12c9075e126833080d7075c035870f11a607640f241d791a6014c026922f0e9e40d499981c1875e010a035c97100d6152c0eb406b83ae0134034806b00da224c0378cd3009e06bc4698053009e1112003c3ad090a001c0e041dd8b6616bc5e241d98a1210720ccc6ed2ab902f605e98e0814f0bfcca180248003549c13280a70e96008c0cc8659000202bc59e8aaf177e0ae446782df10063bf4aaa4001a6ea121c0cc874b04ca029ca9386590e820e7c39d869d004600ac3168709139a07641a689e511a627d44ef86210d5a0c2c12594f307160cbc198812b000219ea0ecc9cd073e) (ReplayFast.packedGroup 6 0xe1407a84730cb224a4051c07309de159c8f24071ad06580421581a12cae594431c808f01ea0f0c9ad93e900e60eec1a8812b01a9018e05180112d06595c00780f5034201c4304806280e30684b2b96830c7201c41299651011e03d423d8115085a0c5406a815d021e077c04180730d96083cb92828b05a9035618a8305066204740f9816306ba12a415040a38022595c007968301ea180400f81a100c7071c31c81df25462204039401f803e0044b2b800f070a42e403182ec803f0044b2b800f070a06e4176801f00c7018c0d84071a87e0b24b914063acae03d4b4195bf02aa127401581df2c0200d6b4789288057020c28581d8803f41a40c1919e801f0044b2b9683011e03d40d281ad2ca25ddc01583b3006a0044b4180f5011e018c0d296572ca206b401597270c72036c16782cb059a0b44b91828100e20a7c1768301065607cc094801f07fe028c06a8047001e424206ac049001e428c1a080d0801f060c8a291a722de00e400740a3a016060c7ec40718022018c0d29683035a00d416882cb059e0aa4b2b82671b06203c038804901463f6480f90171fde05fc2048f3d001e0ca47fd40a38146426c85f90cb21121024079897d028a050485183291ecd028e2e081430146438c8ad88eb22a1028e0bf8049101e086494694d721ea43c47b984090652003c8724071a1ba44047f49091224e44ac10f80ef008e050cb53879d01aa132c465403580225a0c07a808f034a595cb2881ad00565ddc0fb83c11a82340414783291b1a369401a834107660b3c6bb40638022595c04780f52d0606940d6965100c600ae1c6802b04ed018e0088d21034a410c0d68fcb0286011cb2b97772d060ecc93182cf05a241442e0904f2e4641b414090730432040cb5380d50f3a0a7201ac14301de08942364011814603540388063035a3f2c01a904303de0ca482a814f065a412c1108e5701d2070c3d687af0f621e5c3dc87f706a60d04008904e81ab041406a40118996578416380111b260db2051c071006a410c03181ef065241540a7832d209608841918e5701d200cc834846d029e348419f8fcb2b7e052c09f84cb20e241e40258996806b018c03881a1034a03dc72b8073006a4144051968f0261028e09980f703420694834849d01463f2c02380fd125251f41cb977706520bfc17e887f20aa195410a823b01b20d440a2907320fe040ca9b84112a6904ce07b81a1034a41a424e80a32cf641f406d97d701a104c6284880081c7156412d40d181a22bb201ac06300e203dc0d081a520d201cc24e80a32cf641f4576803501b65f5c068cae90ab22be2051cfcb02ba348419f834520aa413c94494e7063e143c153888e806b01c40d2906905be03dc03981a11cae2a24157904f2a1e412c1368a4f00420e5401a97df125101c603180a303de0ca4051976f01a201c40718105890e0f22071c5f900e2028c03181ef064617cc64c856b05ee11d2068c0a32ede034403840d583820f22038c0a300e206b408281450212018c0f7832d026e326406a83c9099604cc3cf87cb01c61b5c0c283412c95038e15482cf0406061206ac56b0ade1cdc14640d1af120344155831b2ca209da068c0a309c60f22051c1a500e303440d0806300e203441948323065a326406a81372ede00dc09f88330146054cadf84cb0296431c0f4804b080a32bc49340a3830203440318c9900e20cb409b803706525dbc05180d5064620cc0f4814f195e070c3d8939d130e0f3475483b502964aa206ac0d506525dba068c0d1014601c401a813102090356110832d026d00d603180f70ace0cb4191832900e600d434b86a109e100d62b384ef09961274138880101b611cc238821330565c7407180fd0e36404c8ba91dd23ae478c11f8047028a09cc01a8df9006603b4209407183de068403880a304520b24170407180c607bc0ae80f701460344117831f251206842b3838307fe021402080d502120cac26580710da253b2051c0d100c6081c0ae80a328fa068404281390ace010406a84cb0332399c3c94139840e0684051947d01a2159c09c822684531f7c04280350312236c8cf422789de010209cc0a301aa1f7c031820702ba03dc09c9681045608a436a81a1010a0424711835502af089c89041398146081c197956d0d5206849b984c10226105406c84f107e9028e031820701ee03442b3832d0652068403984cb014644348908fe9225e437473d912b0b72011c0848145027208840ab40a38092089c05190e51d123fec8c59185042e0424272813902af1e5c0ab40a38092086c0518fdd1c86409480f8037081e03b448540a38436028c74f901323ba475c01980ed021205142ef42278b72404c1a09174840f018c0f7818506525dbc103833d0df5081e0c2806303de0cb409b83292ede08841918c9902620414103813b1066054c1a987f30fea1f0c3dc894529ae07a41b6826d08fd081eadf806283d303e42b5850900e504c609781b081a3479403180d11d760624091832d065243f48c981a1205a0cfc8c9822101ee04bc084813106aa3a5c3cf87cb0f7e01ccbef80fd1bc644d44a294d7040e0aa41338303245106164739090826f42240c08e74820b390c0c08fd881fb0684c5f89290a12036c40040d59d6606248dd4085810a390a051c109067e05143fd8130810b0624805406380c6)) (q (ReplayFast.packedGroup 6 0xfc00c8311007611343a6874f0e9209dc00e893f007e10ec2b584f9000a2f143d9874f177a503c1b18baa8077008c0ef40198e920ebc3a7803f087606c4097934304ee06ccb0080c3127e0c441c4801d003217ec3018299083a516499589cd13d2031c35983e70075012e0c78102807f0ebc01f819b317e159c21d87490032024201fc3af0622012c1c19731033a00fa025c3af288a07243a7874904ee012c0ce887e80970ebca22874f036e00fc1bc865b05ba0d940b2403f80a60ebc0db874f007e1d2413b801d069a10eca2296bb05fe02f4b828c8908a60484137804b09062a2a029c74f0e9209dc00e83af08762ab4a2282ff017a3224137401d93ce00745c8403f875e00fc04c819d0e9e014c0e4944506220c1c0b2817703361d340e5837901dd059632d92e081df1d3c3a482770ace10ec226843908de03bc069c32728da076a04cc053007e1d241d78567087662fc048d44528fa08fc131843880a71d3c3a48277075e014c9a18019036e1234014809905720c8c1c44019ab7e1b3400c4053807e24fc3a7874904ee0ebc2b3843b0e9a05a40cd819d00a65114188844d08de03bc194832b01a64acc20581f502ca63ac9a98db7012206d45e281d70916458a0ebd3d101ea117476f8f88836b02f400e40ef81de1164601801d1415069e28483d481df03bc7fc8ffd099e3fd2078c41f07a9034e12e865b2f220b6201fc3af288a1d3c0d3825d0cb608340d3933b293e196c12e8749075e1d3c0eb82770622511421d856b18b614e477b80d32cae316c28c851d0086085407888f1007e147c16a40f1865212f48c290a31d1245e48bf80f105b620720d3c31100460ebc0d381b503ae077e62d83d4812327341f680910fdd069e21d874f0e9209dc0eb856b034e05dc06e83af288a1d34a68850908761d3c17f9649227603d48c88ffb09ae45fa0ebc311075e51143a7843b0e921d34a5c838928fa0bfc301826304ee516424681b32b7e595c43f829929a20fb489d41cb862262f20e1c6e30dde075a063c9fd018e28a20e0c3131c5106b68348e9f0312467a0ccc51b05d50646559931f1555062e23c818b2e09059e23c84ee82cb0cbc11e9724820f041c175407b810601ec0b3858a820f05940834167808609944c141078622041c33e858b06625a7c08383110cfa1c3417586e70de2075a083c10706220cc40c682eb02ce15bc22b835c816302c4018418f85663bc41578efa816302c4b79418d847225520c2c331066a08d41a3969e8307058ca2f9605062208bcb9d83ab033a0b4a0c0c39d002505fe24c89f6812f025c4fb415fa90e2bba0abd5592839055600492be82a311942308f16823b153c08e414f87a6153426340a5aeb2543a048c53d14662f1203ac0c713c9014e08696bb30360244a2280748037081476a4009814a112c004801b01fe03dc727401b8caa058c3ab824d1d5e4cfc0a74009814a26640a8875702c609346f481550cfa014c0ab815f01e6002412683e308961b4445785431a1201c413c86b329b6006c5bc8a1b261a288a00dc74b07b619341ff86d111a227bc1f389eb13da261400d920b23fe3eb407385ab2715057e07989e682af093433e86290cea57acb7841558e9627dc079c44b054203cc281415183920292004c75705d600243ab86fd02a222bc1cc84b50ad105463ab86e90cf9002692f815f0eae0f8c225823901fe014c126835b29423abc03c869d065256fc19592e50542266425f842102aa05444778157071e13d41ed989d0011055e31682a48013446487591a9237a403474a91b7042e051c0044151a9de0f6c1fe8029005e02ec107815082ab4acc0cf838682a31cb40db83b32b8e0aa41c7911921d646a48e38f131d2a085c0e5414f8cfa19d431698ea81e70e5c02040eb81e603ac758414389ba5a4c1764141863e064209dd46713d504e630f887a818b16d4062413787460c2c36083ca816f1afc24b943711561c5c2ee85e1284901367aa8639287e013412c83a5025610e2026c639287e0a7c15181f3016a02dc02681d882671d3cc3e4129832a1904597983b15cd047601e8568822b0bfc1f68024821f2cec5b18bc8820b04140728e7e820b3bd40758e188207448c8a582b11e3903f6382883681eb063c5cf40ef825e0df2074c18d0cd5035624381c0818b1b140ff40ab8bd60312051c2550d71023e142827e80e718ac22a407187b20eb4c074063886610f2025c5b902ad00de0558568806b45dc8ef86d523d1007e83581871f4d00468ef901523b641ac3b991e6801f0044b2b801f051e360c0078267288a00d40d0803700961c241e08d411ab63634194821f1b4a053c49482a905cd012e008800f01ea01cc008801f006a003c01b804b011e5a0c2699463093a0f4c27380068097595ca22808f01ea5a0c08583232b7e127409d827103b20da449482092e4500de0089683006a5c9cb2b801f0342003ca22828f1b0642e469b90ef229203bc1948323006e087c8ba814f2b7e47846e4843f093a09ac09d814b04e2065468f91dd23a2156402584052eae475a01ac01101ea003c01a80db026201ca01ac00f0022595ca2280f52c02018c01a807280c7003c0d880112cae007c14396830c7203d46e481510145007e0089657001e0e1400f806301aa01c438489291b910356008801f00c658040d09657001e) (q (ReplayFast.packedGroup 6 0x1e9c3d58867116e512411f81fb0a760812066c38b0a8615340f281d703921274284843b0a260e541bb8311298e1acc12c822b07565cec0c180cd04ba06740cd815930da13bc3d3832d097e0f7c9b381ed0f2a0b4c16c8dc30b2e07f431e8175263a22540f441eda70a08ec116859900c605d444a81ec845708ac213425983ca0724265851307ae22cc45a88270f520564bdf8481014e116c17f802502ae3e243568973120e2ab41df8aaa82b30c440dc849d0a1205a40ce819b032613bc08f84c530da39a423c81592dd2165a09ac1351789058628d942711da3cfc0b0847884ab19bc33882ba802b005417c40af802a02ba126c01516d9090600a82a0847f005445c423d802a12520f2c01503c905d600a8174847300542444235802a08fa118c015089108be00a89c2845700549e84229802a4efa077c01501dd089e00a839c843f00545364219802a2e1210bc01515ed083600a8ab0840f00544fa4205802a2c22101c015167d07fe00a8b9483f7005459341f7802a2f3a0fac015178d07b600a8b0083d300545fb41df802a2da20ebc509002d048e78f80e723b5038e90a80e71e5902e60b480e31bd615340e381c902463ca470f82bd09260304b0280b8824705a407280e7004a3ac4b0282c5018202e6091947d2aa6065c01e4093802a02e41478093047d06d600a838e8267194c099823b2b05063e428809331450606841843b20f9059e337867103f5059600a8bae82bf275452783931892055c28493f10a9a2bbc0af85e5078e509a0afc54d27e214242b4815f0896129c578415f802a2ba4b9c80ee82af27545738a4f299a22d43d488b3104e0e4c28480a9078e0f540dc94c9023e4eda0a8d4452eee0e540cf8106807b00549c78b2a804300f401041298a1e0fc46568814815700540554001802a000413b403f85fe00fa068c0d113a904861d29440823b35240a88f1908d2473a08bd7470231040e12d8bb081c7025cbdf817e80d75114035977681a30e8cb80925110f90176293813a802b005408e40378ade364401b8eae807b0634b9240158eaa10ec00c8753032a005401e805d173e23ec1cb958f17025d641d082691e922eaa02ec03d002a1d4c00c870b032a10ecb06839715a65b0c18883cf2b1e045c0b4839f25d203447258b83174201741d08bac81a305a45cd8b7d00ba0e845d3403d802a0e5c21d8ad32d86563c068803d284e06a40b340d1802a10ec47d40158ea60064081862f0eaa10ecb62838b02422dc4b2890e10c32034407188c110ce209c0ca801502be02640ab8d1f066e1f8454b976301b620541fd812906425d220afc7530032057a0abc75300321af40ca81030eaa10ecb62838b02422dc4b2890e10c32034407188c110ce00540ab8129066e0fe20abd3f10205038e0ca8015304a26fc1cf892902ae1af497b80e301322cca0abc1950e021c2c32e8241167103463a980190eaa10ec08196c5071604845b8965121c206543208add07f6055cc1289bf1252010404c8d1f01a2021cbb18ae682af2b7412381950c82230445e9307249e010404c8d1f02de24f488e893112522b9c21497630d7904860ca8b3d15ea2f14320983b2ca229aa081c0190ea606540908755178a1904b0690e102060fea090c75300321d5421d965102422dc40ab803d0d7a0fec0ca80410132509c68f83c70ab221ca0abc01902421d4c0ca86410e16438408b815702bf01041fd415788be1abc01e875508761d4c2659427078e122cbb2881b1236055c17182e502a61f94134843f01b611e423b4121966e0ee45774103967a0e6c57a40f58cfa1064118970b118e00bcb5040ef80321d62063c54d2bad030e273837681570e3c0c040998132142421140998156026421d856724b22002055c09910ae10ec92c81308133150c95a92b7033604f4252821d2dee0f52033c7150e2e1a1434385e300ce0daa048c5112ee1014ea64971f015100fe07a8024807716942db815e803b0c4cb9181ed065e08bcb9240198e92007400c95790e9e10ec13b8023007e27d200ec0190e9e007401d8bab25ca127c10e961f0d9a010201dc74f003a02645c0803b0122006459d805306161d2413b8b910d761ab437f93dd115602ac99b868f30b2587a04cc74f003a00ec04880191676014c185874904ee2e4435d86ad0dfe519c5d58099176a15dc055827b041502ae45988b112d24e8455684972fae2e7a04cc01d0e9e519c5d5803b00322cec3a4827717221ab492a8a6907ee2ef2029c6210c46186c5c08a6924aa2ed200ec0230e9e1d2413b8019087600744ef803f807e0102011c5090009007600c86ff00761ab4048874f0e9209dc00e830b0876014c1b789e528ce27ac011809907a9008e6df802313de27a424b85550d29026613b836f13ca3d5400e86430c2a1ab404c89ef057e2734beb89e907fa15541f391d2813309dc00e842906161bfc39b83b1034627349a8824b13d2125c1a589ee80a709dc02940918e9e1d2413b801908762754029c0410a1200fe220827c80771d3400c874915ea1d3c01d803f17262e0c2128bc50c862f2c30a8b3d00a62abc7fb80af23321002029cbc52fae01041b7403f8e9a1d3c57a874900322cf401d8b9328ce2eb42148bc50c8600fc0b789f2807f2cf45e58bc50c2a27cc057804101561004beb8aae80771d243a782768033) (ReplayFast.packedGroup 6 0x1ac4a1d404d93ee277c0da80d11391008e0119275000a27c2011c00113ee277c01183e30eae27940bf89ef0af2191c93a89e730860284460402380020fea002c05d00e9000600c80010d921cfc4ef89d506160e7c265804d13e2001400c80010d925b3c4e6895b0de60d342d2948113dd000602680190002081c4ef803f073e0ec44f889f313aa273430a86ad0046056a026c0190002081c4ef8705009a279c4ea89e50c421094a9389cd13de092c32887130af249da026c0190ca60134099934d0a9a23d401b8072819b22dca65404d8d920132034c757009b0134103400980121bc41ac852300d219f2026c04d07c6279c4f280cd08ae0552026c0cf009a27b4081827502c61482081c6b10eea27dc4ef89c90f6a2752067c0cf05d6149413a80aa819f0f8c4f2820713ce0d9c066c621089627a41f189df009a27b42bb86b1019a0e2c0da862d30f207e44f58ca110a621a44b4972d13990336310820b116622ac9a4981513ee273432680a1aefe0282026c5c5115d008e30a80cd071606d41c886bb13be0ee44f3854d24aa008c4f6804d0b6e0b7c08888892f4d033603a83eb07e5032e133807b8cbe01ea062c03727c502e61d7803e80ab0c54189811307760a4a01fc01927be0064bef873f007e4ccc02a804113e1015600c97df000a0154384873f05d600fc0e3804113d2277c6e291e723be133c26891d5202a50b416b40b38a0a0baa057c3af007d02b6428830300f100fe00c934f015a05a402a8019007e1b2449f858d194e0e2ca22845b0472120417f86ad004a1c544559337194240ac5c840ad803231f203dc0ef090100fe00c934f075e00fa02fd82b250a613201fc0190d921b342c69445007d015600c9678807f03bc01f40478d5a6104c1c944a807b0c547b7403b87a25112010d5d7086d007e21d81e50a26075c284849d0076004c010819b034651f4055822f007a62f4262801f255e1054b8283b70de900f601d81e503ae10ec01081a3033651f40558013045e02bc25f94570ba2065c01e824d046247a2010c05f0076150c0f281d70392142421d851309de5384c5e812b008e008403d89ae808f079427784cb033e02b402397770b7a0152023c013036a5d643b6953b014e116c115860304c615641c9835114bd00860f281d700761424a7098bd00be10ec00981b708ce00840da92b32eb25c7417f822b10b20e4c5234021887651147938021015e011c117405f887600ec009854d03ca075c28481a511de06840ce94e1070662f405780ab045e3c9c01085d1008f065c195803d006900ee2a1854d03ca075c0e48509099610ec289838b019a089c0ac8183055200ec27780ad00aa23bc06d986d2e0a0ca4196945719b61744206805f20f63f3c83b8e5b20b24134023814701da2ffa02fc40d00be02cc81390f923ea463c9118eb51bae011c0a280ed044502ce66d82451c8a40648008fdf206603b40a982211372151202fd2150f26408a02ac0ad07be06dc1cf805500be117cb8294570ba210340598465242a091481140b39da21e4c79640ada44248748188d6b2105017e02a805f242a408c7948147011a53e4067405f80be3b443b98f2c80bf039c3b487891072202c2af855d02de2ce4a7185a503ba02ccbe09487092224d45b383bf03bd015676b907b1f9e41dcb768147081e032a01dc43b0a8607942a681d70a120e2c06682270a2607240ac81830552099c26581a3034204f402a80ad0076060476b904d20f641dc83580e72dda103c081803d0f061e243dd939d1072202c27e84ff2dca12442af86ad00be19040e68356815b127422f81bb09d602b4b8293b70292331c2328dfa815b13ac24e8e11029605243cd83131ab210d414d403b8a8615340f281d7034207240d1843b0a120e2c066851302b2060c154803b244248748f38f33081e040c01e808d01ce033c7a387891072124402c8194807707942a1854d03ae0334113843b0a120e2c28981c902b2060c0d181a100aa0aa413384cb045200ec8ed92151e5243dc6fb8103007a0234067852902d605bc3c187890f764e7440584fd0abe52f435686b50e5222cc45893a126ce073c18781e1018a2ce201dc1e50a8615340eb80cd044e10ec284838b0a2607240ac81830346068402a8267099600ec07191df1e5a040c01e808d0ed205bc3c187810f121eec9ca880b0abe43e4a6b913101720a3c1de8eb5097e375c05640b98f2a606459c9743026a2d3c4518ade80ab0a24369403b8876150c2a681e503ae068402a81c9034614241c580cd044e144c0ac81830552132c114840f0246040c01e816b02de05b401d814d09fe210c422884910121e342af81251d8e0ca419684bf017251547738f210ba21a0cb1e414d82a6053478583291d8d00ee294840f04ce198c0738769296618843c187870f1222cc458939d1072202c413885f09fe13f4248855f12e6054c35686410d6a121436c93a10fa600ec18682508247103c0f284cb1e3e048c0ba418383ca132c1d9892923ce41ac8ed91df081e091480a81a11e3e048c23281758ed21e0c3c4939d1072202c27e84910abe0f9411e4159844e06e40f284cb02d2067ca8287dd033a066c27794e102b224a48f391db1e3e3a948ef9015081e1194b458147019505661c586e105be0a24ba0960505de0bc4199820f07e2047c031819315de)))) (q (q (ReplayFast.packedGroup 6 0x43c1ca8069287e01ac21d816b03e6095c95997770e1a06a40d5817302f6029405b8177327204c406383db023501a615a80ef029e04f411080b680bb00043658068800f001c0da821f03ee085cc278202800f02ac077851b044e06d421d800300ee01744ef81e511da4fbc47f849d0d964dcc6dc800680bb017409b8a6e80bb091c02e89f715f26244432936b01990176320983b13aa02cc0f2815f15d9001e21a800701be050401380d704be0174bdd4077800601ec49480d50c2a06d4113914118de226403b80d280f703540018a9701e206d449482272281000e068808700060ecc03d801d014e24dc07783110e1a0e7c093826b03c9049e4e489f713aa09ac12186c106fe48ec10089ee814f01ec0778311003a1c34171826b018e272203dc311003a1c3406a839f014e00941718a4f2b5e22f43b0813304d6049c03d4133818e0452078c2e314a9000e1d5800301e2031c4ef40f1875602ac077813308f9021e00180870756080a043c0d1045203bc10381e508c60eca001c00301a207dc07882470c32000c1af80d1073e19041198165010e07fc21481b50d19021e11981650c8208e410c8087040d08e61af9763076508ce1af80b301320002078c21f000703440788641073e000c09bca4f06be06d409b40f186be02ac077843b044e27dc12080b317621b2c9a881a9074d034605c8019015501c603880f103a6010c2cb82330151013e068804e81f303e402742318b1a013a081c103009d03f607e804e8457095402740ad815a013a02fc05f009d0316062804e80e701cc02740098012013a034c069009d007e32f801e8453197c115416782ce013a0a8c151009d063e0c7804e81eb03d40274037806e013a03ec07d009d03ce079804e8317062c027407980f2013a038c071009d045632f8114844760340274221891e013a053c65f014d08361f1804e8417112c0274015802a013a102d4ef009d026e04d804e83f75c4402741198232013a0fcd5c7009d07d6426804e83e321b402741ed90ee013a0f4c879009d0786428804e83bf1f6c02741dd907a013a028c051009d074e1d6804e839f394c02741cda6f6013a0e2c2f5009d06fe671804e83770bec02741919902013a0c3c5cb009d060ea89804e830340d402741798492013a0bbc1d3009d05d6917804e82df5ce4027416d837e013a0b5d71b009d056e8d1804e82b34df402741018202013a0abc5c7009d03be32f80ee82ab1d5c027414f8ce6013a0a6c671009d04f6337804e8277195c02741358caa013a08bc653009d043e316804e81e3189c02740d58cbe0bfa065c2f3009d02a633c804e808f19f4027401d801e011c22582411399003e06a89cd041a007406587270ba60e4c557839f1e86032462481e50d5a011c28480f1001e10ec2a680170a26055c0e48aa31556195445183611551003e4e6872703ca142424e820d0ba60a0c45a87a91166209c1c98c49073e011ca1384c3078e047c09580a9001e5f140b4846b0325003e4e6860d04c2098c1bc8031022e003c9b99035156903c628483112b720c641c0838300260f54301809d0876066c1a88800819700744e6820d0e4e2abc52386ad05061d8c0c8401d8e4e2734023870d04ae511431681512eee0e5421d8173035200740e9813103c9011e05c89cd03ca2aac078820d009e02e45598a890622011c065810e81e302e4027839f01aa2734069c20d1f060642065c04f2b7262fca2280d3019603bc11580471511034e130831701a660ac75c81f1046e48b451b85d5135e03c40cd96e681a7034c223410f826a0e240bb9445021d04d612b8263021f0cec06540d581722aca065c0cb149901f621d867a805701f401540938cda024a040c4a1029d00f6251803c80e3020403840c781aa0792057c0190e75019e07687d6809f019c4f8804f03ca142405b804f03ca1424033870d062209ac07782eb0372127400f84c1078e518c08f813b03ea29a4063839300a62e02033cb3b009e04ec0fa89f1038a05bc03388ab266e49bc087892a809f04d4027814d007e02bc09e414d829a07944f8414d90ae072403289f1003e575a09ec06f0279013e00c813b03ea2f249868b81009e50a45da40af815e318a09ec0d5000104ee5d5893700b202645d5413588362e42099c1a30fcd013e2a6925303e204ccaa384a3009e4faa099d25303e204ac0279338824b0c441974123a33e3e8c0c3906881f302b407c8850820f06ec08341118a120792083c85907c1040e2b2867a81fb03ec0bc40d18622041c0c68d9c819f0a2419940b780760f52059c09903c902861bb822680df00fc00c850901650176b8482dc80b30104000c00113d1013631c943f00de00c2011c557016d000600089df040e27dc01189cd009a363c4e4404d800227dc265804d06fe156c02e404d809a15e44f7404d809a27ac00089f70d7e008c4e689df12ce2304327824b040e01644f2891f00bb49d44f340598276013601189cd13be081c00089f70d7e259c45e8761260e4cc44f292551175008e00089f7040e132c4ef802313d60dfc24b804d13e2608402c88bf13ca017492a89ed0aee1ac407e89d480bb000401189eb13ee132c1bf8207036a02da026c0010996008c1bf804d0002132c011837f13d627dc10380b7040e00044fb802313d60bcc24b84cb06fe1afc1c5982d13da) (q (ReplayFast.packedGroup 6 0x6c07e9683018202ec28493ef026200ec01380950ad25c140d184ed02b21a5c10989290456047413783e08037001c01e81e5256a001400d842b00b64fba00dc0710036159c21f815d000e00f40f2849d01e6001407d8073025600ac7aa81d90242007c0b796570262068cbe28235036a00bc49481c503bd00be8ce91a11e1a466c82d840f037a3d1a00fc0fb1eaa0484003803b016a06ec02a83692e46082402c8011076624a40c881a12e0a047435e401b800e00f4aeb81e4801b001c01e8110800b01c400380050232015c0e4860d0c0210b4218849d006e044c2b382e903b207ac0ed8059045a05e2002c00503de0c8c6b7801f035e04fc1ea4005803e001c0ae80f3007a015c0e484cb000a00bc00d81051d263c448e0914500820caca73835d251243a410a911704da0032020d0631e22001c3ef87ff035a068c0428145191e1e743c287692369006e0ae80070082395c76a9051011201343ef801b044a06b4af781a305521ccc008950f02490136828831f29ce39dc94481b5009a413a020c1891d0a38740468041063e539c73b9289036a39ec026d73b05620072020c0070fbe089449d95ef035a0aa415883b31cf60294092402f80ae00140ae800701e65814284801f0ad205340a7802f009a0c441928040809b001c07996050392015c1978e6927dd00be02b8007007a03cc0c080bd09de4abc0d183830d79001602b8509003e59ec0ae8057039200bc0188005000e00f4196832306520134386803b093a0ddc17e823b00a6068c0c184ef08f24fba029c05706520c8c1c58007007a03cc0dc811f036e08d409f814b0c1a38cc0df83c7017a019406485d300a62dda032d12108060c22026c007044e0ecc494801104ce06ec6e48f1b22ea3a7c89090ef027e0ffc0708e1323b9001600380048063001c16082c7250a056411a402f86520c8c19680570996001c01e801f1bf200c4113835f2e760074026823503460194c1582110426060c041802f07ba4fba032cdf90e6601947f791012276051464783410ff50196032806f04da38741588e7a80df3b9415890dc80cb166c003803d149e29bc03782b100ca4372037ceef1d9a0d047824065811a0ac4156910d1cf63fa46b981450212323c3cf87990f3a1efc9ca87a10f0a079cbf481711ee2187448b83c4809b0dc4b8e826e8063001c133803b0136088c1d989292e3a43bc78d914904de039400640198032060200fc00700e2057407b81a100ae04c4284942709de006609a8030800f015c0d3800700ca007c21d856702ba03bc02b81c90d9612742768091029202840d085f70c123ab40b09373113d001e0378065003e10ec00c80710ace0574077805703921b2c24e84ed01220ddc08581a1000e509c0b093732422013402a818d1e7d01c60d3805680df007c00c81e50a1201bc0cd83d480df007c3f380ee80cb007c0778057087623fa01cd07b20ee3b5c82c906f210a039c01c844e80230ecc494801080bb14243e7401f803e015e02b81e4803f01bc28488570ad20724032801e804751f40da4015800606d2002d7bf0029000e0b683b28003081c01180010006001402e815502a2272202ec023000201a44e4400593aa00b400286c100ba188c01180050e4e000c4f489eb13ce125cbf6839f012e04ec22889ee80bb00b402e807100060834002802300021c9c0c389e913d627944f693310d621d9427b88c307165d644e68097025901c6011834f000901764f9805d000a008c1f7405d805a27aa011c0770046001402e855913ce000c4f78135041627cc4ea850907aa07240e3812900e201444f6988f139901764f780050046000c105807f00d2272431189f30d5a0d7c323935f0cfe4bac1c589e51b624fc43bf89ec80470014001805d1a710016001803d13ed000e0018001000a008c1d5811500d200ec0cc4023840e000c0009445000627a400080b913ee001408a973106220e2cbfa802313d5000e00280030a220bac0e48064800701d405c819500ea01a4103800500060454b98838b13e61ab41f298c5116622c49b3885f13aa60d44f7407580de0fea002c01913ee001403d843b01de0004188870d00ea5d640e18087007615aa043c097139a03bc03d800106221c3444c812680eb10ec077864100f600041c5839513d2272428d89eb06fe0d0c03a94c313c901ee077807b13be27dc0bf89d503c61b0418588c1117e4d9c3f687e711da04bc1ef8349069a111c2d2889113dd01ee23180ee80eb275c3208207027227b2020c32f0936060c18983391ad21b0c0204059846e3552022d01b0b16011a016c099093e150c9f1821d008a00b401b81550d9d001693a8004808b49d402280b90166552c03a40458132016201fc0cf317900f600c823102ea00fc0638000805b00b401f87370a860312016c117015d006e82a801b20a100460d8802d0ac61594008403180e211e2016d1e1007e00b40f2800118ba0dfa016c7e700f600fc1fd807b008a06c40db850909de071c400946326e600f406c832906565814018802d035901160d881b70a12538427781c701ee20049f7935126e600f406d80d908e211ccaeb8f3f006203bc0e081eb00e2089c02280a30c7211e203dd7c50c06098c12e81b1036e03dc06e98bf007a0d4203bc09913d501ae89b91e7056e3cca025c3d5033a012a034c2b501de) (ReplayFast.packedGroup 5 0x4c494809301d1000e00582270622000c11a8015000a015cb9d81a30392006ca3281c7039200140038565088a01144d78046802b001400b96570016089c1b983d500ae1384061400b80ae001400581d705d9002e0019489036a001c079803d000a0724c5e86a30016595ca638101087e0ecc49481230ac600ba005c00701e60014c5e8313000652240da8057007a002c26e813b0ac653840d181a1039a0b74741820e802700141d989291a31000e001800f800e03ca005c005076606d42e140038c1a182c00380030016004c00781c9000a0054113837504ba006c130800f0c0617ec00381c7003e162c054401f800e517c02181cf0666055cc60401ba0360bf200ac00f002a000c30185fb000a001c01184dd003603fc081401b801e0014c5e86a90d3a180c2fd8007087601f402b8563038e3a0c03c89af09d9005607d9440801f000c0028015001e0a5cb2b81b2801f00540018603000a001c113837504c2098c0078333003602fc049829502f2063c2c8843b216d006e0028017853210ec2ed400f802a089c12e800300161834301860b0bf60014a68977d03aa023c2d88291055e003a00ac003001618343058007002701a40b6803d1251000e0028007007a004c001801506f6516c0e594e729a20bb40c28016802b001c01e80130c1a180c30585fb000a0ecc00a825f058601f40a140038c1a182c00380690005004e1b883b304a6089a005c005001610ec69b856728c6015a005c0050016048c69b860d0c06182c2fd81c9011e2442005c6030c1617ec002800700fa022c03c8d190476015c0e381c9080e01b46c24005800e001401e843b01e6015c289801b0016063c0f0971d2c0a007c0128929002500960f08079047601a477080f901fe06ca00fc007007a0ecc1b88069009d004e26591db224a45dc7528049043612ec01980ed049e477a005c01b000a10ec02b84cb000e03cc01e801f002e002c1d989290022068425f80ab28ae3c7c8e691db1b9e41ac00980610646052c8ea4013802608bc0cb823c8017001400f8017039200ecc978005003e005c01d97c5034611140d28311070e0cb419480570876006c00e870d0392132c003800b00620bf476482150476060c0c58cdb081a00e4012802b2032408c72290272002009c0a98066805700ac3c9810901c64fca013d02308ca3b42012d2210f2640c2005c005002e11140e4801b00ae10ec28984cb000e011c0fa982b135e5c1410a8cdb1d9200940058cf7088603ac01585450e5e009a015c145028e463a013c5451052211a00fc4bb0009006e0038005087607ecbdf80aa800b01c4003803d03ca1274079800501f6))) (q (ReplayFast.packedGroup 4 0x2b4959400d907648e4002800302f6001c2ac864d25ce032409d825d05ba07f498e8ba88017000c25d800502f6066c02b84ef07be057405c81c9096a0ddc359800f08760674a228311023e06e40b4800700165814006813b038a09749fe841905ba0e2c93e81fd03261e9c3d19367266e004c98e98090c923082009c00302d23134c6b8bf48023000c0b48195175a5bfc5c9400d800a0074bf2806a80170014001800703da03d4025801c800b001c0798007007a00340018071000a0674086819b000e00b40f2872d0fba05f40cf84ef013e0274102805d2e16200404194e70876083c005892902760b72005c00300e2066c01a806315e90016002843b28c60792002c00300e2066c00381e5033e0674a7098bd044e056449481e509963e9c217901480070014001843b28ca015a001c003000e043c005813b019601f4010400b8006001c0089777007a043c009800b0766056cc054011801e000c003800500ae071c00b8563002206ecb0281290a6600fa008c007007a000cbbb8017087607ec00881a10766003c00a810f02b607740f88106802b0054038401780ae0014a32401580065ddc0148007007a00140e480150176005c21d81fb12520ecc499401780ae00540e4802901760014488856728c5005600280808017000c002800703f2) (q (ReplayFast.packedGroup 3 0x1c0a6813d000600143868167029e03fc0058005000600ec0b9819d0622516c00d833320360de416e81d10161003600580050006001c006819d03d200741888333251610ec137400d82c610ec001819d0019002e001815d033a002c006c0030336001c02b81c902624fbc09a91d90031002e002800302ba0674188810d000e10ec006860d25660cb402b854d00162054028805f063900362a68003033a001c102800b8372000c0b4811f000a02e4007843b02f60724009838b03261e8c99b800b0976066c02b84ef07be12d41bb86b3033a0654008800302d2064c3d588b70f460034a5e81fe80270014a2280072eb2) (ReplayFast.packedGroup 2 0x80710006067c00680ff0012002c0028003000e003c034831128b6006c19983790276067494582dc801b001c00680470012002c001819b000a071c0e480f300ae0c440e98333008a576cb4084ee801300340058005000e0c44022800928bd003600680070022058c0aa96048023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36572 : (runProg 6 (evenMask 217) (s36572,get4 s36572 0) p36572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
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
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h104 h106 h111 h112 h115
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have good : Claims4 f s36572 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R Z7247 u64 64),(R u1 Z5 1)⟩,⟨Z935,(R (R Z4844 u78 78) u115 115),(R Z7821 u104 104),Z935⟩,⟨(R u4 Z1822 4),(R Z5720 u115 115),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z6682,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3809,(R (R Z7394 u46 46) u64 64),(R u68 Z172 68)⟩,⟨Z1105,Z5179,Z1105,Z1105⟩,⟨Z2031,Z5966,Z2031,Z2031⟩,⟨(R u57 Z2914 57),Z6820,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4203 u32 32) u96 96),(R Z7574 u46 46),(R Z384 u104 104)⟩,⟨Z1231,(R Z5452 u91 91),Z1231,Z1231⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6220 u46 46),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6985,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z654,Z4489,(R Z7715 u111 111),Z654⟩,⟨Z1495,(R (R Z5594 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6454,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,Z7109,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R (R Z7280 u104 104) u111 111),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R Z4873 u78 78),(R (R Z7847 u64 64) u111 111),(R u4 Z984 4)⟩,⟨(R Z1865 u104 104),Z5751,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2761 53),Z6732,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z3860,Z7439,Z225⟩,⟨Z1125,(R (R Z5235 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6028 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2940 121),(R Z6853 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4350 u91 91) u115 115),(R Z7601 u46 46),(R Z461 u26 26)⟩,⟨(R u90 Z1319 90),(R Z5486 u91 91),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u106 Z2284 106),(R Z6280 u46 46),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3206 u122 122),(R Z7015 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u79 Z736 79),Z4610,(R Z7738 u111 111),(R u79 Z736 79)⟩,⟨Z1564,(R (R Z5622 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2635,Z6514,Z2635,Z2635⟩,⟨Z3443,Z7140,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3722,Z7302,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z4900 u78 78),Z1023,Z1023⟩,⟨Z1937,Z5814,Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6754,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3884,Z7466,(R Z280 u78 78)⟩,⟨Z1156,Z5266,Z1156,Z1156⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6090 u111 111),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z3012 57),Z6886,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4424 u32 32) u96 96),Z7643,(R u4 Z548 4)⟩,⟨Z1349,(R (R Z5520 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2347 u111 111),(R Z6336 u46 46),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7052 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R (R Z782 u15 15) u32 32) u48 48),(R Z4702 u115 115),(R (R Z7763 u46 46) u111 111),(R (R (R Z782 u15 15) u32 32) u48 48)⟩,⟨(R u65 Z1700 65),(R (R (R Z5645 u32 32) u96 96) u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2684,(R Z6568 u64 64),Z2684,Z2684⟩,⟨Z3496,(R (R Z7169 u46 46) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3763,Z7357,(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,Z5859,Z1982,Z1982⟩,⟨Z2869,Z6782,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z335 4),(R Z4130 u91 91),Z7503,(R u4 Z335 4)⟩,⟨Z1183,(R Z5423 u91 91),Z1183,Z1183⟩,⟨Z2219,(R Z6154 u46 46),Z2219,Z2219⟩,⟨Z3083,Z6944,Z3083,Z3083⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4453 u32 32) u96 96),(R (R Z7682 u46 46) u111 111),(R u68 Z587 68)⟩,⟨Z1450,Z5558,Z1450,Z1450⟩,⟨(R u112 Z2492 112),(R Z6398 u64 64),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3331,Z7073,Z3331,Z3331⟩⟩,⟨⟨(R Z885 u26 26),(R Z4814 u78 78),(R (R Z7791 u46 46) u111 111),(R Z885 u26 26)⟩,⟨Z1771,Z5677,Z1771,Z1771⟩,⟨(R u53 Z2724 53),(R Z6630 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3546,Z7217,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3606,Z7252,(R u1 Z11 1)⟩,⟨Z944,(R Z4848 u78 78),(R (R Z7829 u46 46) u64 64),Z944⟩,⟨(R u4 Z1831 4),Z5728,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),(R Z6694 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3828,(R Z7407 u46 46),(R u1 Z176 1)⟩,⟨Z1113,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1113,Z1113⟩,⟨Z2040,Z5986,Z2040,Z2040⟩,⟨(R u57 Z2920 57),(R Z6835 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4222,Z7578,(R u1 Z398 1)⟩,⟨Z1235,(R Z5462 u91 91),Z1235,Z1235⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6232 u64 64),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6990,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z660,Z4506,(R (R Z7722 u64 64) u104 104),Z660⟩,⟨Z1499,(R (R Z5599 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2581,(R Z6470 u104 104),Z2581,Z2581⟩,⟨Z3390,Z7123,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R (R Z7287 u46 46) u111 111),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R Z4879 u78 78),(R (R Z7851 u46 46) u64 64),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z5793,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),Z6736,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z249,Z3868,(R Z7447 u104 104),Z249⟩,⟨Z1129,(R (R Z5241 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6042,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R Z6865 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4368 u91 91),(R Z7612 u104 104),(R u90 Z469 90)⟩,⟨(R u90 Z1326 90),(R Z5505 u91 91),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2308,(R Z6292 u64 64),Z2308,Z2308⟩,⟨Z3231,(R (R Z7026 u64 64) u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u79 Z743 79),Z4626,(R Z7745 u111 111),(R u79 Z743 79)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R (R Z5627 u32 32) u96 96) u115 115),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2668,Z6526,Z2668,Z2668⟩,⟨Z3456,(R Z7148 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3729,Z7310,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1033 53),(R Z5068 u115 115),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1949 u46 46),Z5826,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2818 53),Z6766,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3954 u115 115),Z7472,(R Z303 u15 15)⟩,⟨Z1161,Z5282,Z1161,Z1161⟩,⟨(R (R u106 Z2188 106) u122 122),Z6102,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u121 Z3026 121),Z6904,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4433 u32 32) u96 96),(R Z7656 u46 46),(R u4 Z557 4)⟩,⟨Z1364,Z5531,Z1364,Z1364⟩,⟨(R u106 Z2379 106),(R Z6348 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u112 Z3293 112),Z7057,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R (R Z4755 u32 32) u78 78) u96 96),(R (R Z7767 u64 64) u111 111),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1718,(R (R Z5649 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2705,(R Z6588 u46 46),Z2705,Z2705⟩,⟨Z3503,Z7178,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,(R Z7366 u46 46),(R u68 Z160 68)⟩,⟨Z1077,(R (R Z5123 u32 32) u96 96),Z1077,Z1077⟩,⟨Z1995,(R Z5864 u115 115),Z1995,Z1995⟩,⟨(R Z2881 u64 64),Z6788,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4140 u32 32) u96 96),(R Z7527 u46 46),(R u4 Z345 4)⟩,⟨Z1205,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1205,Z1205⟩,⟨Z2230,(R Z6166 u64 64),Z2230,Z2230⟩,⟨Z3087,Z6961,Z3087,Z3087⟩⟩,⟨⟨Z599,(R (R Z4459 u32 32) u96 96),(R (R Z7686 u64 64) u111 111),Z599⟩,⟨Z1471,Z5575,Z1471,Z1471⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6414,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3341,(R Z7079 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z891,(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z7796 u64 64),Z891⟩,⟨Z1787,(R Z5693 u115 115),Z1787,Z1787⟩,⟨(R u53 Z2729 53),Z6646,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3557,(R Z7223 u46 46),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z7259 u104 104),(R u1 Z15 1)⟩,⟨(R (R Z968 u91 91) u115 115),(R (R Z4854 u78 78) u115 115),(R (R Z7834 u104 104) u111 111),(R (R Z968 u91 91) u115 115)⟩,⟨(R u4 Z1837 4),Z5739,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R (R Z6708 u64 64) u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z206 65),Z3833,(R Z7419 u46 46),(R u65 Z206 65)⟩,⟨Z1117,(R Z5214 u91 91),Z1117,Z1117⟩,⟨(R Z2055 u48 48),Z6002,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2927 57),Z6843,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7587 u64 64),(R u65 Z422 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5476 u91 91) u115 115),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u112 Z2274 112),Z6250,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6997 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z669,Z4544,(R (R Z7727 u46 46) u111 111),Z669⟩,⟨Z1510,(R (R Z5604 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2602,Z6486,Z2602,Z2602⟩,⟨Z3417,Z7128,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R (R Z7291 u64 64) u111 111),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),(R (R Z4889 u78 78) u115 115),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5804,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),Z6740,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z257,Z3876,Z7451,Z257⟩,⟨Z1135,(R (R Z5245 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u106 Z2166 106),Z6058,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2951 57),(R (R Z6873 u64 64) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4374,(R Z7626 u64 64),(R Z514 u15 15)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5510 u32 32) u96 96),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R Z2320 u46 46),Z6306,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3235 u64 64),(R (R Z7033 u46 46) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4643,(R Z7751 u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u79 Z1599 79),(R (R Z5631 u32 32) u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2673,Z6538,Z2673,Z2673⟩,⟨Z3471,(R Z7157 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3737,(R Z7339 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1044,(R Z5100 u91 91),Z1044,Z1044⟩,⟨Z1969,Z5833,Z1969,Z1969⟩,⟨(R u53 Z2822 53),Z6770,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z309 79),(R (R (R Z3999 u32 32) u78 78) u96 96),(R Z7479 u46 46),(R u79 Z309 79)⟩,⟨Z1175,Z5291,Z1175,Z1175⟩,⟨Z2196,Z6118,Z2196,Z2196⟩,⟨Z3052,(R Z6916 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4437 u32 32) u96 96),(R Z7663 u46 46),(R u4 Z564 4)⟩,⟨Z1404,Z5538,Z1404,Z1404⟩,⟨(R u112 Z2388 112),Z6362,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3301,Z7063,Z3301,Z3301⟩⟩,⟨⟨(R u65 Z840 65),(R Z4780 u78 78),(R Z7778 u46 46),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),Z5655,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2713 u115 115),Z6602,(R Z2713 u115 115),(R Z2713 u115 115)⟩,⟨Z3531,Z7190,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R Z7379 u46 46),(R u68 Z164 68)⟩,⟨Z1093,Z5134,Z1093,Z1093⟩,⟨Z2016,(R Z5868 u115 115),Z2016,Z2016⟩,⟨Z2900,(R Z6792 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z352 4),Z4166,(R Z7542 u46 46),(R u4 Z352 4)⟩,⟨Z1211,(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),Z1211,Z1211⟩,⟨(R Z2238 u111 111),Z6182,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3098,(R Z6968 u111 111),Z3098,Z3098⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4464 u32 32) u96 96),(R Z7696 u64 64),(R Z625 u15 15)⟩,⟨Z1475,Z5584,Z1475,Z1475⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6430,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3355,Z7087,Z3355,Z3355⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z7806 u104 104),(R u90 Z899 90)⟩,⟨Z1796,Z5697,Z1796,Z1796⟩,⟨(R u53 Z2736 53),(R (R Z6658 u46 46) u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3579,(R Z7237 u64 64),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7271 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z4858 u78 78),(R (R Z7838 u46 46) u104 104),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z5745 u115 115),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),Z6721,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3840,(R Z7428 u104 104),(R u65 Z213 65)⟩,⟨Z1121,Z5224,Z1121,Z1121⟩,⟨(R u57 Z2100 57),(R Z6016 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),(R Z6847 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4336 u91 91),(R Z7594 u111 111),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5480 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6266,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3183 u46 46),(R Z7003 u104 104),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z678 u46 46),Z4590,Z7733,(R Z678 u46 46)⟩,⟨Z1535,(R (R Z5617 u32 32) u96 96),Z1535,Z1535⟩,⟨(R Z2610 u122 122),Z6498,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3424,(R Z7134 u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3696,Z7296,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4894 u78 78) u115 115),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),(R Z5808 u115 115),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2789 117),(R Z6745 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3880,(R Z7457 u46 46),(R Z275 u78 78)⟩,⟨Z1151,Z5254,Z1151,Z1151⟩,⟨(R u106 Z2173 106),Z6074,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3002 57),(R Z6879 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4406,(R Z7632 u64 64),(R Z519 u15 15)⟩,⟨Z1343,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1343,Z1343⟩,⟨(R Z2342 u111 111),Z6322,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3246,Z7042,Z3246,Z3246⟩⟩,⟨⟨Z758,Z4683,(R (R Z7758 u64 64) u104 104),Z758⟩,⟨(R u1 Z1668 1),(R (R Z5641 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2678,(R Z6556 u46 46),Z2678,Z2678⟩,⟨Z3489,(R Z7163 u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3750,(R Z7352 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),Z5112,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1973 u104 104),(R Z5854 u115 115),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2846 117),Z6777,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4016 u78 78),(R Z7488 u64 64),(R u79 Z322 79)⟩,⟨Z1179,Z5310,Z1179,Z1179⟩,⟨Z2210,Z6138,Z2210,Z2210⟩,⟨(R Z3074 u64 64),Z6933,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4448 u32 32) u96 96),(R Z7672 u64 64),(R u68 Z580 68)⟩,⟨(R u90 Z1435 90),Z5551,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2415,(R Z6386 u46 46),Z2415,Z2415⟩,⟨(R Z3312 u96 96),Z7069,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4805 u78 78) u91 91),(R (R Z7784 u104 104) u111 111),(R u65 Z854 65)⟩,⟨(R u106 Z1752 106),Z5672,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2717 u115 115),(R Z6618 u111 111),(R Z2717 u115 115),(R Z2717 u115 115)⟩,⟨Z3539,(R Z7198 u46 46),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,(R Z7388 u46 46),(R u68 Z168 68)⟩,⟨Z1101,Z5157,Z1101,Z1101⟩,⟨(R Z2026 u104 104),(R Z5950 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2908 u104 104),Z6808,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4194 u91 91),(R Z7560 u64 64),(R u68 Z366 68)⟩,⟨Z1221,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1221,Z1221⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨(R Z3102 u122 122),(R Z6978 u46 46),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4468 u32 32) u96 96),(R Z7708 u46 46),(R u79 Z640 79)⟩,⟨Z1481,(R (R Z5589 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6442,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,Z7097,Z3375,Z3375⟩⟩,⟨⟨(R u90 Z908 90),(R Z4838 u78 78),(R (R Z7814 u46 46) u64 64),(R u90 Z908 90)⟩,⟨(R Z1815 u115 115),(R Z5701 u115 115),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u117 Z2740 117),(R (R Z6670 u64 64) u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3585,Z7243,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7248,(R u1 Z7 1)⟩,⟨Z938,(R Z4845 u78 78),(R (R Z7822 u64 64) u104 104),Z938⟩,⟨(R u4 Z1825 4),Z5721,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),(R Z6686 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3823,(R (R Z7396 u64 64) u111 111),(R u68 Z173 68)⟩,⟨Z1107,(R Z5183 u115 115),Z1107,Z1107⟩,⟨Z2033,Z5970,Z2033,Z2033⟩,⟨(R u57 Z2916 57),(R Z6823 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z387,(R (R Z4204 u32 32) u96 96),(R Z7575 u111 111),Z387⟩,⟨(R Z1232 u96 96),(R Z5453 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2266 u42 42),(R Z6222 u111 111),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6986 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z655,Z4490,Z7716,Z655⟩,⟨Z1496,(R (R Z5595 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6458,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,(R Z7114 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R (R Z7282 u64 64) u104 104),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z4874 u78 78),(R Z7848 u64 64),(R u4 Z986 4)⟩,⟨Z1871,Z5752,Z1871,Z1871⟩,⟨(R u53 Z2762 53),Z6733,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z3861,(R Z7440 u46 46),Z228⟩,⟨Z1126,(R (R Z5236 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6030,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2941 121),Z6854,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4352 u91 91) u115 115),(R Z7602 u111 111),(R Z462 u42 42)⟩,⟨(R u90 Z1320 90),(R Z5487 u91 91),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u112 Z2285 112),(R Z6282 u111 111),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3207 u122 122),(R Z7018 u46 46),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u79 Z737 79),Z4612,Z7739,(R u79 Z737 79)⟩,⟨Z1566,(R (R Z5623 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2639,(R Z6518 u46 46),Z2639,Z2639⟩,⟨Z3451,(R Z7141 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3725,(R Z7303 u46 46),Z88⟩,⟨(R u53 Z1027 53),(R Z4902 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1945 u46 46),Z5815,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),(R Z6760 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z281,Z3885,(R Z7467 u64 64),Z281⟩,⟨Z1157,Z5267,Z1157,Z1157⟩,⟨(R (R u106 Z2185 106) u122 122),Z6094,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z3013 57),Z6891,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4425 u32 32) u96 96),Z7647,(R u4 Z551 4)⟩,⟨Z1353,Z5523,Z1353,Z1353⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z6338 u111 111),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨(R Z3263 u111 111),Z7053,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4708 u115 115),(R Z7764 u46 46),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u65 Z1703 65),(R (R (R Z5646 u32 32) u96 96) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2692,Z6570,Z2692,Z2692⟩,⟨Z3498,(R Z7170 u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3775,(R Z7358 u46 46),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z5860,Z1984,Z1984⟩,⟨Z2871,Z6783,Z2871,Z2871⟩⟩,⟨⟨(R u4 Z339 4),Z4134,(R Z7508 u46 46),(R u4 Z339 4)⟩,⟨Z1186,(R Z5427 u91 91),Z1186,Z1186⟩,⟨Z2223,(R Z6156 u46 46),Z2223,Z2223⟩,⟨Z3084,(R Z6945 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4454 u32 32) u96 96),(R Z7683 u46 46),(R u68 Z589 68)⟩,⟨Z1455,Z5562,Z1455,Z1455⟩,⟨(R u112 Z2493 112),Z6402,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3335,(R Z7076 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z887,(R Z4818 u78 78),(R Z7792 u46 46),Z887⟩,⟨Z1773,Z5679,Z1773,Z1773⟩,⟨(R u53 Z2725 53),Z6634,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3547,Z7219,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7253 u46 46),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R Z4850 u78 78),(R Z7830 u111 111),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),Z5730,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3829,Z7411,(R u1 Z180 1)⟩,⟨Z1114,(R Z5210 u91 91),Z1114,Z1114⟩,⟨Z2042,Z5990,Z2042,Z2042⟩,⟨(R u57 Z2921 57),(R Z6838 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4230,(R Z7582 u104 104),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z5463 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2270 106),Z6234,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z663,Z4520,(R Z7723 u46 46),Z663⟩,⟨Z1500,(R (R Z5600 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2582,(R Z6478 u46 46),Z2582,Z2582⟩,⟨Z3412,(R Z7124 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R Z7288 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R Z4880 u78 78),(R (R Z7852 u64 64) u111 111),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),Z5794,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2782 117),Z6737,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z250,Z3873,Z7448,Z250⟩,⟨Z1130,(R (R (R Z5242 u32 32) u96 96) u115 115),Z1130,Z1130⟩,⟨(R u121 Z2126 121),Z6046,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6868 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R Z4369 u32 32) u96 96),(R (R Z7619 u46 46) u104 104),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u90 Z1328 90),(R Z5506 u91 91),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2316 u46 46),Z6294,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3232 u64 64),(R Z7028 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),Z4634,(R Z7747 u64 64),(R u79 Z745 79)⟩,⟨(R u79 Z1593 79),(R (R Z5628 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2670,(R Z6530 u64 64),Z2670,Z2670⟩,⟨Z3458,Z7150,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3732,(R Z7316 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z5069,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,(R Z5828 u115 115),Z1957,Z1957⟩,⟨(R u53 Z2819 53),Z6767,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,(R Z3994 u78 78),(R (R Z7475 u46 46) u104 104),Z304⟩,⟨Z1163,(R Z5287 u115 115),Z1163,Z1163⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨(R u121 Z3028 121),Z6910,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4434 u32 32) u96 96),(R Z7657 u111 111),(R u4 Z560 4)⟩,⟨Z1367,Z5533,Z1367,Z1367⟩,⟨(R u106 Z2380 106),Z6350,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3295,Z7058,Z3295,Z3295⟩⟩,⟨⟨(R u1 Z814 1),(R Z4764 u78 78),(R Z7768 u64 64),(R u1 Z814 1)⟩,⟨Z1724,(R (R Z5650 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2707,(R Z6589 u111 111),Z2707,Z2707⟩,⟨Z3505,(R Z7184 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3782,(R Z7369 u64 64),(R u68 Z161 68)⟩,⟨Z1082,(R (R Z5124 u32 32) u96 96),Z1082,Z1082⟩,⟨Z1998,(R Z5865 u115 115),Z1998,Z1998⟩,⟨(R Z2883 u64 64),(R Z6789 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4142,(R Z7528 u111 111),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2235,(R Z6168 u64 64),Z2235,Z2235⟩,⟨Z3095,Z6964,Z3095,Z3095⟩⟩,⟨⟨Z606,(R (R Z4460 u32 32) u96 96),Z7688,Z606⟩,⟨Z1472,Z5576,Z1472,Z1472⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6418,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3351,Z7080,Z3351,Z3351⟩⟩,⟨⟨(R u90 Z892 90),(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z7797 u104 104),(R u90 Z892 90)⟩,⟨Z1788,Z5694,Z1788,Z1788⟩,⟨(R u53 Z2731 53),(R Z6650 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3574,(R Z7226 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,(R Z7261 u46 46),(R u1 Z16 1)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z4855 u78 78),(R Z7835 u104 104),(R (R Z969 u91 91) u115 115)⟩,⟨(R u4 Z1838 4),Z5740,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R Z6710 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3835,Z7421,(R u65 Z207 65)⟩,⟨Z1118,(R Z5218 u91 91),Z1118,Z1118⟩,⟨(R Z2056 u48 48),(R Z6006 u104 104),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2928 57),(R Z6844 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4322 u91 91),Z7588,(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5477 u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u112 Z2275 112),Z6254,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3180 u64 64),(R Z6998 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),Z4549,(R (R Z7729 u46 46) u64 64),(R Z675 u46 46)⟩,⟨Z1520,(R (R Z5605 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2605,(R Z6490 u64 64),Z2605,Z2605⟩,⟨Z3418,(R Z7131 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3691,(R Z7292 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4890 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z5805,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2786 117),(R Z6742 u104 104),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z258,Z3877,(R Z7452 u64 64),Z258⟩,⟨Z1137,(R (R Z5246 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u106 Z2167 106),Z6062,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2999,(R Z6874 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R Z515 u15 15),Z4386,(R (R Z7627 u46 46) u111 111),(R Z515 u15 15)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5512 u32 32) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2321,Z6310,Z2321,Z2321⟩,⟨Z3237,(R (R Z7035 u64 64) u111 111),Z3237,Z3237⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4676 u115 115),(R Z7753 u64 64),(R (R u79 Z755 79) u111 111)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5638 u32 32) u96 96) u115 115),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2674,(R Z6546 u104 104),Z2674,Z2674⟩,⟨Z3472,(R (R Z7159 u46 46) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3738,(R Z7342 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5101 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1970,Z5835,Z1970,Z1970⟩,⟨(R u117 Z2834 117),(R Z6773 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u79 Z315 79),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z7483 u46 46) u111 111),(R u79 Z315 79)⟩,⟨Z1176,(R Z5303 u115 115),Z1176,Z1176⟩,⟨Z2197,Z6122,Z2197,Z2197⟩,⟨Z3066,Z6922,Z3066,Z3066⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4438 u32 32) u96 96),(R Z7666 u64 64),(R u4 Z566 4)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5539,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u106 Z2391 106),Z6370,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u112 Z3302 112),(R Z7064 u46 46),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4799 u78 78) u91 91),(R Z7779 u111 111),(R u65 Z843 65)⟩,⟨(R u106 Z1743 106),Z5659,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2714 u115 115),(R Z6606 u104 104),(R Z2714 u115 115),(R Z2714 u115 115)⟩,⟨Z3534,Z7191,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R (R Z7384 u46 46) u104 104),(R u68 Z165 68)⟩,⟨Z1097,Z5135,Z1097,Z1097⟩,⟨Z2022,Z5869,Z2022,Z2022⟩,⟨Z2903,Z6798,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z353 4),(R Z4170 u115 115),(R Z7546 u104 104),(R u4 Z353 4)⟩,⟨Z1212,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1212,Z1212⟩,⟨Z2239,Z6190,Z2239,Z2239⟩,⟨(R Z3099 u122 122),(R Z6970 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4465 u32 32) u96 96),(R Z7699 u104 104),(R u79 Z637 79)⟩,⟨Z1476,Z5585,Z1476,Z1476⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z6433 u46 46),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3357,(R Z7091 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z901 90),(R (R (R Z4835 u32 32) u78 78) u96 96),Z7810,(R u90 Z901 90)⟩,⟨Z1802,(R Z5698 u115 115),Z1802,Z1802⟩,⟨(R u117 Z2737 117),(R (R Z6662 u104 104) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3581,Z7238,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7275 u111 111),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z4868 u78 78),(R (R (R Z7839 u46 46) u64 64) u104 104),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),(R Z5746 u115 115),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R Z6725 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3854,(R Z7430 u46 46),(R u65 Z214 65)⟩,⟨Z1122,Z5226,Z1122,Z1122⟩,⟨(R u57 Z2102 57),(R Z6018 u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),(R Z6850 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4338 u91 91),(R Z7596 u64 64),(R u65 Z431 65)⟩,⟨(R u90 Z1315 90),(R Z5482 u91 91),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6270 u104 104),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3199,(R Z7005 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z732 79),Z4600,(R Z7735 u104 104),(R u79 Z732 79)⟩,⟨(R u90 Z1544 90),(R (R Z5619 u32 32) u96 96),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R Z2611 u122 122),Z6502,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3425,Z7135,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3716,Z7297,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4895 u78 78) u115 115),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),(R Z5810 u115 115),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2805,Z6746,Z2805,Z2805⟩⟩,⟨⟨(R Z276 u78 78),Z3881,Z7459,(R Z276 u78 78)⟩,⟨Z1152,Z5259,Z1152,Z1152⟩,⟨(R u106 Z2175 106),(R Z6078 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3003 57),(R (R Z6880 u46 46) u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4411,(R Z7639 u46 46),(R u79 Z526 79)⟩,⟨Z1344,(R (R Z5517 u32 32) u96 96),Z1344,Z1344⟩,⟨(R Z2344 u111 111),(R Z6326 u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3258 u111 111),Z7043,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4688,(R Z7759 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R u65 Z1689 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,(R Z6558 u111 111),Z2679,Z2679⟩,⟨Z3491,(R Z7166 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3752,Z7353,(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),Z5114,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1974 u104 104),(R Z5855 u115 115),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2847 117),(R Z6778 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4018 u78 78),Z7492,(R u79 Z327 79)⟩,⟨Z1180,Z5312,Z1180,Z1180⟩,⟨Z2212,Z6142,Z2212,Z2212⟩,⟨Z3076,Z6934,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4449 u32 32) u96 96) u115 115),(R (R Z7674 u46 46) u104 104),(R u68 Z581 68)⟩,⟨(R u90 Z1436 90),Z5553,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2418,(R Z6388 u46 46),Z2418,Z2418⟩,⟨Z3319,Z7070,Z3319,Z3319⟩⟩,⟨⟨Z859,(R (R Z4810 u78 78) u91 91),(R (R Z7786 u64 64) u104 104),Z859⟩,⟨(R u106 Z1755 106),Z5674,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2718,Z6622,Z2718,Z2718⟩,⟨Z3540,Z7200,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,(R Z7391 u64 64),(R u68 Z169 68)⟩,⟨Z1102,(R Z5160 u115 115),Z1102,Z1102⟩,⟨(R (R Z2027 u104 104) u111 111),Z5954,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z2909 u104 104),(R Z6814 u46 46),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u68 Z371 68),Z4198,(R (R Z7561 u46 46) u111 111),(R u68 Z371 68)⟩,⟨Z1224,(R Z5443 u91 91),Z1224,Z1224⟩,⟨Z2252,(R Z6210 u104 104),Z2252,Z2252⟩,⟨(R Z3104 u122 122),(R Z6979 u111 111),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u79 Z641 79),Z4470,(R Z7712 u104 104),(R u79 Z641 79)⟩,⟨Z1484,(R (R Z5590 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6446 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,(R Z7103 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z913,(R Z4840 u78 78),(R Z7817 u64 64),Z913⟩,⟨(R Z1816 u115 115),Z5705,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u117 Z2741 117),(R (R Z6672 u64 64) u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3586,(R Z7244 u46 46),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,Z7249,(R u1 Z8 1)⟩,⟨Z940,(R Z4846 u78 78),(R Z7824 u111 111),Z940⟩,⟨(R u4 Z1827 4),Z5722,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z6688 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3826,(R Z7397 u64 64),(R u68 Z174 68)⟩,⟨Z1108,Z5190,Z1108,Z1108⟩,⟨Z2034,Z5974,Z2034,Z2034⟩,⟨(R u57 Z2917 57),(R Z6825 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4212,Z7576,(R u1 Z389 1)⟩,⟨(R Z1233 u96 96),(R Z5455 u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2267 u48 48),Z6226,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6988 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z657,Z4498,(R (R Z7719 u46 46) u104 104),Z657⟩,⟨Z1497,(R (R Z5596 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2560,Z6462,Z2560,Z2560⟩,⟨Z3386,Z7116,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7283 u46 46),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),(R Z4875 u78 78),(R (R Z7849 u46 46) u111 111),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z5790,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z6734,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z237,Z3862,Z7442,Z237⟩,⟨Z1127,(R (R Z5238 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u121 Z2121 121),Z6034,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z6855 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4354 u91 91),(R Z7604 u64 64),(R (R Z464 u26 26) u42 42)⟩,⟨(R u90 Z1322 90),(R Z5497 u91 91),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 Z2287 112),Z6286,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3209 u122 122),(R Z7021 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u79 Z739 79),Z4614,(R Z7740 u64 64),(R u79 Z739 79)⟩,⟨Z1568,(R (R Z5624 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2666,(R Z6520 u46 46),Z2666,Z2666⟩,⟨Z3452,Z7143,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3726,Z7305,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4903 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1947,Z5816,Z1947,Z1947⟩,⟨(R u53 Z2810 53),(R Z6763 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z291,Z3886,(R Z7468 u104 104),Z291⟩,⟨Z1158,Z5277,Z1158,Z1158⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6098 u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z3014 57),Z6899,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4426 u32 32) u96 96),(R Z7648 u46 46),(R u4 Z554 4)⟩,⟨Z1358,Z5529,Z1358,Z1358⟩,⟨(R u112 Z2376 112),Z6342,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3291,Z7055,Z3291,Z3291⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4722,(R (R Z7765 u46 46) u64 64),(R (R Z784 u32 32) u48 48)⟩,⟨Z1706,(R (R Z5647 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2703,(R Z6578 u104 104),Z2703,Z2703⟩,⟨Z3500,(R (R Z7171 u64 64) u111 111),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3776,Z7360,(R u4 Z158 4)⟩,⟨Z1070,(R (R Z5121 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1986,Z5861,Z1986,Z1986⟩,⟨Z2878,Z6784,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4137 u32 32) u96 96),(R Z7518 u46 46),(R u4 Z340 4)⟩,⟨Z1198,(R Z5429 u91 91),Z1198,Z1198⟩,⟨Z2224,(R Z6158 u111 111),Z2224,Z2224⟩,⟨Z3085,(R Z6955 u46 46),Z3085,Z3085⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4456 u32 32) u96 96),(R (R Z7684 u46 46) u64 64),(R u68 Z590 68)⟩,⟨Z1469,Z5565,Z1469,Z1469⟩,⟨(R u112 Z2496 112),Z6406,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3337,Z7077,Z3337,Z3337⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R Z7793 u46 46) u64 64),(R Z888 u26 26)⟩,⟨Z1777,(R Z5682 u115 115),Z1777,Z1777⟩,⟨(R u53 Z2726 53),(R Z6638 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3548,Z7220,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R Z7254 u111 111),(R u1 Z13 1)⟩,⟨(R Z966 u115 115),(R Z4851 u78 78),(R (R Z7831 u64 64) u111 111),(R Z966 u115 115)⟩,⟨(R u4 Z1834 4),Z5731,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R Z6702 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3830,Z7412,(R u1 Z186 1)⟩,⟨Z1115,(R Z5211 u91 91),Z1115,Z1115⟩,⟨Z2046,Z5994,Z2046,Z2046⟩,⟨(R u57 Z2922 57),Z6839,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4238,(R Z7584 u46 46),(R u65 Z418 65)⟩,⟨(R u57 Z1250 57),(R Z5473 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2271 106),Z6242,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6992,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z664,Z4529,(R Z7724 u111 111),Z664⟩,⟨Z1508,(R (R Z5602 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2583,(R Z6480 u46 46),Z2583,Z2583⟩,⟨Z3413,Z7126,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R (R Z7289 u46 46) u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R Z4881 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R Z5802 u115 115),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2783 117),Z6738,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z251,Z3874,(R Z7449 u46 46),Z251⟩,⟨Z1132,(R (R Z5243 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u121 Z2128 121),Z6050,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),(R (R Z6870 u46 46) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4370 u32 32) u96 96),(R (R Z7622 u64 64) u104 104),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u90 Z1331 90),(R Z5508 u91 91),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2318 u46 46),Z6298,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3233 u64 64),(R Z7030 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4638,Z7749,(R u79 Z748 79)⟩,⟨Z1594,(R (R Z5629 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2671,(R Z6532 u64 64),Z2671,Z2671⟩,⟨Z3469,(R Z7155 u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3733,(R Z7319 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),Z5070,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1959,(R Z5829 u115 115),Z1959,Z1959⟩,⟨(R u53 Z2820 53),Z6768,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z306 u15 15),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7477 u104 104),(R Z306 u15 15)⟩,⟨Z1169,Z5288,Z1169,Z1169⟩,⟨Z2191,Z6110,Z2191,Z2191⟩,⟨(R u121 Z3037 121),(R Z6913 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4435 u32 32) u96 96),Z7658,(R u4 Z561 4)⟩,⟨Z1394,Z5534,Z1394,Z1394⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6354,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u112 Z3296 112),Z7059,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4771 u32 32) u78 78) u96 96),(R Z7775 u64 64),(R u1 Z817 1)⟩,⟨(R Z1734 u42 42),(R (R Z5651 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2709,Z6594,Z2709,Z2709⟩,⟨Z3524,Z7186,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R Z7373 u46 46),(R u68 Z162 68)⟩,⟨Z1088,(R (R Z5125 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2000,(R Z5866 u115 115),Z2000,Z2000⟩,⟨Z2890,(R Z6790 u111 111),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z347 4),Z4154,(R Z7530 u64 64),(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2236 u111 111),Z6170,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3096,Z6966,Z3096,Z3096⟩⟩,⟨⟨Z608,(R (R Z4461 u32 32) u96 96),Z7692,Z608⟩,⟨Z1473,Z5582,Z1473,Z1473⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6422,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3352,(R Z7081 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z4832 u32 32) u78 78) u96 96),Z7801,(R u90 Z895 90)⟩,⟨Z1790,Z5695,Z1790,Z1790⟩,⟨(R u53 Z2732 53),(R Z6652 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3575,Z7227,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7264 u64 64),(R u1 Z18 1)⟩,⟨Z970,(R Z4856 u78 78),(R (R Z7836 u64 64) u104 104),Z970⟩,⟨(R u68 Z1848 68),Z5742,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z6716,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3837,Z7425,(R u65 Z208 65)⟩,⟨Z1119,(R Z5220 u91 91),Z1119,Z1119⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z6845 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4328 u91 91),Z7592,(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5478 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2276,Z6258,Z2276,Z2276⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7000 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4551,(R Z7730 u111 111),(R Z676 u46 46)⟩,⟨(R u90 Z1531 90),(R (R Z5606 u32 32) u96 96),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2607 u122 122),(R Z6492 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3420,Z7132,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3692,Z7294,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4891 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1911 117),Z5806,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2787 117),Z6743,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z264,Z3878,(R Z7455 u104 104),Z264⟩,⟨Z1141,Z5247,Z1141,Z1141⟩,⟨(R u106 Z2169 106),Z6066,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3000 57),(R Z6877 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z517,Z4397,(R (R Z7629 u46 46) u64 64),Z517⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5513 u32 32) u96 96),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2330,Z6314,Z2330,Z2330⟩,⟨Z3242,(R Z7036 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4681,(R (R Z7755 u46 46) u104 104),(R (R u79 Z756 79) u111 111)⟩,⟨Z1659,(R (R Z5639 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2675,Z6550,Z2675,Z2675⟩,⟨Z3475,(R Z7161 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3739,(R Z7349 u46 46),(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),(R (R Z5102 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1971 u104 104),Z5836,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2835 117),Z6774,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4003 u78 78),(R Z7484 u46 46),(R u79 Z316 79)⟩,⟨Z1177,(R Z5305 u115 115),Z1177,Z1177⟩,⟨Z2198,Z6126,Z2198,Z2198⟩,⟨Z3072,(R Z6928 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4445 u32 32) u96 96),(R Z7670 u111 111),(R u68 Z574 68)⟩,⟨(R Z1418 u26 26),Z5540,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2412,(R Z6378 u104 104),Z2412,Z2412⟩,⟨(R u112 Z3304 112),Z7066,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R Z7781 u64 64),(R u65 Z849 65)⟩,⟨(R u106 Z1746 106),Z5660,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2715 u115 115),Z6610,(R Z2715 u115 115),(R Z2715 u115 115)⟩,⟨Z3536,Z7192,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3792,(R Z7386 u104 104),(R u68 Z166 68)⟩,⟨Z1098,Z5136,Z1098,Z1098⟩,⟨(R (R Z2024 u104 104) u111 111),Z5871,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2906 u104 104),(R Z6802 u46 46),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u68 Z361 68),Z4175,(R (R Z7553 u46 46) u104 104),(R u68 Z361 68)⟩,⟨Z1215,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1215,Z1215⟩,⟨(R Z2240 u111 111),Z6194,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3100 u122 122),Z6972,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4466 u32 32) u96 96),(R Z7701 u46 46),(R u79 Z638 79)⟩,⟨Z1478,Z5586,Z1478,Z1478⟩,⟨Z2507,(R Z6434 u46 46),Z2507,Z2507⟩,⟨Z3359,Z7093,Z3359,Z3359⟩⟩,⟨⟨Z903,(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z7811 u64 64),Z903⟩,⟨Z1813,(R Z5699 u115 115),Z1813,Z1813⟩,⟨(R u117 Z2738 117),(R Z6666 u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3582,Z7241,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7276,(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R Z4870 u78 78),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),Z5748,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R Z6727 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3858,Z7432,(R u65 Z218 65)⟩,⟨Z1123,Z5231,Z1123,Z1123⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6022,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),Z6851,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z436,(R Z4340 u91 91),Z7597,Z436⟩,⟨(R u90 Z1316 90),(R (R Z5483 u91 91) u115 115),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z6274,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3200,(R Z7006 u111 111),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z733 79),(R Z4604 u115 115),Z7736,(R u79 Z733 79)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5620 u32 32) u96 96) u115 115),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2623,Z6506,Z2623,Z2623⟩,⟨Z3427,(R Z7136 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,Z7298,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4898 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1919,Z5811,Z1919,Z1919⟩,⟨Z2806,(R Z6747 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z277,Z3882,(R Z7462 u104 104),Z277⟩,⟨Z1153,(R Z5263 u115 115),Z1153,Z1153⟩,⟨(R u106 Z2177 106),Z6082,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3010 57),(R (R Z6882 u64 64) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4421 u32 32) u96 96),Z7641,(R u79 Z532 79)⟩,⟨Z1346,(R (R Z5518 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2345 u111 111),Z6330,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3259,(R Z7049 u46 46),Z3259,Z3259⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4697 u115 115),(R Z7760 u111 111),(R (R Z780 u15 15) u48 48)⟩,⟨(R u65 Z1692 65),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,Z6562,Z2681,Z2681⟩,⟨Z3493,(R (R Z7167 u46 46) u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,Z7354,(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R (R Z5115 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1976 u104 104),(R Z5856 u115 115),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2848 117),Z6780,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z330,(R Z4039 u78 78),(R Z7497 u46 46),Z330⟩,⟨Z1181,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1181,Z1181⟩,⟨Z2215,(R Z6146 u104 104),Z2215,Z2215⟩,⟨(R Z3077 u64 64),Z6936,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4450 u32 32) u96 96) u115 115),(R (R Z7677 u64 64) u104 104),(R u68 Z583 68)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5555,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6390 u111 111),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3321,Z7071,Z3321,Z3321⟩⟩,⟨⟨Z864,(R (R Z4811 u78 78) u91 91),(R Z7787 u46 46),Z864⟩,⟨Z1761,(R Z5675 u115 115),Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R Z6626 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3543,(R Z7211 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3805,(R (R Z7392 u46 46) u111 111),(R u68 Z170 68)⟩,⟨Z1103,(R Z5167 u115 115),Z1103,Z1103⟩,⟨(R (R Z2028 u104 104) u111 111),Z5958,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2910 u104 104),(R Z6817 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4201 u32 32) u96 96),(R (R Z7563 u46 46) u64 64),(R u68 Z372 68)⟩,⟨(R Z1229 u96 96),(R Z5445 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6214,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3105,Z6980,Z3105,Z3105⟩⟩,⟨⟨(R Z650 u78 78),Z4478,Z7713,(R Z650 u78 78)⟩,⟨Z1485,(R (R Z5592 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6448 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3380,(R Z7106 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z917,(R Z4841 u78 78),(R (R Z7819 u46 46) u104 104),Z917⟩,⟨(R Z1817 u115 115),Z5707,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u117 Z2742 117),(R Z6674 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3589,(R Z7245 u111 111),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7250,(R u1 Z9 1)⟩,⟨Z941,(R Z4847 u78 78),(R (R Z7827 u46 46) u111 111),Z941⟩,⟨(R u4 Z1828 4),Z5723,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R (R Z6690 u46 46) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z175,Z3827,Z7399,Z175⟩,⟨Z1110,Z5191,Z1110,Z1110⟩,⟨Z2036,Z5978,Z2036,Z2036⟩,⟨(R u57 Z2918 57),(R Z6828 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4218,(R Z7577 u64 64),(R u1 Z392 1)⟩,⟨(R Z1234 u96 96),(R Z5461 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6230 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6989 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z658,Z4502,(R (R Z7720 u104 104) u111 111),Z658⟩,⟨Z1498,(R (R Z5597 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2576,Z6466,Z2576,Z2576⟩,⟨Z3388,(R Z7117 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R Z7286 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R (R Z4878 u78 78) u115 115),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),Z5792,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),Z6735,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z248,Z3866,Z7444,Z248⟩,⟨Z1128,(R (R Z5239 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 Z2123 121),Z6038,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z6861,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z4359 u91 91),(R Z7608 u46 46),(R (R Z466 u26 26) u42 42)⟩,⟨(R u90 Z1325 90),(R Z5504 u91 91),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2295,(R Z6290 u64 64),Z2295,Z2295⟩,⟨Z3211,(R (R Z7023 u46 46) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z742 79),Z4620,(R Z7744 u46 46),(R u79 Z742 79)⟩,⟨Z1571,(R (R Z5626 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2667,(R Z6522 u111 111),Z2667,Z2667⟩,⟨Z3455,(R Z7144 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3727,(R Z7306 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5060 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),Z5824,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),Z6764,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3950,(R Z7470 u46 46),(R Z302 u15 15)⟩,⟨Z1160,Z5281,Z1160,Z1160⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6100 u64 64),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3015 57),(R Z6900 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4428 u32 32) u96 96),(R Z7651 u64 64),(R u4 Z555 4)⟩,⟨Z1363,Z5530,Z1363,Z1363⟩,⟨(R u112 Z2377 112),(R Z6346 u64 64),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3292,Z7056,Z3292,Z3292⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z4727,(R Z7766 u111 111),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1712,(R (R Z5648 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2704,(R Z6586 u46 46),Z2704,Z2704⟩,⟨Z3501,(R Z7172 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3778,(R Z7361 u64 64),(R u68 Z159 68)⟩,⟨Z1076,(R (R (R Z5122 u32 32) u96 96) u115 115),Z1076,Z1076⟩,⟨Z1990,Z5862,Z1990,Z1990⟩,⟨(R Z2880 u64 64),(R Z6787 u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4138 u32 32) u96 96),Z7522,(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5431 u32 32) u91 91) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2225,Z6162,Z2225,Z2225⟩,⟨Z3086,(R Z6958 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4457 u32 32) u96 96),(R Z7685 u111 111),(R u68 Z592 68)⟩,⟨Z1470,Z5574,Z1470,Z1470⟩,⟨(R u112 Z2499 112),Z6410,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3339,(R Z7078 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R Z890 u26 26),(R (R (R Z4827 u32 32) u78 78) u96 96),(R (R Z7795 u64 64) u111 111),(R Z890 u26 26)⟩,⟨Z1782,Z5683,Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z6642 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3550,(R Z7221 u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,(R Z7256 u64 64),(R u1 Z14 1)⟩,⟨(R (R Z967 u91 91) u115 115),(R Z4853 u78 78),(R Z7832 u64 64),(R (R Z967 u91 91) u115 115)⟩,⟨(R u4 Z1836 4),(R Z5738 u115 115),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),(R (R Z6706 u64 64) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3832,Z7413,(R u65 Z202 65)⟩,⟨Z1116,(R Z5213 u91 91),Z1116,Z1116⟩,⟨(R Z2052 u48 48),Z5998,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2926 57),(R Z6842 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4314 u91 91),Z7586,(R u65 Z421 65)⟩,⟨(R Z1256 u26 26),(R Z5475 u91 91),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u112 Z2273 112),Z6246,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,Z6996,Z3158,Z3158⟩⟩,⟨⟨Z666,(R Z4536 u115 115),(R Z7726 u64 64),Z666⟩,⟨Z1509,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1509,Z1509⟩,⟨Z2585,(R Z6482 u111 111),Z2585,Z2585⟩,⟨Z3415,(R Z7127 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3684,(R Z7290 u111 111),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),(R Z4882 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),Z5803,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2784 117),Z6739,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z254,Z3875,(R Z7450 u111 111),Z254⟩,⟨Z1134,(R (R Z5244 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u106 Z2164 106),Z6054,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2948 57),(R Z6872 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,(R (R Z4372 u32 32) u96 96),(R Z7623 u46 46),Z493⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5509 u32 32) u96 96),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R Z2319 u46 46),Z6302,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3234 u64 64),(R (R Z7031 u46 46) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4642,(R Z7750 u46 46),(R (R u79 Z753 79) u111 111)⟩,⟨(R u79 Z1595 79),(R (R Z5630 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2672,Z6534,Z2672,Z2672⟩,⟨Z3470,Z7156,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3735,(R Z7328 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1968,(R Z5831 u115 115),Z1968,Z1968⟩,⟨(R u53 Z2821 53),Z6769,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z307 u15 15),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7478 u64 64) u104 104),(R Z307 u15 15)⟩,⟨Z1172,Z5290,Z1172,Z1172⟩,⟨Z2194,Z6114,Z2194,Z2194⟩,⟨(R (R Z3050 u91 91) u115 115),(R Z6914 u111 111),(R (R Z3050 u91 91) u115 115),(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4436 u32 32) u96 96),(R Z7659 u64 64),(R u4 Z563 4)⟩,⟨Z1403,Z5536,Z1403,Z1403⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6358,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R u112 Z3298 112),(R Z7062 u104 104),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4773 u78 78),(R Z7776 u104 104),(R u1 Z819 1)⟩,⟨(R Z1736 u42 42),(R (R Z5652 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2710,(R Z6600 u64 64),Z2710,Z2710⟩,⟨Z3527,(R Z7187 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,(R Z7376 u64 64),(R u68 Z163 68)⟩,⟨Z1090,(R (R Z5126 u32 32) u96 96),Z1090,Z1090⟩,⟨Z2003,(R Z5867 u115 115),Z2003,Z2003⟩,⟨Z2894,Z6791,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z351 4),Z4158,(R Z7535 u46 46),(R u4 Z351 4)⟩,⟨Z1209,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1209,Z1209⟩,⟨(R Z2237 u111 111),Z6174,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3097,(R Z6967 u46 46),Z3097,Z3097⟩⟩,⟨⟨Z609,(R (R Z4462 u32 32) u96 96),(R Z7693 u46 46),Z609⟩,⟨Z1474,Z5583,Z1474,Z1474⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6426 u104 104),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3353,Z7084,Z3353,Z3353⟩⟩,⟨⟨Z897,(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R Z7803 u104 104),Z897⟩,⟨Z1793,Z5696,Z1793,Z1793⟩,⟨(R u53 Z2735 53),(R Z6654 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3577,(R Z7234 u46 46),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7268 u46 46),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z4857 u78 78),(R (R (R Z7837 u46 46) u104 104) u111 111),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),(R Z5744 u115 115),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),Z6719,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3839,Z7426,(R u65 Z212 65)⟩,⟨Z1120,(R (R Z5222 u32 32) u96 96),Z1120,Z1120⟩,⟨(R u57 Z2095 57),(R Z6014 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),Z6846,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4334 u91 91),(R Z7593 u46 46),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5479 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2278,Z6262,Z2278,Z2278⟩,⟨(R (R Z3182 u46 46) u64 64),Z7002,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4552,(R (R Z7731 u64 64) u111 111),(R Z677 u46 46)⟩,⟨(R u90 Z1533 90),(R (R Z5607 u32 32) u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2608 u122 122),Z6494,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3422,(R Z7133 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3694,Z7295,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4892 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),(R Z5807 u115 115),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),(R Z6744 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z270,Z3879,Z7456,Z270⟩,⟨Z1146,(R Z5253 u115 115),Z1146,Z1146⟩,⟨(R u106 Z2171 106),Z6070,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3001 57),(R (R Z6878 u46 46) u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4398,(R (R Z7631 u64 64) u111 111),(R Z518 u15 15)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5515 u32 32) u96 96),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2339,Z6318,Z2339,Z2339⟩,⟨Z3244,Z7038,Z3244,Z3244⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4682,(R (R Z7756 u104 104) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u1 Z1663 1),(R (R Z5640 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R Z6554 u46 46),Z2677,Z2677⟩,⟨Z3488,(R (R Z7162 u64 64) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3741,Z7351,(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),Z5106,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1972 u104 104),Z5837,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2836 117),(R Z6775 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4008 u78 78),(R (R Z7485 u46 46) u64 64),(R u79 Z321 79)⟩,⟨Z1178,Z5308,Z1178,Z1178⟩,⟨Z2207,Z6130,Z2207,Z2207⟩,⟨(R Z3073 u64 64),(R Z6931 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4446 u32 32) u96 96),Z7671,(R u68 Z577 68)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5541,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2413,Z6382,Z2413,Z2413⟩,⟨(R u112 Z3307 112),(R Z7067 u64 64),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4804 u78 78) u91 91),(R (R Z7783 u46 46) u104 104),(R u65 Z851 65)⟩,⟨(R u106 Z1749 106),Z5662,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2716 u115 115),(R Z6614 u46 46),(R Z2716 u115 115),(R Z2716 u115 115)⟩,⟨Z3538,(R Z7196 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3799,(R (R Z7387 u64 64) u104 104),(R u68 Z167 68)⟩,⟨Z1100,Z5146,Z1100,Z1100⟩,⟨(R (R Z2025 u104 104) u111 111),Z5872,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2907,Z6806,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z365 68),(R Z4193 u91 91),(R (R Z7556 u64 64) u104 104),(R u68 Z365 68)⟩,⟨Z1218,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1218,Z1218⟩,⟨(R Z2241 u111 111),Z6202,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3101 u122 122),(R Z6976 u104 104),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4467 u32 32) u96 96),(R Z7704 u64 64),(R u79 Z639 79)⟩,⟨Z1479,(R (R Z5587 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6436 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R Z7094 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z905 90),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R Z7812 u46 46) u111 111),(R u90 Z905 90)⟩,⟨(R Z1814 u115 115),(R Z5700 u115 115),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u117 Z2739 117),(R (R Z6669 u64 64) u104 104),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3583,(R Z7242 u104 104),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R (R Z7279 u46 46) u104 104),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R Z4872 u78 78),(R (R Z7842 u64 64) u104 104),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z5750,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z6730 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3859,(R Z7433 u64 64),(R u65 Z219 65)⟩,⟨Z1124,Z5234,Z1124,Z1124⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6026 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2939 121),(R Z6852 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z440,(R Z4346 u91 91),(R Z7599 u104 104),Z440⟩,⟨(R u90 Z1317 90),(R Z5484 u91 91),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u106 Z2282 106),(R Z6278 u46 46),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3205 u122 122),(R Z7008 u64 64),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u79 Z734 79),Z4606,(R Z7737 u46 46),(R u79 Z734 79)⟩,⟨Z1553,(R (R Z5621 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2634,(R Z6510 u104 104),Z2634,Z2634⟩,⟨Z3428,(R Z7139 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3721,(R Z7301 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R Z4899 u78 78),Z1018,Z1018⟩,⟨Z1924,Z5812,Z1924,Z1924⟩,⟨(R u53 Z2807 53),Z6751,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3883,(R Z7464 u46 46),(R Z279 u78 78)⟩,⟨Z1155,Z5265,Z1155,Z1155⟩,⟨(R u106 Z2180 106),(R Z6086 u46 46),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3011 57),(R Z6883 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4422 u32 32) u96 96),(R Z7642 u64 64),(R Z543 u91 91)⟩,⟨Z1347,(R (R Z5519 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2346,(R Z6334 u46 46),Z2346,Z2346⟩,⟨(R Z3260 u111 111),Z7051,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R (R Z781 u15 15) u32 32) u48 48),(R Z4699 u115 115),(R Z7762 u64 64),(R (R (R Z781 u15 15) u32 32) u48 48)⟩,⟨(R u65 Z1698 65),(R (R (R Z5644 u32 32) u96 96) u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2683,(R Z6566 u64 64),Z2683,Z2683⟩,⟨Z3495,(R Z7168 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3757,(R Z7356 u104 104),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),(R (R Z5116 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1977,Z5858,Z1977,Z1977⟩,⟨Z2859,Z6781,Z2859,Z2859⟩⟩,⟨⟨Z334,Z4122,Z7499,Z334⟩,⟨Z1182,(R Z5420 u91 91),Z1182,Z1182⟩,⟨Z2217,Z6150,Z2217,Z2217⟩,⟨(R Z3078 u64 64),(R Z6940 u104 104),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4452 u32 32) u96 96) u115 115),(R Z7681 u64 64),(R u68 Z586 68)⟩,⟨Z1447,Z5556,Z1447,Z1447⟩,⟨(R (R Z2426 u15 15) u48 48),Z6394,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3325,Z7072,Z3325,Z3325⟩⟩,⟨⟨Z877,(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z7790 u64 64),Z877⟩,⟨Z1765,Z5676,Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R Z6628 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3545,(R Z7214 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,(R Z7393 u46 46),(R u68 Z171 68)⟩,⟨Z1104,Z5168,Z1104,Z1104⟩,⟨(R Z2029 u111 111),Z5962,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2911 u104 104),Z6819,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4202 u32 32) u96 96),Z7567,(R u68 Z377 68)⟩,⟨(R Z1230 u96 96),(R Z5446 u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6218 u46 46),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z653,Z4482,(R Z7714 u46 46),Z653⟩,⟨Z1487,(R (R (R Z5593 u32 32) u96 96) u115 115),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6450,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,Z7107,Z3382,Z3382⟩⟩,⟨⟨Z926,(R Z4843 u78 78),(R (R Z7820 u104 104) u111 111),Z926⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨(R u117 Z2743 117),(R Z6678 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3591,Z7246,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36572 ok36572)
