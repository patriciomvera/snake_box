import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s29048 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457359) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 245788) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768226848774) (lf 16912449632) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389533805) (lf 6051252710184853962766) (lf 8389533805) (lf 8389533805))) (node (node (lf 1646737) (lf 3539325) (lf 1646737) (lf 1646737)) (node (lf 103915460010125) (lf 1035940071326973980) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 1022431474152505358) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 6493947550754970746902) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 11543830572) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 16912449566) (lf 12550824083) (lf 12550824083)) (node (lf 16577667287) (lf 1022418281623388198) (lf 16577667287) (lf 16577667287)) (node (lf 1711436586065756220) (lf 6789194540624220913696) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 33537051025421) (lf 15436128358) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 8855473082258443518004) (lf 33539064504349) (lf 33539064504349)) (node (lf 135805324288167) (lf 936825693675880460) (lf 135805324288167) (lf 135805324288167)) (lf 3178785))) (node (node (node (lf 1597573) (lf 3473755) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 94564040146972) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 8486529206778466173004) (lf 5973286981) (lf 5973286981)) (node (lf 16980484301) (lf 7674638246268285353998) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 9060139036) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 136347495645212) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714383) (lf 124808529051668) (lf 16040714383) (lf 16040714383)) (node (lf 8121131109) (lf 6789140491931134230550) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182728842672787832836) (lf 11678048302) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101167217918116) (lf 9371756731943835041836) (lf 101167217918116) (lf 101167217918116)) (node (lf 12691900407449987383320) (lf 1022435874480783408) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089151) (lf 7231979448788838760480) (lf 2089151) (lf 2089151))) (node (node (lf 10551681742394114621454) (lf 1135019265209892940) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 1135011022429913260) (lf 139646433230902) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 62129454227497) (lf 7010483400919983849484) (lf 62129454227497) (lf 62129454227497)) (lf 3457325))) (node (node (node (lf 1155205) (lf 3228009) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 102258474139676) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 1135033558256894048) (lf 5302231115) (lf 5302231115)) (node (lf 17114718439) (lf 738678302235164692) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891648401540) (lf 125351036682247) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781442908838841073806) (lf 1135039055815114780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595529) (lf 1022418280818081818) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114800375) (lf 6493974574551758274586) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797335) (lf 1026919680013271092) (lf 2214797335) (lf 2214797335)) (node (lf 136901614280873) (lf 11677384750) (lf 136901614280873) (lf 136901614280873)) (node (lf 1753294) (lf 1130512370872401982) (lf 1753294) (lf 1753294)) (node (lf 3416479) (lf 6936804524210208047140) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 131950321729626) (lf 11208532131) (lf 11208532131)) (node (lf 12819316910) (lf 102261024571450) (lf 12819316910) (lf 12819316910)) (node (lf 9150666052579048063176) (lf 6936804511016068513804) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473719))) (node (node (node (lf 335889) (lf 3252619) (lf 335889) (lf 335889)) (node (lf 33538124849165) (lf 1135009369000722460) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124496039062568972) (lf 1022425976460066828) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194289) (lf 846767993437601812) (lf 16175194289) (lf 16175194289))) (node (node (lf 1140973581) (lf 245767) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833321) (lf 112155286749214) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728659) (lf 1022424878290599968) (lf 1728659) (lf 1728659)) (node (lf 16712130745) (lf 7674674281662374150170) (lf 16712130745) (lf 16712130745))) (node (node (lf 32437673631771) (lf 927843786745823290) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559979) (lf 8486430111093989425198) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876069) (lf 5534662810227242549260) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 8560118009296671146032) (lf 3244303) (lf 3244303))) (node (node (lf 125906229436579) (lf 1035953267681312868) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940559313576148996) (lf 139651802185806) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958125) (lf 6124994650483552600078) (lf 1958125) (lf 1958125)) (lf 3350935)))) (node (node (node (node (lf 155655) (lf 3293521) (lf 155655) (lf 155655)) (node (lf 1035923583082487942) (lf 6442696732) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 138553766936676) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 6936696425724523053070) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 3441023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 113256140750876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920481182758551566) (lf 124804904730644) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056439) (lf 7674539171474529533974) (lf 2056439) (lf 2056439))) (node (node (lf 7674638256168252850316) (lf 94566926204972) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286613) (lf 1035941170838618142) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134423) (lf 1022424878693253158) (lf 14430134423) (lf 14430134423)) (node (lf 2072765) (lf 7674638256163890004000) (lf 2072765) (lf 2072765))) (node (node (lf 33537050976269) (lf 16644087928) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 102261024309302) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076870068535266394278) (lf 5903633720499123699724) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178789))) (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 1135001672419213340) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 8486466157483194499150) (lf 7047159881) (lf 7047159881)) (node (lf 8523751535) (lf 8560145012202737745934) (lf 8523751535) (lf 8523751535))) (node (node (lf 1155085) (lf 229383) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 131948912312348) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434573) (lf 1022405086409916438) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564533) (lf 7674593214670058078230) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 95666437832750) (lf 1237015) (lf 1237015)) (node (lf 34638441930775) (lf 117659287601196) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711884953) (lf 1022424879901212728) (lf 16711884953) (lf 16711884953)) (node (lf 17114833137) (lf 7674728328156437577760) (lf 17114833137) (lf 17114833137))) (node (node (lf 53328528793629) (lf 113258623926350) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564735) (lf 1135039055815114806) (lf 1564735) (lf 1564735)) (node (lf 108807751456828358694338600) (lf 7969714092754625363980) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522863))) (node (node (node (lf 122887) (lf 3391851) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 6040240156) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 1022395190134030348) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 846764694902669332) (lf 17114718383) (lf 17114718383))) (node (node (lf 43433863667727) (lf 131950321729564) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 810743593928343582) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118984) (lf 936833391532834842) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114783959) (lf 7231844337501482516506) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410069) (lf 112159112134710) (lf 3825410069) (lf 3825410069)) (node (lf 136351858458776) (lf 112161863598126) (lf 136351858458776) (lf 136351858458776)) (node (lf 53332287299617) (lf 1044959920871243838) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178761) (lf 7674692301558441803812) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 125351037239301) (lf 12013854883) (lf 12013854883)) (node (lf 139650796044462) (lf 113263388508236) (lf 139650796044462) (lf 139650796044462)) (node (lf 9150666052579047833768) (lf 8560136003903971360780) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3277113))) (node (node (node (lf 598057) (lf 3449251) (lf 598057) (lf 598057)) (node (lf 97318390292645) (lf 14362001436) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 124804099375118) (lf 13758980293) (lf 13758980293)) (node (lf 16175145169) (lf 936849882931986452) (lf 16175145169) (lf 16175145169))) (node (node (lf 2214731789) (lf 126452763508766) (lf 2214731789) (lf 2214731789)) (node (lf 8855234388183685070992) (lf 136347495350302) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564352197) (lf 1044959918857977888) (lf 14564352197) (lf 14564352197)) (node (lf 136904835801273) (lf 7674701303260138422298) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738707979) (lf 1026922978548154426) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399583387) (lf 1144013269854765108) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598382910851810972958756) (lf 6493893502061884063756) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227925) (lf 7010609525898806263864) (lf 3227925) (lf 3227925))) (node (node (lf 6641602578041397330052) (lf 1135032459349426276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369543875) (lf 131955757547606) (lf 15369543875) (lf 15369543875)) (node (lf 1958115) (lf 7010438366023221690382) (lf 1958115) (lf 1958115)) (lf 3293509)))) (node (node (node (node (lf 548875) (lf 3178841) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 136347495153692) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 139653412798566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 7674566188674247294990) (lf 7315497005) (lf 7315497005))) (node (node (lf 2885787659) (lf 125353386082309) (lf 2885787659) (lf 2885787659)) (node (lf 8707709974640019669132) (lf 1135020364117164060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858267791) (lf 124806381305876) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056419) (lf 6789122477532624715798) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 1080958477495304236) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 139646433230878) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 1022435873809694758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544902529086) (lf 7231952427191074488352) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636831121435) (lf 17046683653) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570745373) (lf 786486) (lf 68723570745373) (lf 68723570745373)) (node (lf 66527500755045) (lf 6936669403027247153164) (lf 66527500755045) (lf 66527500755045)) (lf 3309861))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 12080021532) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 8855473096552094679118) (lf 15638012103) (lf 15638012103)) (node (lf 7449927727) (lf 972859988789870612) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017446539126980612) (lf 113258757996572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 1080989262411497500) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192777) (lf 1022425977131155478) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 7010591492808599076886) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517438318590189256710) (lf 1116988374025961518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 131952938975276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558312547387064346) (lf 1022435875017654328) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17047716088) (lf 8560226086891635212320) (lf 17047716088) (lf 17047716088))) (node (node (lf 10625756950164750401552) (lf 1135020364721520718) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 34638576082975) (lf 12483035194) (lf 34638576082975) (lf 34638576082975)) (node (lf 136905372803303) (lf 7010501415318493364236) (lf 136905372803303) (lf 136905372803303)) (lf 3260721))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 131948911968284) (lf 12550758563) (lf 12550758563)) (node (lf 927853687049044106) (lf 1022405085738827788) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856716849) (lf 972865486348091412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113811198713999) (lf 138546786828293) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695672337) (lf 98959670804510) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823360086160) (lf 1022407286104293408) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 66528306077785) (lf 8560009910810986151962) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5973155865) (lf 8926265398) (lf 5973155865) (lf 5973155865)) (node (lf 1531963) (lf 11677728814) (lf 1531963) (lf 1531963)) (node (lf 193520556703776) (lf 1022435875822960708) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293449) (lf 8560081975002093977638) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 126450683084807) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 131955086458956) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 720654007852498958) (lf 892971) (lf 892971)) (lf 3440955))) (node (node (node (lf 1384583) (lf 3187075) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 15435874332) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1022407284896333838) (lf 114912724033677) (lf 114912724033677)) (node (lf 8892402629997261095088) (lf 936852081955274772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436088337) (lf 783720902088310828) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 13825064990) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1022420480512458788) (lf 1761367) (lf 1761367)) (node (lf 1007707) (lf 7010501426313609642016) (lf 1007707) (lf 1007707))) (node (node (lf 12483518602) (lf 13691297868) (lf 12483518602) (lf 12483518602)) (node (lf 102816351084699) (lf 12080332852) (lf 102816351084699) (lf 102816351084699)) (node (lf 1062977070778040484) (lf 720652908340871180) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211543) (lf 7969849224932702535736) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113757855876) (lf 1080990363332509798) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412634141899923931268) (lf 15301640282) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859787) (lf 5903651735997144842254) (lf 1859787) (lf 1859787)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 94561624227868) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 139654620758136) (lf 5436416071) (lf 5436416071)) (node (lf 16175177901) (lf 7305658328797149446158) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476770955) (lf 95666437472284) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349391) (lf 1080981565829988380) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893198023) (lf 138001460477972) (lf 13893198023) (lf 13893198023)) (node (lf 1859763) (lf 7305631311597431685142) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 95666437537838) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 98967589650476) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769417) (lf 1022421580829409328) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089207) (lf 7010609512704666730528) (lf 2089207) (lf 2089207))) (node (node (lf 17044242358287) (lf 963882479369502796) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021045) (lf 17046683702) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500755017) (lf 6125039685380314759180) (lf 66527500755017) (lf 66527500755017)) (lf 3227943))) (node (node (node (lf 106501) (lf 3506533) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 1026919677798285340) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 131948912312410) (lf 14564335817) (lf 14564335817)) (node (lf 16175194343) (lf 846761396367736852) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552868493) (lf 8926265372) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105904783) (lf 1080990361923141660) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901350691461298454544) (lf 1022405086678351898) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523800631) (lf 7674701301061115166742) (lf 8523800631) (lf 8523800631))) (node (node (lf 117657945956486) (lf 918833288956182580) (lf 117657945956486) (lf 117657945956486)) (node (lf 11511025036863824265240) (lf 8855464070661142249516) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2072781) (lf 1022435875286089788) (lf 2072781) (lf 2072781)) (node (lf 3195139) (lf 6789194542823244169252) (lf 3195139) (lf 3195139))) (node (node (lf 1319056) (lf 1035945570965700694) (lf 1319056) (lf 1319056)) (node (lf 69823216672815) (lf 139650460008506) (lf 69823216672815) (lf 69823216672815)) (node (lf 132506789388489) (lf 7010510422517748121612) (lf 132506789388489) (lf 132506789388489)) (lf 3473717))) (node (node (node (lf 139271) (lf 3482023) (lf 139271) (lf 139271)) (node (lf 26941055131661) (lf 12482723868) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1022418279878557708) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 882795691481792532) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842263877932630150) (lf 94567060045854) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11216124826914660876304) (lf 98962086723614) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107586627) (lf 1022420480244023328) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466033208) (lf 6936768489915630878746) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416458905) (lf 138547391594550) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 136351119769646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876195) (lf 1044959921408114758) (lf 1876195) (lf 1876195)) (node (lf 3260685) (lf 8560118003799113007142) (lf 3260685) (lf 3260685))) (node (node (lf 88255274414894044227608580) (lf 131948912312327) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 13825163342) (lf 1613893) (lf 1613893)) (node (lf 811083) (lf 882783596853755918) (lf 811083) (lf 811083)) (lf 3195197))) (node (node (node (lf 1384581) (lf 3416479) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 17046683676) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480325) (lf 1022421578547707918) (lf 15906480325) (lf 15906480325)) (node (lf 958515) (lf 936853181466918932) (lf 958515) (lf 958515))) (node (node (lf 11879456911) (lf 837764097616855084) (lf 11879456911) (lf 11879456911)) (node (lf 12550840499) (lf 15301640222) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713788950) (lf 1022431475628900388) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056379) (lf 6789149504627947126816) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236557) (lf 1106010) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 131953475846196) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 828739301008375820) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 8560262135479863541828) (lf 3326231) (lf 3326231))) (node (node (lf 88858040197222780681601030) (lf 1135039056419192944) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 16912449626) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 6936669404126758780942) (lf 1663147) (lf 1663147)) (lf 3440973))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 286725) (lf 286725)) (node (lf 783718705347707014) (lf 112155286552604) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118211393167559) (lf 17046683744) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194637) (lf 6125039686479826386958) (lf 7584194637) (lf 7584194637))) (node (node (lf 1384601) (lf 3359103) (lf 1384601) (lf 1384601)) (node (lf 130304812884133) (lf 1080976068271767580) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 1022435872199081998) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 6936669408524805292054) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 918828890909671468) (lf 11879587985) (lf 11879587985)) (node (lf 837768498751226002) (lf 17046683678) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564384919) (lf 1022420480646676518) (lf 14564384919) (lf 14564384919)) (node (lf 1711436586065690684) (lf 6936768493214165762080) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 18143888187405) (lf 15436144742) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 9150620987438333214772) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108608413863) (lf 972854491231715340) (lf 128108608413863) (lf 128108608413863)) (lf 3211553))) (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 1035922479140667420) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 8855473095452583051340) (lf 7047028805) (lf 7047028805)) (node (lf 16980484269) (lf 7010591488410552565774) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 102263507337244) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 138546787336220) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 124809065988116) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121131061) (lf 6936714444521079078934) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836929063844724740) (lf 918829990421299246) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103366241173668) (lf 102266124582956) (lf 103366241173668) (lf 103366241173668)) (node (lf 16711885015) (lf 1044959919931719728) (lf 16711885015) (lf 16711885015)) (node (lf 17114783935) (lf 7674701306558673305632) (lf 17114783935) (lf 17114783935))) (node (node (lf 10551816850933027127318) (lf 1144026464598868044) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 138551150198964) (lf 1035953265466703926) (lf 138551150198964) (lf 138551150198964)) (node (lf 66527500738633) (lf 7231844329804901122060) (lf 66527500738633) (lf 66527500738633)) (lf 3522861))) (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 3959775243) (lf 442396) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 9150621013826612281444) (lf 6107537483) (lf 6107537483)) (node (lf 16040911055) (lf 747685501624123412) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 125353386082332) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 1144052852273938460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595473) (lf 1022420479841370138) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130791) (lf 6789122479731647971354) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410071) (lf 1080962875541815348) (lf 3825410071) (lf 3825410071)) (node (lf 136901614280857) (lf 918829986595913774) (lf 136901614280857) (lf 136901614280857)) (node (lf 2080982) (lf 1022431477373730878) (lf 2080982) (lf 2080982)) (node (lf 3514795) (lf 7674674287159932289060) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 136348368306266) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044462) (lf 1080966172667281466) (lf 139650796044462) (lf 139650796044462)) (node (lf 9150666052579048063144) (lf 7010609501709550452748) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522871))) (node (node (node (lf 598033) (lf 3375481) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 1144016568389681180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531337228) (lf 1022431474018287628) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177961) (lf 855775192826560532) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214731791) (lf 1105950) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833297) (lf 6442893342) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 1022425977802244128) (lf 14430134467) (lf 14430134467)) (node (lf 16712016089) (lf 7010609509406131847194) (lf 16712016089) (lf 16712016089))) (node (node (lf 50029859676187) (lf 963872583764852794) (lf 50029859676187) (lf 50029859676187)) (node (lf 105016045559963) (lf 8855364992568851546158) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 5682236762817187397644) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326223) (lf 7010609521500759752752) (lf 3326223) (lf 3326223))) (node (node (lf 99517413531813) (lf 1080989263820882020) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940561512800755716) (lf 14362034262) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941731) (lf 6493929531958414721038) (lf 1941731) (lf 1941731)) (lf 3547567)))) (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 1035923583015338118) (lf 125351036698652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 139653278580836) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693613) (lf 7010483402019495477262) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 1035941170838618140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 124805307432980) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 6051252714582900473878) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 94566926254124) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 1080977167783411742) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650887) (lf 1022425978204897318) (lf 16577650887) (lf 16577650887)) (node (lf 16980484285) (lf 8560081971703559094304) (lf 16980484285) (lf 16980484285))) (node (node (lf 10478020867438799962124) (lf 16643981319) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33538661785629) (lf 13690830902) (lf 33538661785629) (lf 33538661785629)) (node (lf 9076870067985174806694) (lf 7010438364923710062604) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195173))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 11677319196) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 9150548944137946316878) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 720658405899026452) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217805837) (lf 1105948) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155307) (lf 136347495694364) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192783) (lf 1022418280549646358) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 6936768487716607623190) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 95666437881902) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 11543461932) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117012018962432152) (lf 1022425979412856888) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114800369) (lf 8560172043696106668064) (lf 17114800369) (lf 17114800369))) (node (node (lf 53328528777241) (lf 1026933971449659397) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576148527) (lf 1135043453861691446) (lf 34638576148527) (lf 34638576148527)) (node (lf 108807751488355205487591464) (lf 8560009903114404757516) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178801))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 6442893340) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 124803965157388) (lf 13758980235) (lf 13758980235)) (node (lf 16040714415) (lf 855771894291628052) (lf 16040714415) (lf 16040714415))) (node (node (lf 81604190059559036492267526) (lf 136348368306204) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688749) (lf 11677319198) (lf 62125695688749) (lf 62125695688749)) (node (lf 941365585509941392) (lf 1022431474957811738) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781975) (lf 7305631313796454940698) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893717) (lf 113258623778870) (lf 5972893717) (lf 5972893717)) (node (lf 1116994424494424216) (lf 113261375242286) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 193520556769360) (lf 1130531062570352702) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211529) (lf 8560136017098110894116) (lf 3211529) (lf 3211529))) (node (node (lf 12013887651) (lf 125353251864672) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 117661435084876) (lf 4765294659) (lf 4765294659)) (node (lf 9150666052578913616040) (lf 7231979437793722482700) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309881))) (node (node (node (lf 79791760605869320014184452) (lf 3473785) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511147) (lf 737308) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 1022399588314824718) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145137) (lf 972878680487821332) (lf 16175145137) (lf 16175145137))) (node (node (lf 3288473613) (lf 138547391594526) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 12482723870) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1728709) (lf 1022408385884373028) (lf 1728709) (lf 1728709)) (node (lf 1121531562716496056) (lf 6493992592248802672672) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 102264984453258) (lf 1080966174076698682) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911276715) (lf 102266661453876) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076771388835266596) (lf 7010402336126691033100) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 7674692312553558081592) (lf 3277077) (lf 3277077))) (node (node (lf 8412490009117514285188) (lf 1144039658604183652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758963909) (lf 138552827412566) (lf 13758963909) (lf 13758963909)) (node (lf 2056431) (lf 7305586271203111387150) (lf 2056431) (lf 2056431)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 138546786844700) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 136355548954736) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177957) (lf 8560009904213916385294) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812062219) (lf 126452897726469) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 117654187327516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730831) (lf 124806918242324) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 6936696430122569564182) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1080958476085460999) (lf 10403111059) (lf 10403111059)) (node (lf 93091568007182266614972436) (lf 1080989262411497502) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1777753) (lf 1044959919260631078) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141374) (lf 7674674284960909033504) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 18144022421519) (lf 17046741118) (lf 18144022421519) (lf 18144022421519)) (node (lf 11658617006051033448476) (lf 15301640246) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 57731273498665) (lf 7010456379322219577356) (lf 57731273498665) (lf 57731273498665)) (lf 3326245))) (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 918833285130780700) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 9150621001731984375886) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 720660604922314772) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000834017453136398098436) (lf 117656670355484) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015240155279) (lf 1117018059967332380) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192721) (lf 1022431474689376278) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 7674674279463350894614) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546404981246148614) (lf 1144009971924451374) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 138550008840236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558312547386998810) (lf 1044959920468590648) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17047716080) (lf 8560262115688654241824) (lf 17047716080) (lf 17047716080))) (node (node (lf 10805772432) (lf 1144027564110495822) (lf 10805772432) (lf 10805772432)) (node (lf 69823216705583) (lf 126456320278586) (lf 69823216705583) (lf 69823216705583)) (node (lf 132506789404841) (lf 6494001588452941152268) (lf 132506789404841) (lf 132506789404841)) (lf 3309873))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 136347495350300) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 1022407284762116108) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 1044923081459761172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113811198697611) (lf 138547391594524) (lf 113811198697611) (lf 113811198697611)) (node (lf 11215841098488869093392) (lf 837768490630152222) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080978823225868432) (lf 1022408385615937568) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 66527500640313) (lf 6936714446720102334490) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805780631) (lf 125353251864630) (lf 10805780631) (lf 10805780631)) (node (lf 34638710399019) (lf 125356003328046) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401054597152) (lf 1044959921273897028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326217) (lf 6936804525309719674918) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 126452897726560) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 136353133035596) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 747675606019375118) (lf 909411) (lf 909411)) (lf 3473723))) (node (node (node (lf 1646727) (lf 3219847) (lf 1646727) (lf 1646727)) (node (lf 103915460059277) (lf 16107044892) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906513101) (lf 1022408384407977998) (lf 15906513101) (lf 15906513101)) (node (lf 974965) (lf 972880879511109652) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 810742499852582956) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 14362001438) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 1022421580024102948) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007675) (lf 7674584212968361459744) (lf 1007675) (lf 1007675))) (node (node (lf 102264984453258) (lf 13825515598) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029098) (lf 12080382004) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8707908163813707907236) (lf 738667307118788620) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227927) (lf 7969876248729490063420) (lf 3227927) (lf 3227927))) (node (node (lf 1368103) (lf 1117019159478976517) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 15435874394) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 6125012664882062114830) (lf 1859755) (lf 1859755)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 837764092583575580) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 139654889193596) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 7674593210272011567118) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 98964972404764) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 1135024762163740700) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197967) (lf 124807723646996) (lf 13893197967) (lf 13893197967)) (node (lf 1728691) (lf 7674566193072293806102) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 837765197128482862) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 810742496966901804) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769369) (lf 1022424879364341808) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783935) (lf 7674692299359418548256) (lf 17114783935) (lf 17114783935))) (node (node (lf 34636696870935) (lf 1026932874152804428) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100906021037) (lf 1135020364117164086) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500754985) (lf 6493974566855176880140) (lf 66527500754985) (lf 66527500754985)) (lf 3260711))) (node (node (node (lf 172037) (lf 3359079) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 1035926877187244060) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 1035953265466703968) (lf 15638077641) (lf 15638077641)) (node (lf 17114734831) (lf 855768595756695572) (lf 17114734831) (lf 17114734831))) (node (node (lf 774698310208405636) (lf 6442680327) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105872015) (lf 1117019159478976540) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901350691461164236816) (lf 1022407285701640218) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986798679) (lf 8560145016600784257046) (lf 7986798679) (lf 7986798679))) (node (node (lf 117657878806662) (lf 927840488210939956) (lf 117657878806662) (lf 117657878806662)) (node (lf 94300641405253634983526424) (lf 8855473077860397006892) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2064588) (lf 1044959920737026108) (lf 2064588) (lf 2064588)) (node (lf 3227907) (lf 6936768495413189017636) (lf 3227907) (lf 3227907))) (node (node (lf 10805772432) (lf 1080981567239487574) (lf 10805772432) (lf 10805772432)) (node (lf 69823216672799) (lf 7600977394952135344186) (lf 69823216672799) (lf 69823216672799)) (node (lf 136904835899593) (lf 6936768482219049484300) (lf 136904835899593) (lf 136904835899593)) (lf 3506485))) (node (node (node (lf 139269) (lf 3359091) (lf 139269) (lf 139269)) (node (lf 33538393350181) (lf 102261024309276) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386436) (lf 1022420478901846028) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194345) (lf 936838887815544852) (lf 16175194345) (lf 16175194345))) (node (node (lf 927837190414786694) (lf 98965106622494) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524526737) (lf 1026919677798285342) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107586579) (lf 1130506871300915232) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543862660726840) (lf 7010555466210603302938) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14563942553) (lf 139647037456438) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 138550143057966) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892579) (lf 1022435876628267088) (lf 1892579) (lf 1892579)) (node (lf 3293453) (lf 7010609516003201613862) (lf 3293453) (lf 3293453))) (node (node (lf 99517145063587) (lf 138547391594592) (lf 99517145063587) (lf 99517145063587)) (node (lf 55530505150531) (lf 13825212494) (lf 55530505150531) (lf 55530505150531)) (node (lf 811051) (lf 891790796242714638) (lf 811051) (lf 811051)) (lf 3244349))) (node (node (node (lf 1646725) (lf 3441021) (lf 1646725) (lf 1646725)) (node (lf 103915728511117) (lf 927853678659469340) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931085) (lf 1022424877082640398) (lf 13758931085) (lf 13758931085)) (node (lf 974947) (lf 1044939574134423572) (lf 974947) (lf 974947))) (node (node (lf 14026940559) (lf 11543085061) (lf 14026940559) (lf 14026940559)) (node (lf 12148170915) (lf 15435874334) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 1022435873675477028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072701) (lf 6936723457217891975200) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477275) (lf 1089632) (lf 33537319477275) (lf 33537319477275)) (node (lf 9224227823600260169882) (lf 136351522422836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273252903) (lf 846753699786293260) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490077) (lf 8560262136579375169606) (lf 3490077) (lf 3490077))) (node (node (lf 88859811084653856798556166) (lf 1135043454465704056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 17046683738) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 7010456380421731205134) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457357))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 117653515780124) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 126459138850916) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194605) (lf 6493974567954688507918) (lf 7584194605) (lf 7584194605))) (node (node (lf 1646745) (lf 3383707) (lf 1646745) (lf 1646745)) (node (lf 130303739076749) (lf 1117004865827602460) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920481182758551622) (lf 1044959917650018318) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 679987) (lf 7010456384819777716246) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 927836090164428844) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 927853678659469342) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1022421580158320678) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347516) (lf 7010555469509138186272) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537319477269) (lf 16107217008) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 9372080995515052818484) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407143297191) (lf 1044912086343385100) (lf 131407143297191) (lf 131407143297191)) (lf 3244321))) (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 1080958476085461020) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 9150621000632472748108) (lf 5973352521) (lf 5973352521)) (node (lf 15906480301) (lf 7010609502809062080526) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624369291) (lf 229381) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 125351037239324) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 127558583386132) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 8560027923010472411158) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836931262867980292) (lf 927837189676056622) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103366442524836) (lf 112161729380396) (lf 103366442524836) (lf 103366442524836)) (node (lf 136903762043081) (lf 1022420481854636088) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114718399) (lf 8560145022098342395936) (lf 17114718399) (lf 17114718399))) (node (node (lf 10551816850933027094542) (lf 963883578881130574) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 138551150198956) (lf 1080989262411497526) (lf 138551150198956) (lf 138551150198956)) (node (lf 66527500738601) (lf 7305631306099873546252) (lf 66527500738601) (lf 66527500738601)) (lf 3457327))) (node (node (node (lf 1613957) (lf 3342697) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 113254932594716) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 9372026979807314968678) (lf 6107553867) (lf 6107553867)) (node (lf 16040911023) (lf 792721498568917012) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603766799) (lf 126450682527751) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 810742494416699422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579145) (lf 1022424877887946778) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712130775) (lf 6936696432321592819738) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972893719) (lf 102263507337270) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 1116988373153005614) (lf 101716906541208) (lf 101716906541208)) (node (lf 2080974) (lf 1130517868430622782) (lf 2080974) (lf 2080974)) (node (lf 3547567) (lf 8560118002699601379364) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 138547391594586) (lf 12013838499) (lf 12013838499)) (node (lf 17047216314) (lf 1144016568389992506) (lf 17047216314) (lf 17047216314)) (node (lf 8855486620552901755048) (lf 7674692288364302270476) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178809))) (node (node (node (lf 335897) (lf 3408249) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651596) (lf 13690830876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027432139) (lf 1022435872064864268) (lf 14027432139) (lf 14027432139)) (node (lf 132507057856721) (lf 846773490995822612) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473615) (lf 112159112134686) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 125351036895262) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134419) (lf 1022431475360464928) (lf 14430134419) (lf 14430134419)) (node (lf 16712016057) (lf 7231970438291049119770) (lf 16712016057) (lf 16712016057))) (node (node (lf 50031738724379) (lf 102263507599418) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648939) (lf 837768490630168628) (lf 103916399648939) (lf 103916399648939)) (node (lf 107598678076773038304280644) (lf 5903597691702104670220) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178773) (lf 7674728336952530599984) (lf 3178773) (lf 3178773))) (node (node (lf 125906229469349) (lf 1117018059967332357) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758931139) (lf 14362083414) (lf 13758931139) (lf 13758931139)) (node (lf 1941707) (lf 6789077437138304417806) (lf 1941707) (lf 1941707)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 126450682544156) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 131956831289446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 7231844330904412749838) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 1080977167783411740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300559) (lf 124805575901204) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023635) (lf 6125039690877872898070) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 94567060471852) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 6443188254) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430036119) (lf 936839988602601510) (lf 14430036119) (lf 14430036119)) (node (lf 2089087) (lf 6936804522011184791584) (lf 2089087) (lf 2089087))) (node (node (lf 18144022454295) (lf 16912523388) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810925) (lf 13825065014) (lf 68723570810925) (lf 68723570810925)) (node (lf 1908841) (lf 5903651734897633214476) (lf 1908841) (lf 1908841)) (lf 3227941))) (node (node (node (lf 1597579) (lf 3473761) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 1080959575597105180) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 8855464089352839921742) (lf 14027399367) (lf 14027399367)) (node (lf 7584210991) (lf 828744798566531092) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 112159112134684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524510351) (lf 138546787385372) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 1022421579084578838) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 7010555464011580047382) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447049751) (lf 1026916381478387758) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 11543511084) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 1022431476971077688) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980582641) (lf 8560181050895361425440) (lf 16980582641) (lf 16980582641))) (node (node (lf 10625473221738958618640) (lf 1080977169192976462) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638576148511) (lf 112162668904506) (lf 34638576148511) (lf 34638576148511)) (node (lf 132506789404901) (lf 6789140486433576091660) (lf 132506789404901) (lf 132506789404901)) (lf 3211569))) (node (node (node (lf 319495) (lf 3539307) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 125351036895260) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 1022399588180606988) (lf 13893198019) (lf 13893198019)) (node (lf 1974385) (lf 882793492458504212) (lf 1974385) (lf 1974385))) (node (node (lf 81605370651179753903570950) (lf 136347495137287) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695688745) (lf 918829986595848222) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855378520966094717072) (lf 1022435873004388378) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1144050661371723990) (lf 7674566195271317061658) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3825475609) (lf 117656670355510) (lf 3825475609) (lf 3825475609)) (node (lf 136351858360472) (lf 117659421818926) (lf 136351858360472) (lf 136351858360472)) (node (lf 1585320401054597152) (lf 1022425980218163268) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227913) (lf 6789194543922755797030) (lf 3227913) (lf 3227913))) (node (node (lf 8338730055520019054755) (lf 125351037239303) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 13690945612) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 8560145011103226118156) (lf 909421) (lf 909421)) (lf 3359035))) (node (node (node (lf 1187975) (lf 3506553) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 786460) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980237) (lf 1022401787338113038) (lf 13758980237) (lf 13758980237)) (node (lf 132506789224625) (lf 1044936275599491092) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957261) (lf 139646903238686) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026295952) (lf 102261024309278) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1777861) (lf 1022413883442593828) (lf 1777861) (lf 1777861)) (node (lf 1024123) (lf 6789140497428692369440) (lf 1024123) (lf 1024123))) (node (node (lf 10403070090) (lf 1116994971095728186) (lf 10403070090) (lf 10403070090)) (node (lf 105015911276699) (lf 9371783757939645825076) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108474179749) (lf 7674485122781442850828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293461) (lf 8560136028093227171896) (lf 3293461) (lf 3293461))) (node (node (lf 8412526037914533249156) (lf 1144039658738401380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 139652339056726) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958091) (lf 7674521152677973508110) (lf 1958091) (lf 1958091)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 139646432690204) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 138554572243056) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 6789149494732342476814) (lf 16980517101) (lf 16980517101))) (node (node (lf 9597722763) (lf 9059942428) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 1026938369496236060) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 124807186710548) (lf 14027448463) (lf 14027448463)) (node (lf 2056371) (lf 7010483406417541988374) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 1144008872412823596) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 95669054717996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348809) (lf 1022418282294476848) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884832075838) (lf 7969822190140798730272) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 34636831121431) (lf 17046683655) (lf 34636831121431) (lf 34636831121431)) (node (lf 11658900734476825231388) (lf 16107044918) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 66528037642343) (lf 7674539165976971395084) (lf 66528037642343) (lf 66528037642343)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 98962086723612) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 125351037239386) (lf 14564270277) (lf 14564270277)) (node (lf 8523735087) (lf 792718200033984532) (lf 8523735087) (lf 8523735087))) (node (node (lf 112709673787531) (lf 117656804573212) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458762415) (lf 1135032458745249820) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553310987325458780586000) (lf 1022435872735952918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 7969822184643240591382) (lf 8523800679) (lf 8523800679))) (node (node (lf 83573018345606) (lf 98964972421172) (lf 83573018345606) (lf 83573018345606)) (node (lf 1515577) (lf 139649520484396) (lf 1515577) (lf 1515577)) (node (lf 12765696388194831515674) (lf 1022424880169648188) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17047683312) (lf 6789149506826970382372) (lf 17047683312) (lf 17047683312))) (node (node (lf 10805772432) (lf 117656670388310) (lf 10805772432) (lf 10805772432)) (node (lf 69823216705567) (lf 131953878499386) (lf 69823216705567) (lf 69823216705567)) (node (lf 136904835915945) (lf 6789149493632830849036) (lf 136904835915945) (lf 136904835915945)) (lf 3375413))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 6862972516324592599178) (lf 138546787041308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 1022408384273760268) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510992464) (lf 792723697592205332) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 783705509597364358) (lf 138546786828295) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91882494582086001678942224) (lf 12080021534) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 1022413883174158368) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 6789149501329412243482) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416393367) (lf 131950321729590) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399003) (lf 126455514972206) (lf 34638710399003) (lf 34638710399003)) (node (lf 827491) (lf 1022431477910601798) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 7231952430489609371686) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 131948912312325) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 138552156323916) (lf 14161633475) (lf 14161633475)) (node (lf 909387) (lf 846754799297921038) (lf 909387) (lf 909387)) (lf 3506491))) (node (node (node (lf 1187973) (lf 3375485) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 16643981340) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027432077) (lf 1022413881966198798) (lf 14027432077) (lf 14027432077)) (node (lf 958563) (lf 1044938474622779412) (lf 958563) (lf 958563))) (node (node (lf 9731956877) (lf 810742494416699399) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 737310) (lf 3959857203) (lf 3959857203)) (node (lf 65426915254343) (lf 1022424878559035428) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072827) (lf 8560027928508030550048) (lf 2072827) (lf 2072827))) (node (node (lf 102264984453258) (lf 14362386518) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029082) (lf 125356405981236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1044961022799544484) (lf 747674506507747340) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3277079) (lf 7969930296323065118788) (lf 3277079) (lf 3277079))) (node (node (lf 30239724199971) (lf 1135033558861054054) (lf 30239724199971) (lf 30239724199971)) (node (lf 47834058006599) (lf 16107044954) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056395) (lf 6493947546356924235790) (lf 2056395) (lf 2056395)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 11543085084) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 8412643151291691417676) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 6936768483318561112078) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403045515) (lf 98959536390151) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 6443188252) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714439) (lf 138001863180308) (lf 16040714439) (lf 16040714439)) (node (lf 1126035161941164210) (lf 7969714098252183502870) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 945853788618670227) (lf 11677319173) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 846777897163571364) (lf 8412526040109193527340) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12691792317210438467608) (lf 1022425978875985968) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089199) (lf 7969840204539308245024) (lf 2089199) (lf 2089199))) (node (node (lf 34636696870927) (lf 1080976069681348684) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971885) (lf 1135024762163740726) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642341) (lf 6789122472035066576908) (lf 66528037642341) (lf 66528037642341)) (lf 3309863))) (node (node (node (lf 303109) (lf 3457383) (lf 303109) (lf 303109)) (node (lf 3020251171) (lf 1080962874132037660) (lf 3020251171) (lf 3020251171)) (node (lf 15638143177) (lf 1080989262411497568) (lf 15638143177) (lf 15638143177)) (node (lf 16175194319) (lf 882790193923571732) (lf 16175194319) (lf 16175194319))) (node (node (lf 918813498284261508) (lf 125351036682245) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7010555477762724118670) (lf 1135033558256893980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178595533) (lf 1022408385213284378) (lf 132505178595533) (lf 132505178595533)) (node (lf 7986798647) (lf 7305793441184017317910) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 98964972716084) (lf 1253401) (lf 1253401)) (node (lf 11511308765289750265880) (lf 810743594062610478) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17114521807) (lf 1022424880303865918) (lf 17114521807) (lf 17114521807)) (node (lf 3260675) (lf 7010555471708161441828) (lf 3260675) (lf 3260675))) (node (node (lf 10805772432) (lf 1135024762768031830) (lf 10805772432) (lf 10805772432)) (node (lf 69823216607263) (lf 918836585008037946) (lf 69823216607263) (lf 69823216607263)) (node (lf 136905372803273) (lf 7010555458514021908492) (lf 136905372803273) (lf 136905372803273)) (lf 3522869))) (node (node (node (lf 335877) (lf 3424627) (lf 335877) (lf 335877)) (node (lf 26941055082509) (lf 1026922976333217820) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 1022421578413490188) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192074449) (lf 1044925280483049492) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 927837190347636870) (lf 245765) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030849709) (lf 1135006070465789982) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761491) (lf 1022421579755667488) (lf 1761491) (lf 1761491)) (node (lf 13872496542763149099064) (lf 6936804518712649908250) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14564139161) (lf 12483338298) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 139649654702126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859779) (lf 1044959922079203408) (lf 1859779) (lf 1859779)) (node (lf 3162383) (lf 7674701309857208188966) (lf 3162383) (lf 3162383))) (node (node (lf 99517413499043) (lf 139646433230853) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953832472922519257092) (lf 131955220676686) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 614443) (lf 5682272792713718054926) (lf 614443) (lf 614443)) (lf 3277117))) (node (node (node (lf 1253521) (lf 3473789) (lf 1253521) (lf 1253521)) (node (lf 130304812916909) (lf 112156629106716) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480269) (lf 1022425976594284558) (lf 15906480269) (lf 15906480269)) (node (lf 974931) (lf 891820483057057812) (lf 974931) (lf 974931))) (node (node (lf 10805715085) (lf 11543814188) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 16107044894) (lf 12148170899) (lf 12148170899)) (node (lf 14564384979) (lf 1044959919126413348) (lf 14564384979) (lf 14564384979)) (node (lf 1711436586065756268) (lf 7674593220167616217120) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 15944730714125) (lf 1106016) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 138550545711156) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798918) (lf 855760899175251980) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359007) (lf 8560262142076933308496) (lf 3359007) (lf 3359007))) (node (node (lf 88859811120682653817520134) (lf 3624124444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 16107044960) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 7305604285601620901902) (lf 1941613) (lf 1941613)) (lf 3490125))))) (node (node (node (node (node (lf 90119) (lf 3260753) (lf 90119) (lf 90119)) (node (lf 1035920284480454790) (lf 6040043548) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007486173379) (lf 136354743648356) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389501029) (lf 6789122473134578204686) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646761) (lf 3408255) (lf 1646761) (lf 1646761)) (node (lf 130304812884109) (lf 1144026463994478620) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364581849158054887438) (lf 124804636262420) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 111830139851395718072385586) (lf 7305604289999667413014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027202705) (lf 963864887183458348) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 1080976068271767582) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134471) (lf 1130507971215212582) (lf 14430134471) (lf 14430134471)) (node (lf 2072813) (lf 7231916398394055458848) (lf 2072813) (lf 2072813))) (node (node (lf 33537319477261) (lf 16107233392) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860077) (lf 12482723894) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266394310) (lf 5682272791614206427148) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277089))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 1116987273641295900) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 8412679181188222074958) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 7674701296663068655630) (lf 7584211047) (lf 7584211047))) (node (node (lf 7453250302387237781643) (lf 1089564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 126450683084828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412365) (lf 1022401787874983958) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 6936723451720333836310) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836931263069331460) (lf 963865986695086126) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 34638441930791) (lf 113261241024556) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885001) (lf 1022421581366280248) (lf 16711885001) (lf 16711885001)) (node (lf 17114833145) (lf 7305793446681575456800) (lf 17114833145) (lf 17114833145))) (node (node (lf 1318945) (lf 963883579015348302) (lf 1318945) (lf 1318945)) (node (lf 138551150149804) (lf 1135033558256894006) (lf 138551150149804) (lf 138551150149804)) (node (lf 66528037642313) (lf 7674566187574735667212) (lf 66528037642313) (lf 66528037642313)) (lf 3506479))) (node (node (node (lf 1105927) (lf 3359083) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 117653515976732) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 124807724097604) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 828750296124751892) (lf 17114718415) (lf 17114718415))) (node (node (lf 43433863553039) (lf 126452897726492) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959233624260750) (lf 11543085086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579089) (lf 1022425977399590938) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114783975) (lf 7010483408616565243930) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214797333) (lf 1089590) (lf 2214797333) (lf 2214797333)) (node (lf 136351858458792) (lf 102266258800686) (lf 136351858458792) (lf 136351858458792)) (node (lf 17047404750) (lf 1130522266477199422) (lf 17047404750) (lf 17047404750)) (node (lf 3383707) (lf 7010609514903689986084) (lf 3383707) (lf 3383707))) (node (node (lf 11476983971) (lf 139647037456474) (lf 11476983971) (lf 11476983971)) (node (lf 17047216302) (lf 9372080998813587701818) (lf 17047216302) (lf 17047216302)) (node (lf 9150634525732254580904) (lf 7969840193544191967244) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227961))) (node (node (node (lf 598041) (lf 3424633) (lf 598041) (lf 598041)) (node (lf 90673421238057828838834188) (lf 13825064988) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 1044959917515800588) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177937) (lf 846777889042399252) (lf 16175177937) (lf 16175177937))) (node (node (lf 5435957263) (lf 125353386082334) (lf 5435957263) (lf 5435957263)) (node (lf 1080961229026328744) (lf 126450682740766) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777875) (lf 1022435873407041568) (lf 1777875) (lf 1777875)) (node (lf 16711884985) (lf 7674692296060883664922) (lf 16711884985) (lf 16711884985))) (node (node (lf 50031738740763) (lf 102263507648570) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916399648923) (lf 1035926877187260468) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076773038304280612) (lf 6124958620587021942796) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195157) (lf 7969876242132420296752) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 1117018060839911524) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311491) (lf 125358687682646) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941675) (lf 6936651389728249266190) (lf 1941675) (lf 1941675)) (lf 3227973)))) (node (node (node (node (lf 286731) (lf 3490135) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 131948911771676) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 136354877866086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 7305631307199385174030) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812045835) (lf 3539327) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 1117005965339246620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448519) (lf 124805710135316) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 6493974572352735019030) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 1026915281966759980) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 131948912312350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650839) (lf 1022431475763118118) (lf 16577650839) (lf 16577650839)) (node (lf 1720444884832141422) (lf 7010591498306157215776) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 18144022454287) (lf 16912539772) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810909) (lf 737334) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129454243941) (lf 6789095450437302304780) (lf 62129454243941) (lf 62129454243941)) (lf 3260709))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 98959670804508) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 9150611994532729618510) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 855766396733407252) (lf 8523735143) (lf 8523735143))) (node (node (lf 81000833945388945089052676) (lf 113258623778844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 1035953265466703900) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395921) (lf 1022424877619511318) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147495) (lf 6936804516513626652694) (lf 8121147495) (lf 8121147495))) (node (node (lf 84022336846697872777953286) (lf 1080959577006932014) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 125355869110316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558312547387064394) (lf 972878681226281016) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 139654890193136) (lf 7969930276531855818784) (lf 139654890193136) (lf 139654890193136))) (node (node (lf 87046200935750735069642768) (lf 1117005966212005966) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216705591) (lf 12482986042) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904835916005) (lf 6936714439023520940044) (lf 136904835916005) (lf 136904835916005)) (lf 3244337))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 126450682740764) (lf 11745452171) (lf 11745452171)) (node (lf 13893197963) (lf 1022401787203895308) (lf 13893197963) (lf 13893197963)) (node (lf 62129856913457) (lf 936836688792256532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81605370723237347941498886) (lf 136348502523932) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688721) (lf 1116988373152940062) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080978823360118928) (lf 1044959918455324698) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2039929) (lf 7969714100451206758426) (lf 2039929) (lf 2039929))) (node (node (lf 5972959257) (lf 8926216246) (lf 5972959257) (lf 5972959257)) (node (lf 1116994424494424216) (lf 11677679662) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 193520556769312) (lf 1022431477776384068) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260681) (lf 6936768496512700645414) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 126452763508832) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 13690994764) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 675618010907705358) (lf 893003) (lf 893003)) (lf 3391803))) (node (node (node (lf 1253511) (lf 3539321) (lf 1253511) (lf 1253511)) (node (lf 103915460059301) (lf 15301640220) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432133) (lf 1022405085873045518) (lf 14027432133) (lf 14027432133)) (node (lf 16174948529) (lf 855787287454646292) (lf 16174948529) (lf 16174948529))) (node (node (lf 3288604689) (lf 139647037456414) (lf 3288604689) (lf 3288604689)) (node (lf 1080961228892078224) (lf 13690830878) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14497235140) (lf 1022418281489170468) (lf 14497235140) (lf 14497235140)) (node (lf 1040507) (lf 6936714450018637217824) (lf 1040507) (lf 1040507))) (node (node (lf 12483518610) (lf 1144016568994218042) (lf 12483518610) (lf 12483518610)) (node (lf 105015911211163) (lf 113261777895476) (lf 105015911211163) (lf 105015911211163)) (node (lf 1062977070778040516) (lf 693631310173995020) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162391) (lf 7674701319752812838968) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113556504708) (lf 1080990361923141637) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369609413) (lf 786522) (lf 15369609413) (lf 15369609413)) (node (lf 1958059) (lf 8559964868217642598414) (lf 1958059) (lf 1958059)) (lf 3211591)))) (node (node (node (node (lf 548899) (lf 3293529) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 810742494416699420) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 139654083887216) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 6936723447322287325198) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403029131) (lf 94566925828124) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349415) (lf 1035945568885194780) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 124807320944660) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859795) (lf 7231844335302459260950) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 810743599364210734) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447603) (lf 810742494550982700) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769431) (lf 1022420481317765168) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529086) (lf 8560118000500578123808) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636831121423) (lf 17046757502) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 16643981366) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454243913) (lf 6051252709085342334988) (lf 62129454243913) (lf 62129454243913)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 98962489376796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012101) (lf 126450683084890) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 828746997589819412) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552835723) (lf 8926216220) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221903) (lf 1144039658134208540) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901283135817486237712) (lf 1044959918186889238) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800663) (lf 7010609507207108591638) (lf 8523800663) (lf 8523800663))) (node (node (lf 963853893275631750) (lf 12080685108) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279136309) (lf 8412679162496524402732) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388194831515674) (lf 1022431477239513148) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16913465584) (lf 6936723459416915230756) (lf 16913465584) (lf 16913465584))) (node (node (lf 1319064) (lf 117656670437462) (lf 1319064) (lf 1319064)) (node (lf 34638307647519) (lf 138550948364346) (lf 34638307647519) (lf 34638307647519)) (node (lf 136905372803301) (lf 6936723446222775697420) (lf 136905372803301) (lf 136905372803301)) (lf 3424565))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 139646432886812) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1022413881831981068) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510992432) (lf 846766893925957652) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 927820697673220230) (lf 138547525812252) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11216124826914795094032) (lf 963869282075574302) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 1022418281220735008) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164280) (lf 7010510430214329516058) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563877015) (lf 136348368306230) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 131953073193006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843875) (lf 1022435875957178438) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 7674674288259443916838) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414891845003001860) (lf 131950321729632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 139651667968076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 855761998686879758) (lf 909355) (lf 909355)) (lf 3522875))) (node (node (node (lf 1253509) (lf 3391869) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 16912449564) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 1022418280012775438) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 882809985133166612) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 94566925910060) (lf 10805715087) (lf 10805715087)) (node (lf 3959873587) (lf 786462) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1022425978070679588) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 6494001599448057430048) (lf 2089211) (lf 2089211))) (node (node (lf 18143888236565) (lf 1089626) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150619963546) (lf 126455917625396) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1062975421309026468) (lf 792710503452540940) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293463) (lf 8560226106682844512324) (lf 3293463) (lf 3293463))) (node (node (lf 56628540203047) (lf 1144040758250029158) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 16643981402) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056363) (lf 6789095451536813932558) (lf 2056363) (lf 2056363)) (lf 3375437)))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1335429) (lf 1335429)) (node (lf 7046832169) (lf 927836086473162780) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 9150512914241415659596) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 7010555459613533536270) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 98965106622492) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 131948912263196) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893165199) (lf 124807857881108) (lf 13893165199) (lf 13893165199)) (node (lf 8389599349) (lf 8560009908611962896406) (lf 8389599349) (lf 8389599349))) (node (node (lf 83417800140907063963435012) (lf 11678031918) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103366442524850) (lf 9297969755648862617644) (lf 103366442524850) (lf 103366442524850)) (node (lf 12691900403601495359512) (lf 1022431476434206768) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114718399) (lf 8560136014899087638560) (lf 17114718399) (lf 17114718399))) (node (node (lf 34636696838159) (lf 1117004866700378188) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916332548268) (lf 131948912312374) (lf 103916332548268) (lf 103916332548268)) (node (lf 62129454227529) (lf 6936696424625011425292) (lf 62129454227529) (lf 62129454227529)) (lf 3375405))) (node (node (node (lf 565253) (lf 3211625) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 1116991671687872540) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1080990361923141728) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 936833390257324052) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828891447050372) (lf 125353251864604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 1117024657037197340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858316945) (lf 1022413882771505178) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986667575) (lf 6125039693076896153626) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 98964972765236) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 98967723868206) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17047404750) (lf 1022425979815510078) (lf 17047404750) (lf 17047404750)) (node (lf 3326211) (lf 8560081973902582349860) (lf 3326211) (lf 3326211))) (node (node (lf 2617548835) (lf 1144031962157006934) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 927843784262795322) (lf 140200551866543) (lf 140200551866543)) (node (lf 136905372803241) (lf 7674638245168773726220) (lf 136905372803241) (lf 136905372803241)) (lf 3424567))) (node (node (node (lf 204817) (lf 3506547) (lf 204817) (lf 204817)) (node (lf 33538393350157) (lf 1116994970222805020) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386380) (lf 1022424876948422668) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194321) (lf 828753594659684372) (lf 16175194321) (lf 16175194321))) (node (node (lf 1187857) (lf 1089566) (lf 1187857) (lf 1187857)) (node (lf 132503030849681) (lf 442398) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728707) (lf 1130507970812559392) (lf 1728707) (lf 1728707)) (node (lf 16712130777) (lf 7010591495007622332442) (lf 16712130777) (lf 16712130777))) (node (node (lf 1269787) (lf 918836587491065914) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 8412643134799017001006) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 1044959922616074328) (lf 1859747) (lf 1859747)) (node (lf 3211535) (lf 6936804530807277813808) (lf 3211535) (lf 3211535))) (node (node (lf 125905692565667) (lf 1035953267547095140) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 136353267253326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176133264657432618) (lf 5903633721598635327502) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3309885))) (node (node (node (lf 1384593) (lf 3506557) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 1026932871938015260) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 936826794463068174) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974899) (lf 5903651740395191353366) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 11543085063) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 16643981342) (lf 12550824099) (lf 12550824099)) (node (lf 14564384967) (lf 1022413883576811558) (lf 14564384967) (lf 14564384967)) (node (lf 14020088513050675347516) (lf 8560036935707285307424) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537051025429) (lf 15301910628) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 139650057355316) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563847118798886) (lf 882782497342128140) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522847)) (node (node (lf 88859811120685952419553286) (lf 102258473943068) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821732469624815622) (lf 16643981408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 7674539167076483022862) (lf 7584194661) (lf 7584194661)) (lf 3408207))))))
set_option maxRecDepth 524288 in
private def p29048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43260e88cf0a18f083c68950afa15e01aa7aac06b215e02ca79ac043008a3cd47ac85631ea9431631c85888adf15642db856ea187241481b8908a183216441b50bf95d642f61dd8b86a177012406683bd019d1d36430874d00d542e625c9095a12a01aa850c06b2142074a85bc83510d221ea85ac2af04091dbe438876ea14b056485249a7890613dc4d350b3a1662c8c1c18b18a1670e1c1c68b6aa16301ac3a688610f5e0b5a3b3c8730ecd42be3aa874aa15b043409850ab82ae04d23dfc8690f7d2176434885d0d0d204e4308812a1531e043aec8710eb9429e1e282be8eab21cc3aa50a582060222851c06b03aa42863c5874aa13f056484ec1050379426e290874f80d61d3c40a5095a12a1d3284cc425029e152429084bb212f204c84ac8611009424e37c83a48f1b21843c649eb93d627b4044509181f60222847c15d011105c637c816f82e200a40b74c099812183c597508d85ba422e31f82c28a6f0d6c8418536a11306a42a8508786020bfc81850858de20bdc0b38f9d0a62420e3eb87e310493ea637983af20b1206e2a88fa910352036434880c900720c44014fb58de605947da50818fc61f5a3e0c7c1107b216441e50058de60ebc802507f8de60bdc1d68356a0fb102c2c3488391061f34388c6ef0e2219fc1ab507b9f5e21d283cc4d70a5d41de37981670a6541d634c85faa0e721e44154dbd84c236f2838c6b50c5e1c3a837c0f901ad409e4179026a0db18440558fa6a0d712f425150698f0e419e3a7806a8f8f21843e35065845e17223e5c8270f95418e26b84f8a00f18a4387484b9096177a3a0c74110ed1d1e3788883110e1d1c3a08875103a401c2e78702a02f1bc4221860d202d418612685faa0bf221440d50278de214cc29885d5204d1c563778714a0bb020404281b4a0b718cc38a50598d721c4a417c6ed1106221c3a3874110ea207482c47438e8620ba7fcc06b1ff20cfa82cc5330a62173c33b86fca0af044c09d50558c521ae438742eb89be138401a42e785d601fc17350538c320e9a828c6350dde1ae41dc8710a09f113c2268034a09b1bbc37e904b8f52412637786b50c5e1c42823c2330b8d41162ad864308161b2c2c55043888e406a820c229044615c281fc55b0abe0812423c747108e177a81ec5df10ea2214423503b8c323cac14582dd0409208e3a18822a073183481bc6ef206a1bf47cfc8750e8e206c4418f9ea06b111431986ef0ce619dc38784cf0a5d40ce43c881ca063112c2248034899f133c40e502f806205b2816c69d07ab02941ea811b006940ae1cd8623051540a62c7857ea04f19f438750258aba157c01a50238d6e1c3a3fdc8590ff5408632b901f90ee21e4429501d9efe214280dc6251fc1406622186ef202f221c3a0881d11061d1c43a86fd0cee14ba80ac62920271bbc38850118ab2186c2b8500f849a0b0a806c4a50186128a805c5590c3e3f823d4cffd11051d163a287a8a013090415243498692177a803c6f10a5e19dc380500585ee0d5a801c5d10bba196414c8488a003090417b835e8e1f1bbc38747f78a5e117c40d88850fed3ffe40d8ffd910a21d23d2c8590f493fee02a82030c8a3ef27fcc7c90e9f213c3a74ff7879a103a7fac043044607040f64ff3820606f27f8c055044a0abc10140bb808209ec05d4fef81d206b202ec06100ba023c0564fed85f20dca27ec4fd0a021a72799cf331e0208847854f33843a087c78b4f2f9fd63ccc2138f2e9fd710a42128f309fbb160c2188fdc8b0b156c2c285fa9fd307040f54fe780ae0f44223840c9fcb15642ae83f09e570894111828a9e533ca4795841f1e613c9e7938f2d082e3caa793c41d08463c9a794c42708463ca27f1c21f04363c0413b8eec9fc31be412485fa9fbb01547ee4eeb843e086c7754fdf843a0ce27eec20700661042283c50b0a0e1a727edc42d091e13427ecc057086202227ebc27b05dd3f5608d816c9fa71be41e24fd18ab61bdc363869c9f9f0a047e04fcd86460d127e5c62505153f261b1816a9f8f03f40d94fc58dca19ac1a680850b913f0e21d86e50cd217227e0c04101751e2e439878a9f7701547dd4fbd84463ef27dfc15903753ef602a81c1040d3eee103801f011100060088007000201ac1fd87490fdb21c43f64fb98dda3edc2998359103619e4382c74710ea1c127dbc6ed0f9a1f543a3874310ea208c29885330cee173c3824fb586ba1a1429a4fb384920a441458379012e03fc05e47178dde1ae41dd87169f63217443487d09f5f22143e64fad8dde0bdc35c835f1f1e1c427d5cf9b0a953ea64428828899f1d0444344c9899202042674fa7894e110422f4fa5894e15423e7c6ef0f9e1f543a08743110e208c38785d50a653e262aa86a90c163e227d1c2f906453e862ac856e9f3f1bbc31984450e1e19f42974f9d82ce0d7a7cdcf7f10513e6609681a29f2f079c7cac55907de15da7c9c6a70c1e0e3437f4f918dde1c4c38a86730b9a1bfa7c7c8871f1b21e43e74f8b85ea0d5a7c4c1d10ad53e1e253854a9f0b1bbc40d881d0e8e1d0443a88870dfa17343874f838dde1c4c4438741103a110c30888490d0214ba424c6ef0c6a08ec38885df110e0d2643c8848868f0d2404183469f030bdc1ae4f7f910a220a0dcc0ab031506de0db807d0371170e03e808305dd17062e080870b85) (q (ReplayFast.packedGroup 6 0x1bf489fc5cd0e1d44f67bf852f0baa1c3a0dcc163037144ee3d486fea2731904363842f087a161a89bc229040544d643f86fca26714e41f884eea26340cc297512f871e1bfa896c3dd0fc201aa895cfc909450fb630e83ed1f4144a612682c6a24f0cd418e468790461a1a892c61b1f41448e04e80d4a2431d04432511f822644760aa8134a23708d42e251198d42164436b51178db220d440f511584620d12889c74b0f3a07e2888c80d103d443e3d9874aa21b09341b9510b9ffe1bfa884c09d20dd441e04e80d6837306a40dc51058c1a1bf2881c61d07de3e8287fcfff0e0143c67ff86fca1cf03ec06d50e5831e154285ac4d7215b110c29750a58466171284cc4450a5d42160898134a0f3058c82cc4430a6540ee3a587b305b1406607c80daa00708ec4225001879a10427f1d0e50a753d5601c8f548a6f1bcc29b4fd78c6e400a3fbc6f10fed3ece37c8fb29f93014487f4fc58ab2439a7dac4431f693eb61d690849f3b015481d4f8181e24262764c6012031368e1108fe2910b08c47e248798de63e72439c3af1f5921c623290f090d306146d148678de63b22430c04b2159217e02a90b490b708c485248598de241e242bc1550689213e1d59000909b1bbc82c484b812e3f22420c0ff1fad0d6e379835a8acb15542b2411f8076047a2bec5570af9075601e81d483af00f40eb41d3807a074a1efc03f07bd0f7601f83dc87c300fc1f040b1807202c2056c039015902be01c80ae816700e40594133809604ca098c04b026104be025812e824700ec09140cb8092032a067c049019d033602480cc83f701340fd41fd809a07f20fcc04d03f1049e01d812687c700fc1f141d9807a07620ffc04d03fd049601d8124824300ec090483b8de63e021fec04f07f90ffe02783fe87f7013c1fd4401809e1002389c6ef0e2515fe2ab857e906721e44194751910a1d42418c88510751df6442877c8e7b213c39e479b909e1e6a3c7c84f0f1d1d6642787588f63213c3d84807909e201a3f9c84f0fe51cee430873a8fe3218442047e790c21f9a3ccc8610f311dce43087728ed321843b447e390c21fc23e1c7e30f851ef63f187bc8f471f8c3d1477f8fc61dfa407c831101d1ff641887fc8ef720c43bd484590b2212a421c85910ad20d643488668f6f21a43db47eb90d220d23f0c7e10fd5209e3f0884490331f8440c480b8fc2202a3fac7e10fe91f9641388428fbf209c3ef47b3904e1eca3cec8270f391e4641387908e7321cc39c47d990e61f923cac8730fb11d4e43887948d0f217c343475190b61a1a2efc84d0bbd01ae3a9806a8e971d4403547498e9601aa39fc74900d5006639f80188e7b1cf400c473b8e76006239cc73900311f5e3eb87e3111e404a814c6270aae40a240ec3b502ce0d6434286ef06b6177433f85d72026221c43c881d0a69416e377905a86af1bcc1ab435f8de60d7a1acc6f306b10d76379835c8dfb1bb437e47038dda1c0a299c6f10a6514be378852e8a631bc429845358de214d22b3c5550acd15a62aa85688ad715542b550ed80a243b2855c053215541be028906ea18b156c862508d848a42327fdc2231ff502ee07f80baa08315648204ff780ae3fda815c2492055415e0299056a20318cc8114fed8df23fb27f4c2231fd13f761148fdc9f8708d47e14fcf812e3f3a101c0550405081602a8204840f0154103420b80aa082a208c0570821103e02b840e881b015c206441380ae104a104c055041107ae02181ea86f71be41bd40bf808202fa05ec041017907362af81cc87af15741eb40d980a2036206ec05101b9162e2ad858a826f014c09b413b80a604ea09cc0530271036e02880da81ab014406a40d780a2035a060c041018104d602981348ae315642b845758ab215d22c4c55b0b11161e2ad858683d3010c0f441f1808607c20f6c04303d907be02181ee87e301141f843738df20dca1bac6f906e90dde37c837686f31be41bc4f938dda3e4a2b9c5590ae515de2ac8576a1df014487740278086009a2b7c6130add432e30c90caa07f015481f4fe5808a3f9287fc0d5013e02842fd50fd982a2d6c1658b3287a710442ae83d30d3943ee6c48e2b02fa39fa87cc69d023a43ca87bc5f304a6094434e90f589c6139401a50f38be617c40539024a1e3122c26550ef81f61234876c0a101ad43ae0288055058143a630581d104c541f6362863d0ab616c483e50e78abe17cc0f6828ca1cb11ec871c4dd09dd43860ad81bca1bf13ac34e402780e2009c0f650dd9be235940be8dd0a1b7008c012816ca1b32c0460081a914ed1c163768704a1ab155c31886bd21a9435e35290d3848241ce1d990d290ef41cc43b50d583ee15fa869c63511071bb444150d18d4a181c37fc6ed0dfd39ee2ad8e7a9ffb09241464f8b8776237a79bcf411d460cac79b47a190b21e82790c17d19713be60218fa29dab3b04722817d1b351c0637687009d9309047c54e7b8b621b0c8624e5f9daa397c0bb8ef891071bfc7fe8882900321644004dcd9cf637340c18f249b9739dc79081831b9539366d18d9f02fa3b126d1c177030636423e6c041008a39346d1817d1d911c1638287cca0971bb482586fea19f0c0c34e50cd8de609041d583569b633bc40c18db0906f0c3c41b88590f71432e020804305ba091414647a58f4a1f4a7d8cfb10d0d) (ReplayFast.packedGroup 6 0x156434b868b00b61b9411a85c7086247b202dc2df097a185c31e864d0ce2156c157844722e2114c24091ef00ae127c39091f50fe211fc29c900108561cc4278850d10b61b3c8f5804b028a016c21484b7884a357202dc51f102e20543f2880700b6018425b8d0f042a357202dc5ab00b635723f8c4810ab60abc8f7849f0e4247d411885590abe114c07f8be723ee1b3c404804d1f7e1fc46428ce91aba33f4073814f084a00f48fd47f1809a10a410a85ab0fe21f94402805b19ca33e4640814f007a038c3a5405b896e017c02d91f8901333ac6878d1318e6086c21280e70b5612dc3f28808a3f7083c84a51f784621c842af855917ce47dc39851f9a12a039c0788c6ea3ef1a641a383c507320c8a8fac4531ab634446af8215084e320c07384b7100a1fc42d586cf23e714e439851ef888e128c1598721078d0b7e25e8617088e18f416f84a30e4247bc34b868b23da19c415983c6a3e3355c688857b1abd47b639086e5046a47b42888542a3df12f4223863d05be128c390861705733f4c39085fb05720f1a8f5cca91f0232ca16fc2df09e21c842a14fe3810a021c1a646cd80fe47aa16fc5790c2e12f431e82df1fc61b3433851ed82aa0d32366c431046a100e2e38559088e1c8439886f50bf60d1c8f690010d9a15dc18c8402a3db141c1b583c49fc70b7c1188fe323d701f41a64fe38e423f8a8f4c085069940062159000a09b20d44444fe384620b7c22386170c7a1cc437a83471fc6157c2ac8699078e0f1416e839903d60c8a7f1c5fb05560f0c7f082e497d706fc0e94be784ee07aa59bcca5061a33f258dc38514612b16562837f07022872562cb2307162962201c6f507a7015c1e942df8e5a1cac37286e105bd0fb615980f905c90b7e25e863d0c2e19c42bc83a90c9a0f1c16e82df158a0fb42018beb16362fb45f38b218d4a413258dc6070c1e2cda562c447078e0acc15582310d9e015c8b8885b01120d0c1e2844700ae45c422986f90bf615742af85590d321a5c20881eb0a1a3f8c23d90f9074e057c8f48b1b158a0e441c68a30958b2c5c5624b1b9a7234dc7c08cd8962f0e3c50e4ac596362c845628b17105e44428f4c3a721b233646458cd118a20c341308b1e9fc7111c7f1847ea2e30114020847e855f0abc8b851e78d72469283ac7151f3615425eec6f9049a192c83a837897a32f442538bdca2b30de48ac8374a3cb0e448f1c60f0e0547861248376a3bf03f406051dd8ece1dc28edc21f2075476604b816ca3af02740b651d58c6a404a705c1991c1513ee27d8bf4a3a71a7c38051d18eb21daa8e7c4990a21473603e82eca39709341bd4461888611828e3d067238d47263568712a38f205428f51c5a1ee0dca8e1c6b70e2547063068702a37f044c09b51bb8cfa175429751b985e60cc2064c23b0191305633986fc89f730548dd8823111a13ec8dc8c16a37714e45e8907914e5305660a84fb2376305a8dec6ad234946ee5398163105e46e25f4c825104642044468be8a37344445ca51b782be08e41bc51b58c861b2c2058586a35f07443548566a2230eec4264be9876a1c5438985d70cfe0d7a433c38310cd13ee5ca84fb176a059c1d68bfd02de46b40db87211d8d13ee27d911117ba14f45f484d7235e14c2888c445235e14ca27dc4fb172a417c414872717fa304c8da8bdd0a7a2fa429c911117a146d629c8bd1235a3e9227dc70d09f630528d9c245051d403612282c29f3309142fd4c0982ce0d725abc1d1061d13ee27d8c168eff0be487b8fec89f72e5438c871d0e4214ec7cc83b716ae2ff4539824d235a058c604854117d2111c09686bf09ae14c440f882520be20343bf882909f606842a883f32019302637c853d09ba2f742228533104621fc8c48b7905f23fb434e837d072e156438190d118113e668d791b30a6214cc33b85cf088a1bf443a877d17ba14f47cc51b3836e2094411877f10fe46cc7cccbfd17d246b47cc51b389ba1be45fe8a73235a462466e915b16f146c61b3869ca35f058c53951ad835229ca8cac2f7075a46528d5c44320ed46a62678532a34f413c2fd47c78f5e1f1c19f51a58dfa1ea438951a3871205948bb51a18ab61b2c34e519f8bb214ba8cec0950069466e30786fca25f1a9c897519987123edc40e519785f20de28cac8251046420444688790bae1c5a8c9c1e70ae1464636585888f831f04197518f85f20dd28c6c82f0e25400e31b9002a2231acc09684d70a2e42d488884f8a3170eb417b816706be177483b5189871e1a9c380507f847e0e1c83f42a7906a1b62064c0c90c6e0a9a8c3c7db0ed2047a8c2c13b20ae04541ba51838ba21bf28c0c75110e941a683481aca2ff1a7c882517d8bf20a3a8bdc445019218dc244517985ee0d628bbcfb706b145d60ab8138a2e7111c2a05171844e0822816c08303691c7e04083f08e371c7c38d902d1fc145be0ac834ca2db01f4269516b82c20d628b4c2f9063d459e1b1816e85070a0c2fd516582a604d28b1c1e70c3e15da8b0c2f506b9457e32585faa2bb09241b9515b85f21a728acc24d078d425684a84b6a2af208c4468712a2ab221c3a086fca2a7181c35286fca2a3027c06e514f84923fb28a6c25104a60baa8a5c0991f8145260ee828aa28f16bc88151459f0a14bc2e785d50dfa450e3d4870ea28320ac41487411efe))) (q (q (ReplayFast.packedGroup 6 0x8c434c85590abe33646748c8b257e0624628931d97ce3cbe1918346913f120431187090be6095c37d828b256a0c1424f92c7263e3cbc98e932119ce33a46458ce519aa334c637814b007603cc329804d113d4c8698a931b0a9234e498c8d5e9e5f3cbc98d8427084a357a98ec9cd263e4c8498e8ce71916339466a8cd318de052c01d80f32647194c44f531da63a4c6a990cce9263a357298fd31f1a460844689531f843e085467f531d81e2275401d81470e9a1f6c40284b9262e4afc32981851a2d4c5e98b8d3a939b01344e68d1293ab03c46518ca519224c740a789cd0ca61ebc4ea874ca58f10bc963531d81e23294648865305b14c6e69b8d5d19424c660c292bea62f06141ca531599461524650531399c205dc662531199ca05dc665530f8cda446a986cc9f09ee321a985c07f00fa0d3a984c085010e0d3a983c15303654c162c78c12981f163c60752d98b2a16745574b818b222e0295fd2d9257d4c0e3ae80ca8f031e043b7812ea6030cdc52152ff88321d2297ec5590ab608d42e38085069d4ad62ac855f25694bee2ac855b154e16445524c3d987a30ec2ce8c3e987b16442ca8c3ca5f334b4694845918b14bde19b8b90a5eb00a405e52f3998232ec1858c88a5e319a42e052efa56632e45188b6b02ca2dc2976c491081d4bae51d859114714ba62b18ce0a5b3156c96c859514e14b9e0ae834ea5cb013c0258cb0a5c703bc81d52e182aa4b7e34586970ab6157428892dd891e103a96dca710b2229ba96cc5590ab62ae42c88ab0a35b46b457e52d78e421cd296ac5dd0a694b4e2ac855f045e07b2968c69709dd4b3e24a91eca59b135c29852cb8a723f92964c07500fe04040838fc4a58f156c2ae84ff0821227e14e82d49137226c44f8088a58b11bc961c43307e14b0667e8ca5061634ca95fc5590ab62afe5598abf0b1e2aea95ec06b0fc20f8a958c5590ab628f451d858f14714aae219810108e2134a4e8c9d10d164aac95881bd255e1baa958d2ab21c12766553858f15512746958815900ea06f24e6c5590ab627344e8858f13b1487e080921ea5730574044823125714aee2918510a57308b414652b78202132a95ac22d03d94ace66b8cd10616322a958d2ab1f7d4abe2ac855b255b021404185c4a55701fc08180fd1f894aa62228532a54f041c26852a58e9e1472951c5e10bce0b0a950cff525364a7e30f8fa093171b4c4c5529d844e081a94dc1c103d14a6607f8fc0a52f0a8c7a7529585fe09441b952938b1644dc2c352918aee08bc7d0528f8c4a0a42946c0ff020e11fa945c6e10d394a2608190e0854f0a9c44452878d72404a942c55b0d964a02941c47b09dd4a0626e869ca4ff44ec387527d89ae3ffe37e8fff213149ee35885170dfa448689086d48ea30bcc35f8750a1cb12ac222862b0c021bf443e887510fe200482f87430912439429952799046180489a50a38436428a93bc155027149d64188874a4e701f409a52718b3a1b52937c09706ed49b64328566a4d703ac16980ad24d31d543d65267a026175c1ab4855906a21520f8c22f03e149961798750a4c710dc1f85261904621fc381525f8c52180c2568654a4bb0fbc2b74f978c4a3e5a893c88b1112430441a85670dae073c893525b8c021c0a92cc37d0e05495e0f3861f0515495615c8888a4a716742b386d710cb20cc432509d82b64272928c3890e05493e34686eaa49b180437e524b8d4e0e0c37f501da03a1c3a924c6010d4e1bf28c9c61f23251dfe37c877ea48f407432a524581c6063c0d65243826e045e08b81150d39490604a80f51f8202f48f680d5247f111c325921aa47b48b439f523b88fa11b42fd523985fe09441bc5237823e0ce491ac7cb0ed948ce3c887e8a46315ec0fd522f81d200e40a381270ed61d648338007015d0d2e0aa8227069548b63a981f9052a0352332c0e90072012c08687490ece48aa32ec6650cba17ea915c183024148a6087817702411de63fa877885ab1d2c3d982d4a147013401e81bf214607ec3a987890e7e167c0ea52278b924896041852aa447041c269522180fa14aa90fc47509a5473604191cca43b04bc00981f8a43718947cc521982b614aa851c03d0b2e163c8515217810e01fc26852158dd21722909c11321554846081902d05d940863009020a41f10743a6520d810e0bb223bc5e50bf20a2a233c46708ee17ea905c14b021a13dc09944e989d21a72904c1190d39481e0868120a40b1a74901c1c503d901a6111820280cf019c031806903a61e443b6875b2403047c8ffc00d015947460338063001e004c05691d1024147f6087817d024147ee247850d081947e604b80bca3ef028c0b651f580fa132a8f7c08d019d47b604a80f501ad1c4637991ed108a1f4c4458710a3db19ec34191eba02645c67c78356a17308ac0f65021a0421bf27e9c22d03d537660818fbe993b1d843b98130902f10942a480f1217119fe01d803f1939100e599837f176d0ae641a86d6855f19fc1ab405b897a18f430b82af0ce21c8402d8fd3088e17ec15583c6855f111c30b84bd0c7a1b9411a82af094610c420184bd088e18f415784a30cd6160c15c480981ca038c784480781e2039c70247f1807600fc01e8e5885bf00ec01f8dd885731c841e3863d0e420b0412683c4855f1c8402d8617088e18f415c405b8ab6) (ReplayFast.packedGroup 6 0x1f6a1cac9ef0ab6157c69d8d171a4a330c64a8d35043e03bc11692b5028e043c2118305023e1dac833804d040e340a170d0670ed604820d5c70904ae1bec0d583df14fe417499682e125d62e0c0a68da32402348c667821d01de4c941ca87dd0f2a1ec43c182d3248a0a54642933181ea4cbe04a80d4a64b0c2465252eb8e1249b2170c70920ba0f7c93686990e1206ac9968277063a417453f8b8325d60b8495f93251a754cb60d586230e1217cc34c8291051e4cae18f8fe4a5df330c0bc8c5aa0bb1c242f9862320ba4bbc148822b051d4bbe82e807f157541762ac86230e1206ac2f986990abe417499580ff25dd4cae55d86230e1206ac2ac85f30d32157c97753298086010414852efa5de0a42993d187072941762f986990ab2157c82e52eb8e1229fc1ef81ab04ae1bec90085590abe34ec66792eb03da4c9667e830714614bae69d86990ab2157c182831d072a2f9c3ee8c670eb248ce0749047811e02b26d1d2011a752e0e9008d3294ff06ac31187090be61a642ac855b0b8219ac145831f25a50f7e2ac855b07be29fc82381ab0c461c245c18a7f0be61a6418f8fe5052203fc8708ce90a72368a7f2c5590abe42e253fc5590c461c2434c81ab063e17cc2af828f05164b4c0f6807f010614e48fc81bd0d320c7c66b8cd919d232e4645817f06124baa1efc55d0ab2188c3848b831fca06ac2f986990abe021c1ef8a7f20bb4bbc1454a7f887210f404380810ab2157c82e8ce91b462f9c53f4da399b2335c2f9869905220c7466891f9060e32e4645817f25d50f7e5c18439085e10f420a80870aba156431187091fca06ac2f886990abe114c23f831f03da41746708ce3256633441e58ce904ae368c2b181d924660f7a98cc0f301ca32027f2c43526352e0e0d586230e1215642ad855f0aba4b4498c931b010e3f9442f855d0ab24c6c2158437010e021404086990ab6157c0de831f19ae339c6748cd319c607b498b86d30af62e0a98dc53907e13f96311870903564b4498c85f30d3215642af8fe5052208ac977c31f03d93f9634c85f30e120dcc31181ab25a24c6413b80ff08f60c748fc8fe5010a06f497753198be61a642ac855f051e0a2c23d8fe5063e021c0f65317a62e32541838c8ca62f0c241858cf0a557335c66c8309191534e669b85491a7106ae0d591e98ab61564462c23523d2171a0d5c6230be61c242ad855f113e06aa3c6c475017906ae31185f30e1221543c68cd9118a06ac2f48cd3255619bc23a810119aa47e405e8cb9012a322c63782c102fe4c2614e8a2aa557188c2f9870910aa23140d585e90d324c223c6c8c50c461c242f98855035617a434c878d25564c2633882771e5d4bae2ac855b25d628fa675c21b042a33aa971c03f007a33d296dc4270846353a850c1bf21414aae23a810123f24804936d26d030a05ec644526d992a05dc66152018ab2156c96d8a748f1b231431185f30e1221540d582570df634ec3c6866f08ea040414591f9256a333c1828ca502fe043c0a38f9da30e4c5a3c6c7091a76231431185f310aa06ac2f4855b0abe095c37d8671046209dc1718f9d19fa344c10781bf0f1a05ec6678abb8a7247e23c6ca6d25c205741a7830503a61e343edc7db0729231631187090be61a5c148822d118a0d340ae84ee918b157c31187090be60a44116855b10aa06ac14782dd040a4ad4182866f0a722312059ccd919d231446458ce519a6339c01c818901da02cc0268215029642ba462cfe5082a10d44628cd919d231446458ce519a6339c01c818901da013410a814b15032a043a448c5939a480455593150076051c093876b0ece2314466c0e901e2318a462c5590ab6231455988c1155e166c83348c5918a2aec466859320cd23162c885a5118a1d22555d2fb155548069708a6c950b1d9c9004a818ece049a53fc5590ab633646748c5119163394670818908b22a14540859114fd21560ac81bd020603f414741ab8c461c242f981ab05160a4411886990ab215741919309069e0574968847b07e106ae3848697039e06ac42a8c3fa556487c21c84ee93df00ec01f8c9a90ab0cd42ac855b10a906ae0e783350e1215642ad81ab04ee215642a89cd257e29d45378a7114e61a842ff86af24da44624e6c9cd18b6060c64a49cd830a273242accd919d2322c6288189257d06ae95a8305045a2154384855b0abe095c103855b0df606ac6748ce519c6334c66a857b0ca630320d5d31f0ab64c6c98c804d264a327c6528c910af6106495f865313de30fc0d592e2a64b0134078803b028e4c9495f8427030a345c329903aa64b051c01d80f11ab24c5c20c87df0e954c86078814700761dac3b690670fbe109c98b52b9804601b405e48558c461c2495c8854a63b08c41a652e19aba15246af52b980ae17cc2ad855d085a104490f8291051e010c116810725724b8404453199a06344c98c8c8e9e5701340248c7290ab156c2ae88551fc6103a42ac6230e1217cc2ad855f10aa227e795820690ab1204384889f264221524e6c1871895215616483350ab2156c4e6932526364c746528d3b030a2aac5538aa515521abc31391190bfe215432b531d84621a642ac855f257e4c9c64a8187263a312a993c42701e200ec0a38183030a05dc62d8d03198603fc10a91f90e9a114c40284b4a6434c949639320a64b)) (q (ReplayFast.packedGroup 6 0x3e489151ff8242095c8ff51d1a3a2019a9bcc30b024d4dde080847523f121a60c788688147029405185faa6eb0294228537385f600d2034c1c100d1132e24a80fb09954dc631e84470c2e17ea8adc6f922b54dbe17d82fd209d4db6220845aa6d7407c32c5369a25e0bcc8c05221885a103a162c08124410af616285ef05794d9e43e90c10ad5054e0a99084a6cb025c7e053638c02492a93fc69f24fd21ce120887293ab04344ea5207827e481a9b0c25703dd330e19d8cc3025d4d7e206932d0821482608d9208a6bb02349ae4f958c3a3e529aec0e1015d4d6e13885faa6b3119c05e5357885e022298bc093262d4cfe0a0933ea3f710b48fd478d82021e32149c6df022d0a2614485e705254d5602782e0a56f11d495b47798ef20ffa9a9c56d0b8d160e2c18206a6a305741a6534f886210429a6c1e9253e07b29a5c47b01791e063c081ac81fb03f47e05349811e02ba1fdc41907f5330e3e5877693ab04fc4ea8cc2a68f1e0c0d848ef812a03d405e48ed91de23b4044520f809e483a9a2c01d004a02229a1c1c506054d0600d802301110c6618c869c950b1d545425235a46a049a99fc04b031a41a299ec11721554cee1e783f0a673013c1e5912ca66f0c640f65335846a171a999c3cd20021034996c6430b1148a60a39228a64f046c0b953258132026c2fd5321807606c43c187850ece1d340048120a537088c94d531789060332977c199053a032a55ac08302710b8601d82e094bb297451c838315694bae1e5857b07f949160ab91be892f03d47e0448d891a125c2fd47d98872134a15bc41707960fec1ee87d90fdd0ab615682b70bf5480627b8130a3bb043c185811ea26701343a587cb067142fe24d90ec9f3b1c243984f2b84320ca419c4d6f893e103269cc20f037e075a606c49f220d276626e852309dd27568ee81208fe71fcc833800507f521a604980ca8fc321a46b7817b1af514fe977818702f6313a0d5c28b052203fc05e40b38c461c2429f80290a720e540d5869901661b9c18f43958be615642af83e3017a01fc07f81ed051502ce29c853f021602cc311870903561cb434b85f30d3215642ad82570df63034089926d072a0a3c1f18305063e1b943f089d913aa488c21984ee872b14fc60681130a7200a405986230e1206ac396868b0be615642ad855d0df602f4040807f01fe4c6c2e2828b072a1baa606c5390a7e1a5c34c85590aba047460691f9010244ca606c53f021602cc31187090ab2157412b86fb139a0f8c18292d1263610cc6064d2589ee32da606ca6d0f2a4c549938d3893ab1e5465e9315023e1dac3ac923318c61524632453f8a7214fa3f0cccf181a32921cac22d0abe156c10392b524da095c1ca453f8166188c38481ab0e4e1cb42f993290d161a642ac855d0df614fc98d8435086e10cc2158073010a021c20a86eb204a3f342f485f10fc2027425185448fc3157c2ad82070ab207b4182868b0be21a5c2f987e11a4a0a3a3f0d26d0f2a095c13b8095263e3cac3f08ca1262a27523f0c03b024e1f84990810f19950e5613b83949a4b029c07c813505da144406985469a0702748124c0d9a7606140a38257021e3e7229fc6230e1206ac393872d0d2e303429f8cbf8dce13ba4ecc9d9154932f66668549199514fe34c85f326521a2c2f485f10ab6157437585270a46104418f83e32572487c8128095094614fa1f1c5f307c5303634b86e309dd2aee028806d058e0bb255cc9d117722e641d68b0293a342fc1d783b515bd215698b8cef1a4a0c3464947e1828e047c3b5932120ce0f7e0718c80872b1a64182831f066a1b943738395263e0f7c3c9c415243e2e0a1efc79513de0f7c3c98cbd197e01340778a8087bf324464780ef009a0f7a3c9c10f264d02ce311870903561cb42f9869901661e4c42a831e8f2717cc99489d087c70a447f2828e8167188c38481ab0e5a17cc994869919b202cc145829119a203fc55c8ce907c6338423d91f919160c8c65c830d02fe4ac21f1c0b319a2095c38486230be64ca40d5872d05160a4407f8ab919d2086c39386990ab6157c2b18423181a08c41768d03060a076455d82070f260de43f09201017a114c1f152018bd217cc04a83c5058d340e66c8d03061a322a681c55916e930366748cd10ac6336434c855919ae0c741838b749573334401e8cd90d9e1a642ac855b0dca429437192af04663f6466b831d082a10ec6738ce3060e08646728151009e0cfc5bc8b730f9212cc83340b38e1206ac39686cf0ab2156c059827719aa2ae4670803f181a33a437292d3045e335c1828d030b8a087419f8415086210ec3e48ce319ca013c0799066981b2ae467080b304ee33543848cd903561cb42ac855f181a335c6d181ed1916021c184921f16f241763298ce4981b1b9c8634ab9816609dc66a81ab0e5a15642ad855d263610dc219842b19d233946718fbd0ca6334c2bd8c0c81671c2466c862303561cb42f985590ab6157412b828f18a23f9482e86e50dce322c6748ce71f7a06242148cd3218e338498d8433085633940598ce30af62a9c2568ab8a18f1a5c1ec84eea0bb1c246d1c699063d340e34c831f0dce322c0a58ce699d704fc661c10d025d32562ca8c0497074b6c6a9841f1ab929fe67590c719f91f761868bea8fb719ac2e04795829e051c65143df8e9a) (ReplayFast.packedGroup 6 0x4f42a4ac58d29271a843048566a2f30df41d7948b0e123ea44438f8d22f2524c53b481d894e2072806c64b201907560df81d4a913145c2a5481da9123e9a29bc81d1f1e14daa49c16517f15246122863f05ba0afaa47c63f058152362fc82c0a9171acc34f9004a91305e42a841d58f3a1e440fd911903a951eea3d9396a90f1a0429a547ba102223c7d453ff82ca4ffa802c2f7075e4e2c37f900528f5521612282c0a90723bc160427984d209e42fd5481907a4352439c63510e5032616580c8a3730cdc8dc547f84920b92a3ec7210e6151ee9c5913aa00b21d42eb8faf200951e63258f98961b059458645878c721b2c2d68586a0ff045409d4705870e1c1483f54778f6e0c3aa3ad19f249951ce2f986f90d9248248fb5471880a0f5aa37c385272d51b611f9398a33f21ec43a885d20be467aa35c117027551261229256a5ab059496a835e8ba73ea4a2488890ba621729f9c44127e515fe0fb857e9f6317742ec8fb110f14ff61d682f702ce4ff2a34c6ad200d519e3149022a8cb028c0b954498de21c3c4449449110d47ae1d98635048247aaa31c2cb0cad211e31b8441108d50562229414a8c317bc147545f8c6a49faa2ec6190519516e30c828ea0e70e1c11f860f20e530ee2ce8c3aa8b314f45ed54578bfe2112a2ac1c50d39514e364869ca8a3010c191529388161b2c3219292a89f3c1475681931c3d30de2c88c36a89b188c815866b0ae1512e122861905ba4f42a24c85d2066467aa23c63d097a19c2a22caad22a62a92a21c7d11112499aa20c63f20c150fe04680e101614ea631f93a8a87b1bdc3249060a41b0204906541da83a0deaa1dc3690bf550e62d68670a86f12f4a1ac44708fd50ce337847ea84f0e64a1353f781464fdaa18c1891b1910262049292a85f028c9e9542d877e4432932c6b324c950ae32085869f33188c0598f988e7b1cf4098482d908620b2a14c045008615daa13c3bf277941be122900d20de47b40e0828ca84b1fec22d54238c7e0f1aa10c6930d2e4dc2a0fd325017d507612483a6a8370dec1bb82f9074d50663618586a82f1a3c37554158c6e2112a09c05500ae162a3cdc1f90f361dd2a08c44308bd15fe31385950d5e15faa07c5d508bd503630e8fa0a817043c08f52f58c3a15ca867c07d25e900c60188033219d1cf639e8774a81318e43f354078d9a02f21f3c03307ce4f12a02c5dd06b5500e04b8172a80317fc2ce8654a7ff14d42ec885ca7670bec9d945898c821b1c2c453fd8de6207c412885d2102176c1af53b3848e4eca9fdc5e50bf20a429fcc04300820a220bac03102e94fde9048174a7eb1b2c86242658156184413253f38c2221129f8c23105c90f3e1e78450a7df05fc76153ed84920be41cb8378a29f0e5c8a753eb877e4fa61268376a3970efc8e552538bfe494a6c2c185030e36129f3d32501794f960c281871af14f8e0d5809705214f8607f80c0a7bf18b432b53dd8d861622817c02d205d4f6e76081811b354f662c681cf0ae1102602b840900694f5e0809364a78f3fa415f82c710a308ac9e3483190622142895c5ef0be617e489553d584660bba9e9d20902d94f4614788ef20194f3e08382eea0df0afc83782c6a79b0bfc9d3837aa7974a442e48fa0a083410410253c9869a0c829e3c0f905dd4f162bb929103d1177e22185df108a42044108fb4a263408c26b9131110d4f0e04b80bea293091c8a453c18b1a0cd436b53bf8b1a195a9dec24d1fd94eee93b831ea773181c3528566a76f3cbc18e53b5806a015c9ca53b383ba07329d8c163204d4ebe30c824905154eb69d39238a757164486a53a9848a18642fd453782ce1c5438985d70baa19f429b50b98c4a4a3c85c828ea74f00ac017816ca74b00ac12381aaa4df02ac1c58daea1d302fc04c926e8f470e3411d82cb1f2643a43d18880a27744ec80947c18d7a07dc3e093a0a747492c83d8866a743163c86a539f85ea0e048b5539d866e1acc36b5321828e4c828e2c6f923894ce620b93389987050c6614abb80e22aea3f9c04f0fe548be0c1922ea46f052491b4817829e205a87bc6f921ed1fde22187f6a7331ae49cc4f2b82823caa93fc6ad24fd4bbe04992ee872b178c1ca466582821992913c43d244d3f162f18fc4a72f0bdc9cb53958c824e52943c629250d0f7621483dca6f305249bc51dd8292477298bc0e7262d4bae21192eaa66710ac9995201828a48023eec20f0fb948ae0a3922aa46308549185215846a485258dc37f16352c5e1c68b16a2331abc88c5353845e4d4a9cdc49521cd4e061179380a66f08b499b45838452160a5f5c20f17d54b262f192c887c7178c1f1523382f248ca8f7c0e123dd2f9e1158be69013039c404480781e6201a430c13f10c1217e112885e909f1bcc427484184622102981c0e505ae4c0c3d54497812a125a7fdc1c11ff53fde2158ff69fd3010c7f45399875e1f5c8025397847e0ebc1ab53958d8e4a4a9c9c5af0b5a1cd29b9c2fd26e54e460c18e66a71f0b748d9538d82ca14ca267c533099e404a9c5c5cd0ba247aa847c231211d4e2608080c0882710b42478412a6a710dc9a953879f4207aa9c2c2150ac606fc0ea510781f6125488353838c96128a9c0c56d03d94dfe0a8874c8fcf186433843dd82a21b4c290400b807e1f9c3a6800b07b94df607f9364a6f7)))) (q (q (q (ReplayFast.packedGroup 6 0x1a49fa8db5095f07dc608431388861a8c0c0818906261ed482f85328573073c32684430d460cdc17986b3061e1ee43da87bd0ff6417c43786d9273e146c28c858d1f420f6473382b902fa14ca15ccdc108ba09dc25791db1ebd06e65eb86a3066e0bcc53c838b0572073c18787bb0ef606e215ccbd70c2229e405586a3066e13cc60d81ab1816186c35990110aee16341ec846105721fe20d5c6f114f213cc60d831117721acc2aa86a1222e449c5bf82f3180606ac59a838b03a220dc187858d0b221ee43da8c110ff6499426b8bed236a2f8483684d98a722f5a0d5d15f0d4215842aa86f9016614e45eb81ab039e3fd426c8c110d0e2fb426e93f50d9616cc90246878de242d426b868683570924059839b0c2a1be481581ab05221984992515f8d9e1cd241bc38b106d445e2798c1b06222ee41cc91171f451fde942863917da19c426b84a50fed445e2798c1b18060c445dc83990a722f5c17c86a10df21acc0e79169066a1364608928517da42d428b9116a16f094c1e38fec909f3e4c1c681d128ee21ea41dc24d22bd20e6a0786548ffb135c84c47d1a77242dc8a941b983722c0a279c6fb0d9e1cc2188c12114f20c4460d83890d3e1c0443a8faf0fa10c460908a7909e62cd41c2823f0a722fec5eb816510761f54411831089e7048453c84f30faa208c29c8bfb06222f5a279c4f3024229e43e8c873160513ce31180b30242300c37a8997132629e417b86f30d661b3c1be83810a722dfc39a8bd717f607d40b28c0b0aaa1a8430487fd16ba090442787d30fa220f4a0a885d27562f8426b8c1109e62fb23fecbd70c12265c4c9863f048a0b749d493c105160a3c8a48fbd039e02a40ea93250b1a160417585670d3a20e49b787fd1f4e2f82857d0af24654f0631f824505ba520c147539d821a0b829b4c44310894cde8f6828c8a6f0ed429b52ef8df251021f3c61d07cd4b5612893cca4eb039497752578c2650e28d7c617286d3e6637a8f988c17182c8d75215887a485291ec1c5266d4696026923c8e371be438d51338d4e4da288cc03d226513662c884d9223120de30591af03a220da8c8c5ad220545e60a382e0a2d70eac565506f85ba41ba893c33716fd4336363942a8bb7207c412885d2102176c1ae47058c1e1c125f9c38314612fc61d6835e97c7186ca144b7980f2010c03b834d064925e6076909490e70bdc1d6916a900718ac25586548f4f200c3d34865a2a649d49d547cf87b21634892477796f22cfc1658b188e7b0cdc59f45d385ee43322c5c24106ad14b631584ab280113664329492824304847d444cfa16e1bf2198c2dd0fcd048609086b3110e3e34819833114d6462c5004331875e0bdca3787cf165507d60f3919322c61cf433586cd24ae0a24125934a8243095c8bc91a50a721b3c38687350242221c7c69033111620f41d782f703ea19dc350833125aa42b4532433197e2464c2c693930cd62fcca2490d5169d0c460b2905883eb07d43599179111220d48d282570a72188c367870d0e6a04849e086f5110e3e3444590c1075e0bdc37987cf0ba6133c5328a6f0d0214b430494991456091416e828b051e073ca4a81d483eb1acc8bc8889106a469412b85390d9e1c3439a8121278202cc37a888d0e860ebc17b86f314d625dc4bc8bcd17de2fc42aa860910ba1ddc5ec863d06220cc45f984f317c6145c26c86d503ea47ac16e8b4e89e718f437a86cb250a46d4205858b05f64dbc2d994790405136617b83af111246948bc86b3106a095c29c86cf0e1a1cd409093c117e21bcc2aa885d179a29ac5f786090eee2f6431e8311111a1d0c28b86d50a9e07d40bd82dd10e62d3a198c97912ee222c41e86b3275616445a7912726de4ea2188c8350f7e1acc198832f0db21b5c88c84f303e616345f9919117c504861d786b305ee04843518a310f9e2dc2090c3af0d660bdc26c8121111220d45358b7117e22fbc9ce85a5062113668d283af0d660bdc9ec81218f9e29944438f8d2066222441a87bf0f6e0ebc35982f7216a1f3c856918b099e28c426c84db02414f6653593d916e14696a52948b29360e2450e94a529160e0c1c488870e820ebc3598a31234a52a68a98a6ea34b1a7c7cb91a514c9529e1238202a783464c9e0873ca94b29dc5fc82f70d660ebc3e743cd879a0fc20b4c2dd0ce104860b48120a9471da4903549f8c7a128aa4ec4ab0cb14fce3148654a4d318cc9f9481da4d20b4a3bbc88b0ff63e9c253888d0e86221c7c6881d0aa2061c1ac41f58b1a1b4ca4f87e683ab23bc31f8671058204047de80bd0ab64c92090c6b3293a0cdc9ce8331065e1b640a28131042a1ddc3b8876702420c4c01e81f503a950e631c9438a94318e42d68fa108de19c2a4fc4a50a95469e31e91a6a93b013402583328ad70f642b551a58c1a4692a4dc387291552663798635048221129cfc6a327390c464438f8d28de222441a87bf0f6e0ebc35982f7066e1a8c1c0949906224e7c197833123d60c3c28b886103aa1dda39ec1e7064907d6359832f06621b640fa81450e791f3e0b287cf099d510e0d484ad0aa149c63509270a7b3186c1d786b305ee0cdc351838128861edc41a830f27b24e72a4cc3af0d660bdc19b86a307021b6441a9442983b12ac2568c1ca8f31bd4a3c5497a182524a267c35f0bae177426753d1848a) (ReplayFast.packedGroup 6 0x10ac7fb83f10902114c25e867110b612dc4df847b12f233e46878c6319ca328402680e90306053c9178ab703a23d524bccf8119a2334c01e804d191631440a58978937f15642ae83f108a633ec6888d5b19ce00f402680f10f2a425225bc4b70852109c6ad44b7896e357a3a7c74f137d277620e841b1abd26fe2ad8c108e9f52bc8f491f1137e106c02787310d9e1ccc32689b3295e47a4a1c8a7f25a217a42f192c50ce252e4a5d80851fe652dc0a7854901e214844ee874ea97701142ac855d07e2216c2298f81296d4b162ac855d258952e66ae857b1a1d52de669857b19d126fe8f487310d9e1ccc4d992d1008a15642ae89bf07e2114c237864d0bd2178c3388d5510b63e0467149bfa5a20fac29d49b3a5a21a2c34b85590aba01cc038805300ae27b41f886070d4a52c4399851120d626fc4d9927d138d50e6116855f0ab207ac05981cf25a20f64a1c8c1b26cf181c352936722a552d621184291aa152ce67a8d391a1152c60ae86e7069952be2ad855f25394b4634b92d109de1b9c7ce54ad881e3532a1cc55918154b46968815d0d321b9c1a3834d045a0c8a4fbc0290f190b8e2f185f3265217a404482e30fce50e4145493392b627dc0fb8932a79f08c49e754ab8e121cca974d2e919d130660d58c18a09b2ee48268c1aa94b0b041e344af895e2e62987c5590ab610ec987549b82aa4d1488e51e98dca47a2a4ccbb907562e629a0c0ff26823f02790cf21292b060c0bc8c88a92708cc8b8548b8ab2157ca00548399f2314c22c8cf48acb29e49448ce90aca1c2469d546f8ab2156c11a946ea9034a0c1f854778bd2178c3728670a8df10dc2e3545798a2335412e8cd098db329c636819319711fae3f5887b1f25432634c8559063a302c8648c1a9e433c84645544d80f201d41725441843208746764c9799e6349c1858c96a873010c2f985e3051e078c08080888a9b300c53c854d160543262f985e305162dfc8648b3488e311c41f845058ab615742828410a1930e3486454378a2613ba974d2e919a11a1e35d86868acb061465244cf899e1592a15c1d116695076114903ea83315642ad808100fe17125f6c33b17da2faaa0ac5590ab6302c2c78c10a81f2d741658b34a80b15642af8275280308ac0f5505d99d2417466a50af99c2317c66280e9028e42ba9fac00d24554f6624080da9a07044c6814d49990a35241508d22a79b10ec8b8477fa8a21dfa848c43921214f263009036a7732d3c1658b2aa75750741ba45bf871a0e4444d45bd8b7a16fc044506b8c7a015c028844720d54e9631987b8a71f43742418ecaa6af19043639412a50f16c4a0c41df8c3e077c9d252718e121cda7dcc2ad1f912d1605e80c10c324c92574c05726ad2b3e57483bb07722b3a574cb45077a2ba2318d4051f710a9631882a4a4d70e1c11f9267876618d44415265a0be1a0484c4dc38306370a8b0c38102ca458292ac55528ad40f62aa8607207a434290ec8750e05118e84088810e05117623185cf08b945c62ad85590b8d220e441921d0cf245c290ed0130ce6220a902c387272d476e1d79286a31b180437f47d58d72499a3d2c3870c1e08fc3ea887f02ca1bfc33c835c854b0eac2e981f70f4a0a928b7c0690406089c18e515f845e07aa8abc2ff04a20dea89ece251e32064c75b513587d24f12897c60d225d449e04b8034a24b455c2994b218c0e2c8288bc079008601dc9e44fcb84920e5c7e550f1809a196a604c16718121a1429850b789ae059c29a50a1a0f643422a6c1a90a9941b630c938ea09b0e2453c41ab83562e625a1c3bb168540161d99004a0230eec5c7500587722e1a70ad05f227936d61de83b913f934be3569469209a49c22ebc38720090abe38a87130bae0aba5f6c78f0f912f8631487148b4316849354bd78d7240124cbc61725dd2656356925528d12646217841090df183433e867321e242b241bc82b105240cc7bf90ad0cfa1c4a3fcc6a721c91fde4179027231a1c5441186730b9a44d23dec4ab0c02152c43b86fc8f771d048a947b98d5a1c3a3dac02b005e05ca36bc6710c2a1cc232dc20f214116ce3b98799243913ce04680ca88c309ec9be4313827204d43628116857310d4022805101f2423a0fac225058d06ae0d58bfa8373028c0b641ab8356302c0dc8b7f0d9e13cc60d831117720e648b4839905f2186c39a93b703c2079429c8bd703ea2cd43088a790156110c2ac899713260d340ae82b916ba0934977837907aa057c277853307b220843fd846085730e6417c8735276e14e40fa81d517ae29e459a80ab18060a5485b82b903522c0a15cc295073214e45eb861b0e6a07d459a861105f21be44cb899303ca078403482eb05721b341a6916f27e205746cc84ef03ee15b43fb8c1085730e648b441d5817e4f0c1298378837313cc60d853918062f5c3678305068e1a8c19b82f30356302c2798c1b0d66457c0dc8bed0a2e1a1c2ab8d2f182213b42d6912483732f5c2218a790d9e0c141a3833705e613cc60d81ab1816186c1888bb90df226544c886b303722cd41cd8249289a073c15c83130b660a3c477865b03aa1ed45ae80690ff24fd43df8c1103ee0cbc7a682a11c29196e35183370d6616342d6865b0dae30447de82c110d652045ae47b59f420f6422e84a5094e19c431e8be08b670b7413b866b16ba)) (q (ReplayFast.packedGroup 6 0x34241088155009a00ec9959345281e3fcc3a4540fa03e1b946a953459a12013401d85590ab64d143a48415203e4f5699a8d52a68b05547f9c1471fe54cae0aa807f069a34240aa803b0dca354c80f918d029635445bfc503027122162128b831aa21ba499a47ad83fe34f43908295078d07fe0aa8d0903fe0a545bf829b18f6346c07c87ad034a08c414a83a927e20d148a790048f5b08c498e872b05d907fe68487ad03fe346c10888851a9e03cc16b93058ab2156c32686531aa61b942e048859a1207fc68d821102aa013401d855b1f86354c80f88850e92037c864c0ef1fe706f46704885828e427c67041ff87520554684804d007617a42f9855b046207fc0d288852192354c1a694b1042a1cac6a8814b0e92037c60682ef05da353c12b82c7220e4b3c7f990ae9f8f1f6c3a441ff84620ea40aa8d09009a1e5c01d855b110a43246a98345296208546a8814b0e92037c6068d4f0cde4f3c7e3914f1a9a15ec0ff83af17653f1e21693450269303607880ed19c23f1c62f47db8422085468d87db1aa52dd65ba81bb18f6064c6704b7583763384077818d0e9233148838d4f181a2dd2971d2d118f603e41599123198a063496dcfbf19c14b460c991f19bb233828c6c04d042a1d223edc5590ab61b943ed5181845a156c8c088851aa54606a5a92db083a041c5748d4ca227326c8148d090d32156c19a84af0f8a07dc67a8321061628ea5bbc10316ee0cac9838cae96ef444c3cc8d530da62dda889d113066a1a2c5cb92890dd5444e08184af052a08cc33582ec988b03b46a74b77a51235423d5c04d19ea4b8c0df9112895f0cd43e287ab065632bc86484ae96eb10646a644af988a338419a87c50f560c9c69e8c9b19ea0c2c34c8321029227bc109804d0ab2156c59f8b7516ee0acc63d80e320ce196c3e48257067e12bc8bbc5911aa543262ac855b082a407c6798d52a03f1054a5a841d0a0b14146a64c45866a1f143d5832b195e040c98347c58d32501499547ab993605241098cf5037e0c2c0fc87530f8a0ce23ccc6cf0b3315642ad87da867b025494c400380060cac109804d06720cf43cc8cf525c606fc18381f91a6a1d4c3ce87ab0b32038c07480ef18f6317c68d85a3812a02ea2ccc6cf0ab2156c3a584151822354c2cc85a3174530462ac855b0b82524c32682d71a35000e1958213009a1a2c34c86910ab61f143e4876f0ea630440ff8003002604cc09784f10326063463d8cc5220e353c0789067082a31123ccc32b042601342ac855f06720cf41828fe503de4b4c68d82571aa603bc16987af0f3230440ff80030b321d32679c2330cd6171265dd2b519360c140c18147023d31d6a02948b1a6a095c0c380ac988b0fdc60dc3d31a993046109832b03f1302e163902905852f1e1d78b4696ff156c2af82950546082c684456581c603bc63a454d92fe182c47e44358b224c121bfccbb031a063c63541a5886a304481481a5075215945bf8b5d178e0dfc8f48c190e6643241be85e90bc619c4252868b0dd6144c2ac8c1b1816434443f87430a9930460d283a916fe2d741bf8b990bd217cc34c82bf16060eb45dc8c1106e52f1e2f485f30ab63ef47f282be96ff2e645bf81a48acb2e640d2856516ff0edc581456596ba0dfc0d283a90bd217cc2ad85651f7a0afca4582dd0e652cd632b901f2319159621a869906410dfe1bf8709034a0ea42f9869906e62ee21bfc37f034a2e641d580b3075210d42f485f30d3215645ae8c190e5a4f1c384831c86ff02cc2ac855f03de2cd45bf918106fe1c2467841a5834a2e62257c66b19e506962578b5d034a15945e38c118ab2302c60d8607280a0b241be84350d32434443e88431822305c16e90a69823156c60894151889429e19083a6a053156c2af86bd844a081a0d2ca792052156460586a50d7a17cc2f48b03214e300c0db81a919d247a416080c30349429e2b2858d20522f1c1be84350d1617a42ac85e31816306486886eb0e6621fc28986710e8612942a650298aca306a65dcca9033231ba0d2c1b70aca2f1c1be84351606306c53c8c030c0e06a437f8cd719a621d4195877d03491d3e0b391768d7b12bc5ae4565978e02cc65d839923e215941e1874f05ce34622b2cc1923e22f1c65d839901660df421a868b0ab2156c6088c0b166a2ee460b86bd0b1e08fc17b83570fa620f481481f3214e33cc2b286eaa14f17a42f990a6a597457c19051f18e5a3062679d41927a932ee2af80b30ab207bc65d918119e532ee2af80b30ab207bc5e391f106c6460453c8cbb1606058c5fd51f1978e02cc1cf51e98ab6157c6d1c229040d2f1e5e38da2a3032dfca158c0a9b4706dc66c8a79160606a46014bc79b464602531ca63071e0e045e34a6395860e0c5315181a30202cc5bf8b35071629e28c0cb7f18360e3c53c4da3886a368a622c6270cad12be2ad855f052a082c25783c71a0926fe29186ea9367135c35f91808e9f503c60b4435a5a21d3c21a85590aba10ac98d4435a5a252bc8f4855b136626fc2198435182225e48f88549180526fe96892cb0e9d26ce3a792d125961d3c05992d1295e47a42ad8081010a021c219834d0e5a0bbc7df885b20ba31124bcd4b91aa9216ea5b8ce28e9f306c96884ed136652bc8f4943914fe4b4402285e90ab2178c2ad855d0e661cc432686cf0e9e) (ReplayFast.packedGroup 6 0xec2ac855b0abe157496981ef1fea07b46a982571a12021c90782d31a9a0a74207849118f504960628d290f061d9c0a48126820f1e0c3b39378819b065c19e40c5820e346c0988ce101de083c0a38125019a03143b387550be6178c9bb8c5f035e02b4542800d060a32ec67a828d061a34d41e9c709074d04c684f80cc820f0334083813125b6083e09280cd03064ddc62f4131824a03143b386990ab2157c0988c5f0082025c5f3846119ea34d4191830d041e33840a3811f021604348128053195d0d1603b813482630334083813101d24b6a098c0cd024a03143aa8131015a023419ed10718f507fe15991228263033412b81f8824b07fc0628cc50262317c0be810f0ece04920ffc0c50eaa33140988c5f02fa0cf40ff8d1a867b03ac0d7904683ff07fc6708305041f056488a41ff998a04c462f80cd018a1d549198257035e346c0fcc231020e19bc1774131998a043c0fc80cd018a1d9c1078ce12626051c08f8305256a33d40ff8131042e086c68d930f1aa507fe06681ff068a354c80f83f483ff04040208d51296a07fc20d8d5302aa353411a8fd883f301340fc420f819a04047df4131819a331408780c50ece33849898147023e0c1495a8cf5061a34d40988d1b0cde2102098cce1028e331401d80ef0e9a1d840988c7b10d20a740fcd4af1a1104c696780cd818a1e2c01d94af1a1201340dd80cd1a3608440db8ce1028e07e414a829d18f64cc410781b7295e34240668d1b04220134098803b18be06bc857420f819a346ca578d0900760134062878b037608440db8ce1028e07e414e8c7b00a20a543b3855f0aba448c04e807501ea00d462f810b245507e66a79305026242c20d7c5590abe095c12e8fd319e903368f881f918f60cf462f808d018a1e2ca578d09037601340988d4f0eaa00ec0a38c75030633d49ae820f0e9a1e143b080cd032e0f4c69e40cd819a129c0d743d3a5c6063c657911f19890cf60fc8c7b046203143c594af1a1206ec0268131007615642af8be701fe33d4107833d04f611841728cc5052a024c7df8ce1028e063c3a6876101950cf62af855917ce33d411894af1a1203143c587670d3234d4191830d0fba095c94c8097198a043c0bf811f027e215c65741f9818a1e2ca578d0903761d9c02881f919ea37646708147067a010404a90250216168c69a830d030a047a19ec03b295e3424062878b037607e467a820f026201346ec8ce1028e1d343c287670eaa317c0c191ff19ea083c07c823105ca0fb417782951a7a1eac1968caf02aa4c7439581a507763fba0fcc051046203143aa85590abe010c95a81eb17ce0c6c182825718be34d40c48a85208e04fc6628d03195d06ee6a785590abe03cc07380ed1a3631ec62f85a317ce0cf469a8cf504ae1f72098c41503f10316a57803b1a1201340dd8caf027e1f6c1fa8749018a353c076842f18bd031609882951a1206ec657813f0fb600ec02683f50e92037c08680c507a6317c0758d1b046219bc17640c5852a037c3b887ef087210b421d8d511a9a354c90084f70af6031420093d918f504c668481bb195e04fc3ed803b009a0fd43a480df0262317c21783f71a9d10be34c85590abe03cc07380f11a3631ec670823117ce168c0ac8fcc87ef04c462f81bb07ea32bc68487970fde0f4c21c842d087635446a68d5309ee005e918857b002e0ffa1e9cd09037632bc09f87db007601343b883f50e92043434586990d22156c1fb8d5125be0f4c6a6920b24020cb469e92e31a3603bc96d43f79a1206ec657813f0fb600ec026877107ea1d2441f868b0d321a442ad815d068a354c1fb84f107a635342bd852b0d9e16ac326921e87ef0574086813f10c204cc1968d3d25c6432468d43f58ab6157420a81f903fe0d146a9841d25ba35321a2c2350dd24f320ffc4150d161a64348855b068a3542098cd09037632bc09f87db009a00ec34586990d22156c0ff8131010a05740ac8d5119c203a43a481f9068b106c96f8c1a83ff1d7c04080df0e9207e407d810518f633840c984f283f315642ad88851a9d04c668481bb195e04fc3ed810d009a00ec0fc8d1b03fe31ec0758749082a1dc434586990d22156c5ba813109e20f4c6a6841907ee0fd46a78495161107fe075875f16ea13ca0fcc1bb195e1d7c0fc8c7b01c24b4427941f983f207fc69e41f99a1206ec657813f0fb601343cb877100760cb40fc8ceb037e066c67a8cc5008646048838c450e9107fe11882b3068a0fb41e0912327d906ee3af815503fe34f43d681bb1a363fcc2178c5f0a4a31ec15980d5005204d2217c75f0f5a06ec68d92ff082a01ec7f9823102aa4c740298d09009a1e5c01d86990ab2157c5f38cf51f9a06fc107884103f616f46a9857b1a9a10bc2168d511a9e052c60687488a4b1d7c3d681bb1a364bfc20a8155263a3424026803b01c204e42928d5102963f1a97fcff30462526a7f9c55b0aba020407c810701fe31ec6a78c5f23de120424194ac83770554684804d007617a42f9855b0aba0b241088ff3058204d4014932b0376020406880f701f6103c6708d4f1a9a051c97f41bb82aa17cc2f482c91fe60b0409a802926563424108804d007615642ad81bb19c2051c3a48415203e503c9ea41bb82aa06ea995c0df01e6035c24a8d4e9fe73fcc06f80eb01ca317c9978c7a9fe7))) (q (q (ReplayFast.packedGroup 6 0x339424184251916052c073803b009215642ad81d9053e1934335909519aa083410e85c70dca335a14fcc8b007615642ad90a50b8a446c114822f19a63344959945721e107666728483084a039c0248ce9053e1cdc36781d920ba5014668821b00d6206428f84f10a8107662ac855b185a0764618429f99d233942f485e30c9a19c484a9405043633420ecc5932129075e1f581d38e1214ea0ddcce519ce030c2f485f100a6015c0998ca90946269c67141338d161a5c083c05300ae1442066c051233903163379222811f0a341d3406785424c0a001c0031935004e30384ce801315642ad8c3c8007002400181b72626019c62f8ce126ee023c68d80ef018a34a40668149020e35449098caf021a004c09141078d2e50da033c0090006060c033408f8012000c0628d290ab6157c0478c5f0306041c670408f818a34a42ad855f011e041e5bb86bd1a11023e004800319c24c4c0c284611a6900260628d29043a086468d87c519e9000e0018d4f018a34a40a48009195e04340478c5f019a047c3b580130f1e06ea066c0c51a5215642af830506160c2467a8d35050207ba047c009195e043402580031a9e031469481490076311c2f485590bc6157c0768013023e0c14185830919ea1f147fa92d303de346c6848d53170619c412b80b30656194c7aa8ba505aa2ea422a829f052e40f2009c10d0096353c0628d29029200ec2ad855d0eca1dac3b79067082a2e0c20c8d4d082213c4099832b23d23422004c0031a9e0314694814900761a642ad8053019a041c3e4876b03b2002463d80490e921e2c0478cf506420c2c8ee811f198a042c00981d303ae083c62f825d1a3628ec889833b0f3245da107c55f0aba0104893408f8006353c0ec803b019a03146948149001231ec02487490eaa041c3b580530bd217cc2ac85e30abe157402187c51a36023c182811f021600340878035198a025c62f80ad04ae457c7f48d530ce234241608653053a28b2047c0c50f8a346c0248d29029200ec2ac855f1fea4b4c0f78d091aa6095c99140098006353c0ec81070ed6033402980c51a52052401d85590abe083c68d800919ea010c6818cc5021e047c18283091fea4b4c0f78d351a12354c12b8281231a317c3aa808e8013041c3b5820f1a36000c6a781d9019a014c0628d29029200ec18591dd023e331400480131a061d24020878b18be09740e9420f80a6031469481490f8a33d418591dd023e331408583451a0507660628d2901be03cc07380ed01e2346c63d8c5f19c22ddc04a8d0905620352083c0031a9e1e3c08381bb81e6039c0dd8d1b18f63424098c225024b0ac481f41078076000c6a780cd018a34a40a49067009a34240628d290ab2041c7fa8cf506162272083c6990ab63ef419040cd882a109420c85051aa1000e0628d29029200ec34c855b019a000c662810f020e0c14190811f0f8a1d943b5876d1a361d743d887cb024a31ec02480e520ce105419f86cf1f7a342493a829d195e304480f8d52824b03ec0018cc5021e03146948107060a1a6419080cd0ab648dc7de8d09065632bc092930719c104960018cc5021e03146948107060a033491b86990642156c7de8d09065632bc0268149023e1db43e5833f0d9e1d9c3c187c51a361dac01d80ef0362419c20a85191aa2055c281852a820f000c662810f018a34a4066814900761574092811f0ed61d9c3d88783020e33840988d1b01de06b40c6818f195e31ec24a91fb273603ec06b8d4d052a00a402782d7026a42ac833864d255e2772098c0c50f8a000c662810f1a520524092811f0eda1f2c3b5878f019a156c19f87992052354ca59866f0b3a2e02083c0c51a52041c5bb90291a11041e0838cf50006331408780c51a520524092811f0ed61d6468d813118be09740474131826206be23a93888263041c67a8003198a043c0628d290292049408f876d0f961dac3c780cd0ab6095c0ec8beb1a1228ec09891e91aa504c60628d290292164419f4107820a15642af8106811f023c07580ac824b000c66280c51a5203340a4803b0d161a5c34c86910ab2156c2af855d06160c2467a8d3500861f140f692d3004e07bc7fa82811a36021c6a982571a12317c075804d208e1d5c3a6920f203e353497690f8820f40b40f640038006019e0db8ce08007000c071833c8007031469480cd029215642af8067060a0c2c1848cf51a6a010c0f6802703de3fd4140807f04ae342462f8107015a022c046902518f6044c8918caf052a000a083c7570eb61ecc09840cd8ab2156c1068221043a354c68d866d08761712033c0c51a52052408381ad019a34f401d855b0abe157409287570f5e06bc67a806710be3424257829526f631ec0c98caf242647ec6a88d4d083643c4337825705cd019e0628699064233d469481491a36083c03393d718bd019e01d825d015a2a1447a800f00ce1d22107c5f30bc64ddc14641af818a15642af87c51a3606bc0f78ff504ae4b2468482d3052a0a748918c7a835f03143e28d29029200ec34c85590abe0c7c0d78339246e1f240858009001a0434833884b195e407c62f8d53015a095c8af41af86c6010c2f485f30ab63ef4684832b195e014c68182c1078104960628d2902921da40934107818a34a43c287870f62041c67a8131060a0492098c0c51a521f1468d821d0292) (ReplayFast.packedGroup 6 0x32f43b39228834f000c962808d034e1b4c5ff8549262a318c23d833911de4c4465e829f021f043c17042378d161bac2f485590bc6156c01d823719461f14369867108690fae0018345015a1a2c3758049131631941f58c8287bb0234001874900d61d9c40c83dd19463194914833919990d162f985590bc6156c2af820d068a087c110821b042a34546778d0103d6501444f4345841a156c2af8d330426081c68940ad815a02340748003258a12dc1a284cf26423292267c08d030632921a2c08d068a133c0c18c92899f02b434586eb15550d16056868b0dd60d1465186d317fd0d16056808d0d161bac0c18aaa815b023415c8003258a12dc2ad92e1262a0d146988221015a355c800850d0cca32d2056c221011a060c07480390ab2157c027920f0e921d5c3b3922b024e4de4006830519f64d840564345811a000c96292e1262a060c0748039057212dc02285491a5a1b4c1108345095e3554027874900d61d9c40c85e90be2481c28f8cb309e2014c68184a30a8112be04680030ab64004286866519650d16046818300064b1407480a90ab632f42578d551fee127c1a244af821e4d5221ac9f3086a2792023c0470ab212bc2c8859b112201aa257c0470ab2156c4f088930b4a01aa238c425096a425c28e44558ab2156c8b885c50d9e19347c04433831e4c5a217c0ef01d2315a1efc04f009a342a15cc14f029a34c214fc0f107bd08de01d803d191907666af8d251ab104962ac855b184630942ce8c20818719bc39b40b1841608da046c1b7011a000c6378125086e0a7c06192c50161030e372946e8163000c0468c6f1916335c0a48ce5007615642ae8125086e0fc4229858d0ab63354079821d057245c42e286e30e5a339c0ec842518a2030c2178cd125a60c148f48cd3009a1d243aa876701620034091442f8be61a642ac85e3039e0c2c190828d163e004c58e42b999ae33946458149045208bc6698cd125660ae42768ce68573013466a80f3191600ec289842503b2030c32d4125a58a33a4672842719160fac62880ed085e04940a4814b19ae0ae46734125824a33440988cd3037e0134674821b007a01143a48767086647f465c44338262334c07c8051013a340c65491a5065a07fc66e442f99ca0fac62880ed191633a4213812519a2086c01e8051008a1a2c2f485f30ab2178c2ad855f19aa41743389457051a2ce44898b3b086a10bc6818ca9027e0b5414a81050312336427687090dd60e9c18283410cb60814669442f98a23c84512441199ba33440988cd3037e042c04a80f519161a5c2f98699195204741968461245a336419183730eca1e2418687dd023e0e145b2412599d2049466b92c50d1613b467386eb0da61f142f485e320ba19c4609412599d24b1467285590abe08b495a81eb060a0c6c64584ed19ce052c09283eb88f623ba092c03b19b2095c21385f30bc6314414780ed03122a148c6812519a5030e2ac855f04ae457ca2b408d800602340db80c2867b35742418d5883770cac4ea40c38ab612047fb8ce309061042046c1bb000602340db8ce30ab2157421583f10ab640042868ca908f6114c628935d0eae528c645408d8376000c1f58411011a4b146ae841d0be20fcc2f480c3094617cc2ad833d1a8610bc81489791a1e0b1c1518b60885f350c6ae80c30bd217cc2ac85e30ab619c468f82c305422d7c5b0858f16c50cf665085f10bd2030c251855b0abe0cf442f897915150cf66ae8049018617a42f186711a3e4c6410f833d09da356c0a5810505c232cc20ac10b22390cf62768d2d1aba1a2c2ac855b1ab61bac3698c33086a30ba082c13f2739023621b808d01c2039420a833d081e315a046c5590aba10dc1f88453011a1d5c9ae842e811b0414046842fa58a1052082c1050ab2157421b83f108a6033c3af8755015e105419e86690ed2156421b855b0b8a446c1178c5918a64de462544158ab2157421b83f108f6318a082c437052a50740828d0f053a0a7c68f4105852a507421b833d081e041401c8c55053a315a207c5590ab6103a082c415020a0a54a0e804919fe10cc680821d085e438468844338ab63f0a20ac1050ed2012414e84150cda10cc7df8d148867084c21790e11a4110be20d937e882b156421b855b0b8a446c852822f1a2a33b49bc8c9088234b14672440f8cda42921fbc2210e990fb61c386fe87d706ec2f883f30bd2030c25284a314cd06ee00181bb036e32e41f683ea87eb181c352904a87db0cf467280e7009215642ae84ed08f6339c0ec8c8b07e23fac0a58ce9007605fc0408cd90182095c140827b19aa3bac82e903a87d73c8462843c180de06f21a2c0450d2e1a642ad8057200243cc286811c867b15642ae843308e1004e3528012867315642ae809708f61c7c9a5420f80a6044c10741bb80064b140db81ba853f15642ad8cf28377000c27681ba83af1b8c2e041bb99ca039c64580c3000617a42f886970ab2156c2ae8ce7029606ec24084a3085640041f884f10a1a14f49418ca9034a05bc628810d0312023466c836319ba42ec0cf8c9c8377339467381bb00061a2c34b85590ab63fdc671848303ae083c0898511195213dc6138c2903b233a442d8591185652bc37541d98d2e15642ae84372901075e2ad80031fee338c6738c8b0ab21574628818919b2075c98d83f108a6)) (q (ReplayFast.packedGroup 6 0x156c035408d8ab2156c978406b8cd2075a002c55b0abe0834103931e8007000c276800480cb1254268401382ae2dfa004c2b301a900160018005086e156c2ac8cf30006001421b92c50ab2156c004911b28ee51ba004c009011a000c96285590aba001421b83f108f62334229931b0b1a17a42f9855b00ca356c6518c651a623444690803b030608740268013024a10646ab8ff7093e320c160930880272a940098aac80cb000c9628005086e02342ac855d07e211ec229931b0be61a642f18065139a01ac22a822f0642023a035cc6303063282032c003258a00142c6808d0ab201940098aa500d602b2032c55d0ab2000c002843726364b140468aad00ca02b62a48d1e80d7023400192c50ab21574002843707e211ec46684530ab6230455288bd0a9234b4631821d024a106c28a8d55152a3fdc24f850d190232cc0c98a0a80cb023400192c50ab21574002843707e211ec46684532636156c46a88d1155a15246968c63043a049420d85151aaa2a6c7fb849f0a1a32046598193142500268f48005815a00140048d5f042a52bc6884009800a02b40358005001208540568003258a02340878d0f0a920192087d4af015901960328061041a15642af94af191e315453f92b503d60c1412b818303610026002806500c208340568003258a02342ac855f25c2329400492b503d60c1418d82571a7606140878c6703632a149a341a781f207fa087c0ad000a01ae00485590abe2f9ca57931e801352bc53f4005800a328c0468795015a00240238003258a356c07884b7021e3334035833918c901ae002808d00064b1425b87951946356c07880ad0012011c01d87490ece1994915841519690026004808d00064b140028d5b01e212dc2ac855b0aba3fdc215848107e2114c23d8795194612d463282b90306201445d874c8013001400192c5096e02342ad800918ca01ac800850d196a199498a406b815a002415c800518ca023400192c51ab603c425b80471aae01ac229812580064b140468795262a1d240c18755015e0034170406b811a000c9628d5b01e215642ae83f1010a1e5498a874900d6060c332810f0eaa1fd41708cb5197a003400a91bf015e13c425383fa8013023400192c5000a356c07880ad096e15642ae847b0f2a4c541f880810856011c08791f91979001600192c5011a0d1404680050a9202b400192c5096e08dc023814f0ab21574004803b0e9201ac3aa87670fea206409283f101020fac087851f197a1b3c0d391f918c5069e6aa818324561994093801519660c141ff834b12f1049600192c5011a1524229847b18c6060c9fa80ae801302340028003258a4c52002c0ad00064b1425b8237008e069c046814f0ab21574002845307e2002409282b9254a13c40d89277261906c6023814f0572426c9528085021e13c40d892fb0306318427b91bf189906c6627949525f5049600192c5096e02b411b855d0ab200142298009024a0fc40428081008e069c046814f066a17a42f8833911de02f42518029036200ec08792a5198e13c427b8137194d06c60a78559193e3224634848308661d843b188130e9a202c28e8521007a26ac25c84f50da2494a092c047011a053c00192c507d6328401d92a48013000c962808d053e23bc466400580064b14046834500064b1425b80ad034e08dc0028047011a053c09281b1057200243a4806b0eaa202c1ee8c9f258a12046508c890976120c3298c6922123242004c047011a053c15c806b1016206441380088363000c962847b1942327c24188ef18d1049600192c5096e02b40d38237000a011c046814f007601ac3a6880b1032209c3c281b1001211ec952909b07d61b3c25d864d0b2a0492004c08d029e000c962855b18c6318425d84830c9a194c6248c5701f208c4177813105da147400482570166315414a83f9214616a49b38c40836302340c181b087bb05e49a442b9807600e46254047a95e0f7a002c08d029e000c96280450ab20ae41ee83eb096a20144058769102614840238005193e00ec914806b198e01249728d0318f900163f1920f000a0ff42c889c887d713c4046814f00064b146aa804f09ee32cc0aa91bf19963284087c177021d0f7600192c5011a0d1606f829f119a02549a542b9829e147440887ed057203c4077829f1aaa347c200813129710ae628e881508e21fcc6aa423780064b1404685590ab615747fb842b200212041f884f108a611ec15c88cd046d0ae600185590aba10ac1f8847b258a02342a49315095e318a11bc14f0a3a11c440c8c63194200e40c188bb00d5069e046814f00064b142ac855b0aba357497080f1034e3fdc215900109020fc4278845308e1069e046814f00064b1497081a718ce357407884b71ab2013c01c87490ece02b49528ca509e207649158155021604da0d3cd59009e023400192c51aba03c4970814f096e329401d8236815b000c96284b7011a15642ae82b9068a02b40d38d5f1aba319c97080f108f632941f8803b085635640278237a54a1d240ec8767041e48a466741a780060d14056808d05724b1425b85590aba069c6988d2d18b2324c2a480f108f600ec1f8842b1a56013c952874909ee1d9c6559229041e33020d3c003258a08dc1a280ad0d161bac04682b9096e0fac00192c5011a069c6ad8ca318ca03c419c83dd0e92) (ReplayFast.packedGroup 6 0x1e402e86d510d6218c8608f7f0ace02444e7855b236a1b2c2e5895121960484485896703a2456c49f4091a0e207fa02ec58d0b2246d44e7403783fe011422186ad09de135434d852f1046223438983a912a204841f58966803b110c1a28609131215540ff86ef052a00dc1f0801d0a26145c28c851b057218cc25393a51116221c44687fb1002211481987431f4e4db42428489012242b42998fa502f203a41ed804f10d2136c3b0875f0e761d343aa823d00b90ae602282b8803b006c19c802107c211440ff834513120f741e58041003a0fec4d889ad079a22bc1fc8173015625840b283850e1236421fcc61507f24bbc34c870922190fee7c38f9b27490fe60ff83a9106e3e1c4b943e183fe0d144c486ad00ee011403d83e107521c4c4448887106a40cc85684d507fa16342c884ef07f214aa1f0c3e107f627440ff43fb83fe0d144c486ad0e2622244438835206642b485a84d507fa16342c883fb13010ff63508045286e1b521fdc1ff236a258c090894c87c30f840ff834513121a843568077008a01ec4448887106a40cc85684d509de144c29586d50b1a16441fcd1b513010f861f081ff068a262435086ad00ee011403d907113020fac34d82f909de144c29591b50b1a1b5443590c10c1624da1f5c24d003a006c0b6837a87c307fc1a2898907ba261486588fc87bb1824314859d095a491ca3443cd935a432c48243cb8df60ce429d434b8cfa401a1a2c1ff0e1a25fc5f182b30e5d0ce60ff870d23e50bbe2ca89de85a714e44fd80431f2a279c4d78607206e270a15cd0e313490ace0218045053f184c2bb41ff83fe264a11bc5fd0c0e1804a1489e283ff237c00e801b02da07fc11b83a9077e229c4ae894707120bdc3a78976846f25ec0ff8043008a0a7c4538237035213bc28986e30a9e15d441587bb12fd0a7e4bd81ff053e01dc03d852b00ea06d437d8041008614ec2298f95056606a415c89c3136a145c7288da902fa3b3a15cc01d00ee04dc02081a921f61f34010807b02c63b1c767819f0a8243742408d6f1d9613dc15b42b38082011446588b7117e22cc34f860724fa49ec457859d235e232214fc04509ba13bc03a801b0a7a035c03b897b036a010400e90ab114e25dc0d490dd02c643ec0cf8ec6846f229c0ff801d0036135434d897702da058c8e5853112ba208c1c4887f0f4a23f4865925b130907fe4bd807700ea06d4020801d003601ec4c688a7035214e44bb816d12e2058c3e68d8d08b202ac76688fd2196134a0fed0770bba30220fdceed061a3c320ebcec71c163a520dfc5310a66135c221899883630e6477c415b9af639240bc8e3882630534735412f8c0e183c487411f80aa01442fc85ed058d043e21583cc819b0a7416940c796ba02561da8b4680c706340a0878080c309b48a5405f861639d200cc009003206dc654405988ea14ea00cc01901be000c1ec869721c213ba00cc06300121a5c34c805f003233940738c6f023a025200cc00900be32e4088801913ee018a00cc0091972018c2ac855f012a31bc072809319aa2f9c0878cd1205206c4001800919c60f2c674805900c200fc669885b037e006439c87f50f2e4bac06381fa80bf002402f8ce526ee018a02fc0630012017c03080df0ab2157c07380f318de335404a8be703fe104204ac0410abe1574066406380c6023e863800280c7018c04780ed0012339407592891a3d023e06f90e10872018c07580e10012037c6378cd5092a19bc268406380123144031800307b21a5c0ad84ee80c7002462880df0369002600480e9012a313403188cd01c63124047813118aa043c633812f18c215ec8838c4f031a047c00183cb00a2037c34c855b1896075c27b8c650872423c3e28c590642314c185832b16cd075e3bc8860812b03a4004808f119a043c63380e3189204c462a812f18c215ec08f80511a06025208fc0030ab2156c02181d713bd025600480e9011e038c624813118aa23340878c67025e31842bd85f30d32156c627811f18b60de45d983550129075e2b18c52823f0024074808f01c631240988c55119a043c633812f18c215ec00185590ab6501462985631809025662e82b32735002604780f101be17cc34c85590abe2f9c0eb829f0b4633e404a81311a6e343c08f81fd19960de400483231942350c186835503222b4a0fec55f0ab22f9c67c8ca10fba095c9be411f81e2075c2af808f0ab22f9c67c829f0262343c0df805100820254812810b0b46017c06f87890f1e1dac08f8cb303fa00246a1411f9a6e083c9368ca1061a047a0fec06101be0cb491641d7811e40a407192cf03ae06c463e8003011e043c642855f0ab22f9c638856300c60184639857b03fa08dc2d4883f0cde1e2c9e78257270908de2af855917ce1a64367866f10823cba0fecc83190a1a2c2ac855b0dd631dc3698c4283af038c96781b118fa000c047810f190a157c2ac8be718e2158c02080df0ab610e40eb8c6b205231cc2bd89e1211e31dc1958ba283af10e400180e3259e06c463e83cb011e043c642855f0ab22f9c63885630082018c06f805302ae423c0448c77044a31cc2bd81d70fd20f820ebc1bf00c601843ce87910fca07f469c83370b5106c62478124825f1244092c55b0aba4882087c43b081d02b63cd812e811f03bc0788565085e4b3c68f406b8ab2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cea159c3eb046e18d413381ff07322574a368946846f008411b898d0c2a0acc20788fc85670fac11b8021056626340ff893713120bd435691eb0702229a159c02107b908de01082371319099e010898c846f08dc47e872d07360df44ae893707d60bd48f586ad131108de1be83eb0c6a0e741cc88f904824e6447b41ff8e5a2de202fc30700bd0246021804525e9017600e80750082010c03c862504920bb414640218122017443a8f7f004208dc803409180ba21d47bf802128ce41444a6805d10ea3dfc010804513b251a44ab405d80ba00843008629008649348a987030d4e0df4048888b108607fc7ca8941117e3be4928896883ff007402180451246266c49c857522c61634a318902812300849268673200d0176010864d0df61c343978091004218a40ff9467003a01144ec805c83ff12b4300801d00860114445888710861d0432a865907b61c0c2c682c906fa15d49fc892d0596243a048c0210c0201140ff8bff13b222e404888870e8244bc8a98703127e272c1c891631215024604889b683ff007449580210d3e493443a8f7f20a22542048d46700410176493905112990086048805d18261a7c356801d125e18d401091432209017600e8091125e18d4010804513b226ec02e89c081230acc0ff809100420074133891711e224b40e8801d11e2245c37d8041008622641d3926e84cf02440ff8267121e23cc15c90d110ea3dfc82888f684cf07fc13383fd1f2621d47bf905112a5099e03b807500f201ec2df823b0c6a0084377807700ea01e403d90d1207a21f486082670156115c7c4889a84cf434443a8f7f20a221f43d080210476183413381d1126907fe048801d05660f8420081ff11e11006048802105660f8430686350822243c4b4823b070e1002208c09105660f8447e86a520e610441c888a288231a9483990d110ea3dfc828894487c3010c7d1837d003a25fc48f90d110ea3dfc82889468123010c04883e1072e3e8a1f0c09107c2257402291630042183400e897f21ae247a1f0c043008a0df4a28832516f21a6c65f40918042183404883eb07c24e8c49b43e18c320f841be840fa65209244ae43e187c20fac31a80910042183489d86ad0d6e1ae44a68957008a27621f0c6a50d4e0ff211bc01d008a1ab435b893113b2249a048c01d07f6247a010c237012225c40208045235e0084159897f0c0e0f841fdc3b9128d0f8600e841a8043008430382d3856625fa010c041008a46bc010893b206e24f2010c6a7004245541fd4021808201148d786ad0d6e1ad416989d9004201ec20689b9079718e49434091846e02440218045133a250c4888f950c4a278c30383e107961ab435b8c1313b226ea1f0c01d125e0ee44aa43cb8d4e00744978635274644ec4b5837d04924ca211bc091046e25c4021804507c215dc020841107964fe49fd943287970df41cb83cb0ba2173430389692732254a1e5c041008a46bc00e83cb081e090420d4411808201148d7812f218508de048801d00ea01e44ce891105da010c7ca89e30d4a08dc00e892f00820a247e5837d21a625aa048c091130a183c02184111f460df44b8801d008201148d784150837249481b8928882b011431a927f05a6276438188751efe4144811894c8823183c02080450822257c8d783ca8823183c1c3823f081f499c1f544018766220a0ffc92d1236246435281fe87ff0e1c44143cb92c240dc4b24091930a24dc00e891f12e2010402291af1f2621d47bf90510796276404842d3808201144cf91af05a50f2e1c6860f003a0f2c4cf945f12450f2e7c988751efe010402291af07960b4a1fec2b312810fee00e8041008a475480989230c6646bc49243f98766219a1f5c01d123d0f8630b861912050f363d4924c847b222c42193f283ff1ae42eb41bf8086011430e8576803b06fc00e823d0799007600e804513b207fc0218953129a3e542b7894912aa18a402e894e879b06fc1e6897f003a01142b78984879b0f841e6897e87c307fc35c898d07c23e2c80a43e18c0a07fc4438f8d0e8248147c9893712ba496477c43cd83fe18a400e804513b2010c7ca85770c3e241c481805d121104160258104837f0f340df81ff008a00744ec894d22a6256429c8949129e110c89886290e5a25520dfc97b07c2221c44690330e86454c1f5801d0a7201144ec8977037e22b485a88b2837f011400e89d9037e057c020816307f213bc289854f02f21c243f043f989aa42b447243eb938a011400e89d9137a40cc26b853111a6058c47543e183fe1ae400e870f200e18cc020804512e626148d7897107b60f76396898c87b71a9488243cd83fe0f6c35c88751efe0f841ee83cc87c307fc888907111d10f7631f8045003a2764020802100f64a1c20691af0e5a14ea1edc01d008a276443a8f7f20be07fc020894d2202252ca338955235e252485a894e879b401c4c243cba74a252a1a2c07700f20d3219cc6130ae50ae61c78896847b2f8c4bf409192e644044ba405d888644c200ec01d067225c200ec01d12ed00de0e887d0803b0d1430489890d4207fc356855506721bbc00d80210886007401b851300ba11444d48d2f0c664e9481c89d7111622244ed863f0c2a211441a86f504721b542fd85910ab6273a02ec07700f60d144c4801d006e14ac26e85130c121a840ff86ad0ac2) (ReplayFast.packedGroup 6 0x1416a46938289ef1a141ae44f58c3e09241cb93ed03ce3e5c9f144f384220cac18492368037006c84844e380362ba226dc01b234d102600d8408899f006c9da44cd80364dba25dc01b26e512de00d908e896b006c8a644af80364712248c01b21e9121e00d871a8907006c87b447180363f1222cc01b21f10f5600d83d488af006c8274455803640c2175c01b05d5114600d9024889f006c7d94035803600d2044c01b011110de0a187c705b110d6147824b049205aa219c63b284510be37b9452885743fc298441b858a1f6220ac6970d1a1a4ca3543f38c320fca031c11100c5104617c877e881f1a9c42744018c324f021b1c5f706c50ff637c883a812b0ef404a43ed8c1e0fb2020c44f00810fee2719470849f137412743f38c7e41ba1f5c6ed22650f7610b911887b71bc48cf43638bce44aa1a7c6ef24d10d1630b94a0803b00fc99c401180aa2aea003c45900161d5c057800700220072177c27726f90ba65808aeb070e2b1a0dec1bd07220e3c58c42d38e823e3417a924b0ba20d5a15cc6c525010ace1c48872854b059c5f4907685471b2ca0942998bc217942514297832e067c74d40cd8422443c066424f80ae014c29186c50a2108e621b83ef0b8d08de1888afe840b128424d85fa83ff0e941d38367064103de07b8fbe837f055409a81390a1e045a0decb17146105d601c80e10e7d04be37c82f925090366040807f0b91031621c80c4814f00ec01c8d7080f712b485a905f1052522203cc01b0d2a421c8304077805a05d203ac625049602dc146404596222b8c1d78aec80870bf41914041849e034c0534021895a12a45df401f865233aa00ec03f08b2107c896401b81b2006c00e891f12ba010c1a280410042007400f8079040601141028993123e251c17b83ab00ea0cd43e089810dca162203ac045003a247c00d8043928e0fec0208043064a0df485085d2808b03644ae404181b2006c00e80750082007c021804500f201dc48d89690aee06fc2ba91630c26080c4a2895f11f20ba44b582cb00f625b42d788a3176602ac0fb8db280f7036400e80771236011400d896922c623e402185770c2625ac165862d0aea16341fd869f204101de00d804500ee458c4bf40778086011403b857712fd01de47e812f07f60e1c11c83fb070e0fac00e801f00f2080c14b885300ee01ec1d585d32102220437f869f046e279a03dc9530c26255203bc02100ee01d403c807b0c9a18b41658657037a16344f589e70b1207fa14bc3fb1f1a1d042e986ff0d3e255a11cc0d9008601144bf85750c2616bc1528984825f0fec02180450bfa15dc0974237808601142ba858d0aee184c1fd86790d3e162c60987d30b5e20f44aa90d513e1036606c801b00863e8c00e82f9222e0e5c48f88fd059608161ee898481b3006c03a807700863e8c0d9801d072e513448f88a7128e237c4bd83b703523c141b182b2812338141518ef680bb36346c381931ac5006e11c801d003e01e41698237003603642c6805d13f2268404889e90b1e0ae44fa405d803625c402e88fd003a247c49b80d90b1a02441ed87a312fd0366169898507d6006c49b82390c5a26344b886a70c02017447e838d05962cd202ec01d00ea01e416982ed04720174177401b869e25cc1f583db07f6180c49b86ed0d4e1bf425486030c6e110403a807b05a60d3c22984cd046e006c00e80d9003e01e443e88751002210c32c86550b1a0a642438c7f07e6211c8668297040a386a14cc4a90c06007400f807905320a7442382031a190f862fc847e869f00841a7899287b70b4c4c2434f8a7a24dc1fd86a70dda0b4c4c2897512ee251c26b82f30d7e51d219cc197033e3a3a177c3a327f10b4e49b8021132601e403b83dd069e0fec169898905de16342b083fd12ba19ac33183db0082010c7fe42ef867225fc200801d003e01e417783e113010bbe00e891f003e01e42bc820505dd100600e891f003e01e4363820513020bbe4a3833705dd0ff6303801d123e4e8c00e891f0762237a19cc043008a0ce21fdc23913190f8610190c487bb0084395899287b723f43f5854c85df07dc79a42398e1208dc5f1801d00ea010402180790e4e1ca45bc82ed051201e403d85cb003a247c4bf893711fa26244c2859d04710a9600e891f11fa0b2c15242b984061622152c01d123e26044ae894704820a920ffc1ff05dd0ace0208ed484cf1aa45ab405f80be3db41868e6c8473007403a804300f2095c16581d105d23cfa11bc021132507fe2ce859113e106c637885de80430fac1fd83eb0042099c4c2801d00ea01e417686350e1a010402181ff11fa0b2c11b81b112ba251c1e1946d1b7a3cf211bcbe312fe007403a807905da010c49b81d1046e3cec1c588a6846f0df415c41ff87d60084133801d00ea01e417686350082010c31193f920560a341be895d04724e644a341bd80860114a1485750bfa4efa010c021131a0acc11b80770082010c03c81bd06fa096c12f81ff0e5a35cc49b834f061236b20decbe312fe08dc1ed893703a21c2402180411b5e395c03b8075114e06f40c18eee87b71c240ff42b3846e0acc1be826717c607fc39683db04ae007403b804300f251344bf834f03a23ce41848e5487b70acc1be826703fe24da159c021131a0acc11b82b997c6095c00e8043289a24dc4bf81d10e12)) (q (ReplayFast.packedGroup 6 0x1eae0a387aa867f052491a833e8fa7393c71f81911cf11f3e2548bda8f9b039470847c788323dea3e0c1931d111eb602a87ac8ccb01246f5425d84ba19923d8cdab01d61ec23ddc0e501d635923d9c6e70e6d1ec677a8e9f1b56085c12e91d102091eb625d803503820c8a3d5c14b027e3a723d4c141029e38c23d2c193032e38ba3d1c193032e3aea3cec6f705251e6e59682cb16a11e6603881ea85270a4c09b4797832a375a3cac29b0542374a3c8c10109a51e3e37585290a4604da3c5c50d02751e262158b5c8f0f394c0828e9e82af055c29547858652330a3c1ccb919ae322c18f8cd9061205fc51847818dee150a3bfc5e30be211fa109c64b079106b60d68213043e08447ac4213835a3d3410a8f60835b084c110821d1ea1032e0d690a90195105628484148b4711cc2d1477982fe502c1aa876d0fbe0e4a1dcc77915c20ee45664779877a2d0a3b7c15b030e1f823b2cc13095a12ac60f46b3a3521ee233ece091d8a06647494677958a28c2304c17f030235c20adce4d02b517fe7428ec7032637ea2cdc59b033a06440cd8dde8b37075c0c7818d1bd1003614e800c8afb2964500816714d515a656a8b73035228c22b3cd991ae236246ce8d97027e0cac109830b17d912ce1eb84ba800f107c003445d94ca0ade53490b514d507960f28a730e521d9452141e58e5a29ca095c76f14e6290c2cd8889101a222c3bc856b0d2a1a3c34c869b0632073c3ab82fb0cfa07948af8fe903d61bac1068a1d108620f486086290de61a3c11f860514de4954095844514d504ae53688a50a261ae43148a67265a29c42c7857d27e6497c2b38569056e12cc33b9339025613e20f2c59b0ef2221c7c6888b0ad61d5c17d81e50a72186c42187fb143a18a4302939714da2994256925f0cb2163412f845d270d166e3bc875723b6290a2b5c7790ede1d642b58a510b36221c5f0459b8ede15ac52881e7149a17fc3ac81cf0ef21dfc52586950d1e1a6434d83191066166c33986b50d6e159c5278a470b1a46d43758a450a2612ac359459b9066079c2b58a4d0ede29443bc8759202a222c421859a8ad71d5c0e7876f0ef2079c3bf878115623ea4443856b0a722a0a2b5c609206620cc54f90b5215a2a6433b856b13b11e063bc875703ce476c44590c1108629bc2cdc53914ca17fc3bc86290eb2073c3b7877f0d9e1a5434786990d360c643c08a9d088644c4549859b13b21bac1ec858d0ad11e06347925f095a163437585130d651dfe38687348ef3290c33e87718e4e29e233eca750ede073c3ab87590a7228043b881e714e61d6c33e8a6514de20842ce94968ee31d6c33e8a6b143a2094840868c8edf1dbc521445d87b211723b7c7290e5a1d963ab831114e91d8e1f280348c6f183c11d86ed088a18dc3b18845104221f484c867723351d8e34086751ffd1d7e3d4919a8eb729cc53a8a6d14d229ac03d8a648eb31d5c3ac8a0087b7135c1ed4759875a290a3abc2f914b10a9622182a48ea7180c42187fb08b61f3c32a468588aa406a33eca6b02ce1d4c53c83b50a6214cc33e86850bba17543eb88788ea7059c29e8533088a299a3a7c559295101e634c807887ff08fc1ff473b9f5e3dfc17b83af0fa91ce6307926a8037014400d471f8286043418481228e3709c40e1c1c303d105460a5814f02a2391a38ac5f10bd2128a00bc7530fda005a387cdf51d82064c74046ff9c763b1c0c18d92840f072410346fd82fa05e472546fb81f20222374c6d514122c3457646d58daa296c0b18bc08dab05840b38a9c80630f64931800300611b4e414854e8da33e3c5f044f789ee221c83846bd91162f822bbc7fb20661d0c2bb46b39f562f82305c1c503dd16ce2d98da11e32062472545b38c1606142d946a9895a129c54646a1955229f42548a888d1b0bdc11f88788cc70ee45154045808a0ed4331466d84c219962b18b2e804300845de84ab177506c61c281b08cc72e841d68bc48cb7196c59e83bd15a1196e1dc83bb1591195e7878ef10616392a0d8c23f0c2206c227bcf8d206605949c685310bba13da319d0d51445187e2e786770a5d1836353838317ad182e6e18e6e8bdb0ed40b387f68aef110c30184ad0aee14ca2efc2fb03d5175e2a888770e0517162c7860a8b7f110c25685bd82c606a440d85328b67392c0c38d7c8b5f390c0c38d748b5739bc73383271cc116a619b86b30db116960c48d9c86931814378823b0c5a0b2c32c88532066521c1a445a3810a45b211ac22f046a0c822cdc52317fd164e12294a68b174c949ac458186f248e434c830109b515de2a8817928210b4e1c182d28aeb14f45a6442ba00a2f1c5a040ad8ce619f4215400f8ade1c4c38a88232375003610885b30ec2032c006800f015915ce1d991d486bf0bdc0b2835e8adf15d42b9888d17c21cb42b74575911a47244268b968ae722348e4857310fe1c4c38a884d0ce6173437e8baa8ae722345f0887f0aea15dc2c0905b0e261c5433985cd0dfa15cc5d44581911a470a2bbc88d109915d6446884d111a1c54446887f0b9a15d460a87128aeb22348248ba68ae72e7483e8b9a8adf21345ca45658b023ef22b0c54b105a19522a6c2cb27bd149637893688a4311241eb451f85d60f5a28dc61d0df217ec80d825307ce00d228cc039007a00fc01d8d7308f6396228ac5b72325) (ReplayFast.packedGroup 6 0x22f2032c7270a4e1bdc273871900ea225c34e828909da19342ce929f247a0714442871d0e42095c426875d004e01fc870853b0c4a406c23f921b21721b74209921704960f5c24a8035267a075c08580650ad24364924887d107a22ea032c13f03ae206c01c864d1e4e06ec86e815b27b6182403280cd1d7d09ae0018c9f1926053400e410d827e20b4794801f0bfe3c24779886b1e260f7477e401f827e20a4427804b021a419c3b587750246007c32b40758e12193403a85270e6d01d638e87210e1213b437b864d0a8206dc29d8453088e189423f848f097e01d413a826b002212dc39b87850bf614a434c80030eda0c8453f9175027e006400e8ce3193e33dc695830b0ad101d62a087090a76111c27384ed0c4a11fc24783d7097e12540db871d0e321c8432688a7072e1cdc3d9816f0a5201d434c826f0642078c455808880eb1bdc99e88c100e9229e2a087090a7613b4390871d036e111c312847f091e114c32687850f66232c1d1929f041a0924821828d0d32000c42693ab242604fc00c801d19c634fc6ac8cb11a160cb40ca88a691933c9c66b82e1191509be79088c918a101d634e826f00ea12ea465c3a308e2406a464d495189605dc627484b95aa0e04575423384661bea2cfc30d1461165e53a9301146113ce2cf8597155d06ee42581bb14ba29c42c78e531e2e3bfc2798e9e837739247498f0d03763bea460c1d711c522fe9638714917b075c47184ba91772bec57c8acb27422b7a45cc29b0542380a45bc381071e2eda451c321114522ce2b490d9061a0e3c32984b0915f075c50048ad829a3fe2453cae70b1e2b92451d3ab0745227e2f185f30521226e6d381811d992266136827f0bf5225e2f185f3051d224e73881771dcd224678186531e3522162f2917c8bc31784a3048839e3e394c0c48daa8fc702cc39b42838c9a0a0a09fc7e3027d1b7637b93f68d43193435086a9095629ea141d2d9157d09be13782828db74734906852a8ce71b6c33986dc90170ed485e45aba7d6080a258cf3b1ebe0c2c732405f80be202c72e42cf971612b45c841058f360b3c32984b102090cfe19f8403a166100a19fcf370b560cfc43cceaf1ed20cb47a94285850a4d6a082c05f1cba0414752451f8a3e00d241dd2f30322325a2cec6e310750c1e2ce8f3083f707ec7208e47060e3922186c879061a39c41858f4890d721ac72742e182920b8243cc30d06120c1c72d487380be3d2a435cf1306163bca186cf431cd20c347b5404d809e01340248e18907710f48324039807600fc01c8d7e8ebb4d34901883a81d303a43ae4869832a064c7134665809e199220dc41b0a7a1322433c419083e3af209fc13f1c56050c723483f907e06440c68eac907f3b6c0ca8e808b3b167464a8c068f0f1d74794878710590826106820903591fa67888f0d1e2e3bb43368d9c8f63210441f40e981de03a23aec0e901e603ac6d345a78fd23ccc41687b10ca6369c7898e9b01d61d742d381048f633bd478b8f0b1ca60c2c3d8486395960b2c563485fa5d2515c597485b80060a2462b8d171a4619b467647e99e6620b478487e91b35215e25584ad17911de670987791d3d205622384a28ef3067c7924765841a3eec0d645ff8bfe3dbc75c832b1eb917fe2ff8eb3064e3aa22ffc329065a3d5a0ebc5ff03ad114608e845086ab3a6c78981430ef1008632685c10eca008478f8ed106aa3c923bccf131d9a3c6c7278f23102a1de22cec59d181d0b460cd8ec4859f0b441678b14909f3a3c3298e9e909b4a6c94f8ff490973c047478ef703763912413c8271059206e025881a904f3ca479987878f0e209a3f0c7f315ed0a5e6f682971d71166e07787e083af075c2cd8df1033e39fa416c82d1c9d211e3e687e08fc7051c3f148459bda194c6f747cd81e61f32420c21f042e087441b8f4480cb037c07780f301ca03ac6b280651b4d20fe41b88328fd3129407687e88c17182c0f7883b8abe1a7241bc20d254206b2419c21904423cfa416ce450ca6394a3c3c4a50f0e194c3f448299e02194c78b433f84320cfa3aecf331c9e3bcc19fc30b067d00f601e856308464af20bac1750eba47ba413cf29020a3a6a40dc04d00923782408c21904423bd2115cfe5045651549a647ef80961fba3b6c055044a022219dc8091d420c347574127827e00ec093876d0ece1f2c19d80ed10210cee6c48d9d0676366240cc4a51e52109c20c93331e5907ee0fd881586120c2c7774811820a1e1c8c68e8c90173d141848f4a90130c241858ea28feb388c0ca8de48fbb1f746f181950e42387a3f7c0491bbd1fb601d8a808263054409847a58a92360a3b2c64d0eca1e945ff413f8292051c09f8e908df7014437d47858dc61cda2ffc59b0bfe065c0ca8ddc8223392c7198e471c5604443c2433b86560cea3edc22b04620c92074c7db01d203c46df47db9b3603b478440e18fb638140708d9a8fd71fac3f787ec8fe712b42558b048fcb1f9470847ef81da039c6b247ed9b4e038470847eb81d203c40718d6c802f107400b47e99e123c2c747842702091f9614b8f228fc705340a08e2c8fc320244038e208f4b165461d47658eca167460e47978f4a1e5c6e747df845608c419047dd8672064c75647db81d2038c6b444b380a242fc24f84b28fab24841658900899f1bdc32080a3099d))) (q (q (ReplayFast.packedGroup 6 0x2c680780b081d30c148ad80030032007464f8c611ab2338c917818309e500e602f854102de1c6439086470dee00e4384870701d205b408c92090be60dca074c09d117e028a01cc05f0a824e9c0b781b7248a057c38c87210c8e120400886f70c9a1e143d98109117e03a4904937d05ce05b48fb8295058e022c05182250bfa139c276853b0d3a456ca06934d05e20d9c086803921b21e5c2b481bd067606540c98e24807300e43f5813f0fde1de43f48f2907ee20443b08749019e1d9c6e88e090e3e377a086c1b7021a07ec86c81bd0e0621d4093905f140e4b34502412795e62bd457c8adf015a135c2aa83ea821b2b6c56c8add15ae2b442aa86a522a61bc44d94109a3ae126c24b92090bc6000c1ec810588fe14ea074c64d0a821cdc294852700be05bc92287190f661e1486d93a7205e06dc390864700221bdc45f900f241205b422b80970146128c08485fd09c64d7c106822303fe3e8c07483e1004243f43cd8653116606f42eb40e9836e167c2d38a010ad204143ee40d39e463a6c0cd8ecc81333c140cd8ec080bf1504008864d00be129424784950872487c04c873701a314e420d409989da139c0db87190e421bdc28986e30dce1c9c18390cd0a76056ca06809903ae42ac99e83d7022a1e0c305883b146102665098a09141a282c30086270b1e158202fc1b70022193402f8737058a49c429c80c107c5017e2a081b70e321c8400886f70c9a1b3c37185270a521b9c393830701324fac27384ed0a76440c02f80d1092e1bec42882b102b608343ed8ab5021903460db864701d245d40ad88ae80bf4fac2a081b70e321c8432380110dee1934093805101a6125c068815b0efe0e8404491750d3a4f1c10687870966017a093d3eb036e1c8400882bd22ea3fa40eb832505d20f74115805e821b167c33b810d0ad20cfc521410d83f620640938e4881d34a640fa934080bf167c02f856881331bdc38c87210dce1c9c37183070c8e139c276853b2206026499e877f266222fa04cc0990c9a0b9c0db81d72662056c0748403104d026632682e7036e1bdc500815b04ea48ec34e809903963f0412a807f01be456c2d581eb035a1fc408690d9116615a40de887288071934173830b107d0f8620183e11aee061c73244039e06366c0c48e44801b050c00643e1830606146dd43a18bce0f8202fc3a10806194c02f4403880612c20eac2f903a9081e7de82070641101e0b7815a87ef3ca43f783f70fd10086010888287c7056c3ad435586aa0c7a1eec8911e3d0f6e22a87630a3d0f5e18f82fd0f1d07d604c81f486ab177c192433d8be6302a185ca1d059628aa159c46305650c1e1d283070be6506a183c3a5074e0be48ab941b22b613a445185e7096a3e843cc42db8dee4f4a149c6990d2e114213ac69924da1e0a134c4bb063d06ee18f83250d320a12006c32b0019021e0258664803f1ec44208f3904363d82008c01f0c9a06ec00f864d0fc6004400f82c5017a026c12586f70c9a1c742fd86230e6d019619e8c84803f021c39386df00221bdc390871d003e14ec312846d00ca1a648ae816e80cb3f849fb401f8e42021c39386e70022478403280b921c2007c2ad86990f060c7c9368a3114ee29645348a6b14e21d3c35382f50d760f6a00fc01100ca02e4870846d010e1c848f0871d0dc613b439385290dce19342738c3f04ae1bdc91d921b04e209b499885410526128c0eb84e3041a007c500822b864a15a406288b310e5007e0eb87f1105a3ca41aa8847003d021e39385290dce149c371864d09ce004461f84ed05021fc4139827b0dee1934390871d010e156c34c92c70f26228c90981b7027e41740e9845301721d940e4c01925ca000c833801d04d61f2469f8cf71a5632c41858f2a810f48ec0e940118c9a021c0dd875b010e193400881bb8a721cda008c1bb002244e4043921902b61b1c2ad86f72412190429d87070371071672781891b4d056e3b7815b0c1250c471941bb810e04ae32692708223363c0c18e368017107c005408789ce00447e891390dc614a42c481c9010e1db411282db0405021e04380110dc6162439386410ab61bdc442828900d2486c29d40cd9402031657583891601021e27380111fa21b8c2c490cd0e4e19049ab913909da1bdc326853b0ab618947f3858508fe3f8412583a30976101c90b859280eb2bac0d48bb0804336146e481831ce9006e0c281871b01004632680110dc6489a008c01b25121c7438c872100ea13b427386f70c9a008429c87370f661b3c2938529010e0c9418f87c504f209a40ee82fd00221152043c62504ae1bdc32683e304564fec80d847f24364a3436e92a705da1db424a820d267a075c043876f1401021e0fd8567022228c40c4815a804313b494f801b25121c7438c872100ea139c37b864d018a021c8a780650e6e1b6c0598707048a3e6408f869d0dba0a44266856b02b61dbc30480211d99021e38e871909da139c37b864d04564fec03287371f321b6a032c7270a75006e38e871900ea13b427386f70c9a225c44282890d3a167494f801b058a1cdc87087070a723f8436e841b00ca1d74095815b0ede4f6c30483070ca63b42032c0872449006e37b84e70e3201d444b869d051213b4442871d0e4214a43938065229e078c3ce853b0c4a11fc14786dd0826427400d824b07ae) (ReplayFast.packedGroup 6 0x3df42118f748423084472f44298f763b020a8c7b10d5105262128428826304c40a88f15029205347284429883e109c7bc4421884210a47bb47b38f663c723e8cf191dc605dc73747a596e60e045d8414b8f4a39240a58f1c8f9b109420f8f728f4b053c0a38e728d53224c78d41c5838a1f320c3c1871b0507160c281870f49006e354801b03891f3e29f8cd8821f043c28845a58b4a391a3e6c5490f651f2671b817b1c8d1f067128eb7001a3d6a3c7c2a11c2d1aa673886a90f1d1eee0bf8e4482f305e444d817b030e36520bccdc51dce05e43c7479981661e620f4c22f03d11ed6092868c8f6739cc0c18dc68f631ec40bd81851c7d1ec6766817f1c9d1aa60c18dc483eb1aa40fa47a997a60cdc5c545618ac22f7a3cfcedd1cce05dc786479d9baa05dc6fc479ba52a1ed23ccc2490c46178444285fa8f2b4a5c70e406181fe018491d42e988d213ba0f8c1f1045e1874174479387460e9c9d591570d320c04342478f8e123c6a3c4c63f28950f0603683c08da738543694787810202f23c2c15f255112ce16584b28b531a8c2d445fd958a17f45b54783a7722fd23bfc8b716d60e245be45779116221c2bb888c8eeb3b2443790068edf3edc1ae476d9b824e44786476b96e22e3c19b8bf68e231a9c5bd46838c1e400a132c23f04ca1e7c82f8faf1f690f3622181b1070a0f32340c385165519ee1658b4c876709041d98710879b19d41e645b5840216d49ee42f585ea1dac8c443cd8d0219ec34183cc8e771cec9c5921c8ed721d482f887b0dda135c9ff47658a722f3a32ac5d12215176e30e85da8a6b20c432a43cd879a14d22edc3ef27890f3637985da82fb1a7c1e69468822304440be4763a2961d6e91d80c0821314e4084474f849a51fa38fc4650b111afe35f82f710b91c3e9368cd88dff1e6c5fe46fd8e12056a37dcbb1070a2cb236fc39b23c11b6e840888124b51b4637f86fd1b4205dc6be41dd87460e9417d81dd064105f67238d9d02fa3b0a363c58f03060f8a226c69b0ced0036072800c83eb07d45fe41ad889a06b47a282171ec11aee20d87ab1ca11aa60fa8bd0835b087c0d6468d80060f643bf4677896a0dea32bc69929160c8a186c1fb0a920c32320c08500fa1342069c64101a5129e3f984a686d7195c70340cfa4720dac129811d0069019e049819d00cd00060ba80cf00023692332c5e70bde19c232bcec3033a3c3a320c6410322063475c46419dd206547444627831e06346f34045808a2f1457683bb1711119e14280f182024e248a5846680c703c403145938d42164a181c3030d3918265158db50c11187e5318b6d07122e1211ec23d17c1182650a83b714ad181e2ff8a5e89c7183c27145ff8d3e46f22fecac516362c62279cbe9235502c60588afc898f0d0c279438b837a29dc599838b16f90c1e263830716460e445db44c794b228741c38a76898b131c26280888bbf02148fa45d7848e00d22e1d1cd222916ae6008bb107062dca2d3ca0b1422164450645898cbe16222cfc003007a007467b433d8be6178c2ad855f04163ef499b833c8b3b14ec27691ae8b372ed40b28bf48b0f02dc1ed45838b06161a11bcadf046e2baa2c3cff50b0e3ef2090ca5914ea048452145938d522a0a1f1c3e305360a846b343e387c635aa14ec29d05360a846f9429d9bf60a7476b458f8f2a398c14e8dd68b13199c2fd4585887a10e433844cb8872132a2b5c0030846105c6ac45678b221f42153c6ad0d46444419b82a68ac32e3419b8b6e8a9b0094011805100a605b413782551129149e381861f0e01147e30b944689e70d0404444e9a06a3e7c38044e38c0e2cba253cb07094e2c2a156d0ed05590aae15582b50bf512de2e19479239912ce300936b24b510ae21594990f1112c607d87d88397072c01a42218442383c74c81991d9508861108dfd03263a1a110c18f031a37aa095c523025506b610d8221035a3fd479c44a982264762076ca11142a27fc09089fc800f03b400343f380560fca098c1470261126e1d6916a890f0eb434644638c0a1532228c60110050cf62f4833c889b087441940ef81de1f3220dc1470f510fee22683fa88270db424344098c0620e21dac6cb08110ce6a2783391bc606547024359876a0d621d8c80b1731031e1f5816e812b031c04a83b1177109d6992827486b31b441ac4403944e286c0908a1887ef1b243628734803f20dc00f43eb8df246c21f1c29d1b7109d613a8fc0839b17e40e6845687af47b499888ef092e111ca3c43a190523c4a181d3430606072c14541f590ae07d21bfd01d0cb108ae1d283a305020c82070c22b01c10cfe2548a66822304440bc81771af10cee11892e6860f0e141c48b3285d3070c2fd42c7821e4cec25142b185fe00d20e3c1c7040509d631282730bf509561bf8c6c845703bc3dd42258b36211a068c0d1044a063c3e042259bfe06346f641f58f9e2f3a093ce131da2066474f410d89363ee2084c27b27c103a638780e9031e06346f140e99c0a066474740d19d3638440cc8ecc81632bbc2568af680bf506c1d2403989ce13b43bf869c8023193401c80110e4e0342008c05f248a150401c8495091e10e486d93a702de06dc38c87210c8e004437b864d0f0a1ecc39b90cd027e14a427384ed0a764ddca068453097e022410680e90c1602c4173876d2251)) (q (ReplayFast.packedGroup 6 0x9ec14081b70e621c8439b93ab041e00649bb853b0ce20c0c22992fd258e161409f85c7041a00746718d55083e0722088c0e100161be49208111053e0b5c16c81b7068e0d943b982110e3a1c84383837521d20ddc0eb9325060211ec0e5918486cb1c848f042d985ae0a7c070800b05b21cd430a85390df243a4219941e85b3002c08882d724720a7c07086f923c209249208735078e10cc2a1846b1f320b74a4286d70b0611da16bc709053f038416b838b053e04440058731068e06dc37c92410ee61e74108876d03523b140ce87211e310b5e398829f0222038400586f923c2092439282d5a47614ea14fc0e1074e1cc4005853b08da1c7480d429d89fe527a088c0e100161be48ec81110e324822088c00b01c20a7439a91d902360c049d3937707ba1be4344821b0ce21ca438485450a86482427e850b053e4f0c227938109dd038607081110d32002c2f9837906f61c24a3e428990c62bf2088c11101c206dc938815a831317841448885201607b2088c0e1036e0d1c0c482110221062600580e105aa1c8439493ab068e1a6c0db863b0df2056c08883a706ca06243b68fe1035210fc29d876b26e245cc174879302c616f42b084ff00a24e3a16ac0e11f3a05da168c6132789084656a8aff066e2b7a04cc83f01323a3a0abc58502ad0626385905281c306dc10880e124e20492070c1b704220384092c9cd18a233640c48c8a81c31c24005821121b6000c1ec868b0d3214ec8d7854101c251f425740e1836e084400183d90a7646bc3468125220e114c2f985e3074e030c14680e108e24ad4041820d210a04fc20d82c7803a338a108c00b0df20a7438382110e6a1c6438e942e84230b1c14e8707042206dc00586f90d121ca4051816d06020d1c88685b30b4a3064567865b066e10841de8ade858f0a743838211274e436c0db815f00161be41d4836f0e421cd42a2868909b617ec904843f0d560d1c2d28c19224a1daa14ec00b0df214ec39b87310e321c7430b942e84530044109c4fb15f908463848737074e14ec312800b06ce0da49d390db0df21a249b884190a8a15041ea842e83bf4364380887520be14cc5f74151a1b206a45658aff15f62be44328ade829702940b640878a0e527a033c47308ca1062005c1b702de021c2fe839f0e1e002c29c806700161bd40a580870e6a1c1c38e941e80cf002c37a8087029618543448539283d002e39b814b010e0e7c2fe816f0d1251f439886f701e2193424b81b70f3a1f440a8853b247611ec2368061100e114c8a58665084e4c2c0f887f105421dcc03382d71d8a3b943d7814d001505de0db815a8297021c1cf81b7080d03be2c787c705a23a4a073c02b004600a412584da8163059457a4087874605bc0db8811074605bc0db815b01ce1bd431183d7010e1ca4390871d0e3214e40db816f02b608a40a893e700fa07d429e924303ae02c2043c0e7074605bc0db87350a861514344815b0c461bd410d93250f1a1f9c213864d07ae14e426e93e701024c2c3b9808709de084c163900d24ae077c2b6904108ee10ac210949f0a1a0a72043c4270ee608740ad878d02a203bc278825709da140499e84ff010e128c1e28477201a075c03482d90421039e1d1816f036e056c12b877f0e6214ec37b847508f611b492081510f3a0124073873728fa1c7438c864d27521f4444c82850a32109c150881502961f3416a82171dde3b4c0bb8e56902b056c920933d03ae2b2a408c0b30efe1c3a1d1c709074508a623a822890071c6438e86dc8f4738a43d18f248f3b1e747044229820208a424993e68fe73a0c0c98df88f8f06540c88e828b1f3c6475b818d1dc508a623a84c8838f08a40e344299c4a3adc0cc8ee2853b0a742c7817f1c4a0b7c0cc8eb6884f109c214817b030a38d2213cf031cca05dc76c4425884e10943e347f1843a085c7a047e18fc22c3a3f4c5870a7504ae09580108d1318ec31e85448a3f0bac3e44303811e48ea11cc51f047246ba109c08f09ba1bd4109850f022e0c0a109c4dd09de02cc95c83d70dea084c9f3932501020b1c0ef83e9006a04741e4868f239e51e2285c63d0d121a2c2859241102a2d123cac48306f519fe33f87948d8f0a8414d86c68b5f16bc0c48d988f3f4824a0147738ee61e7a3f1c53917591f7629c93e0864f0c9c43c8eb706563d6a3e4c3ef09dd0cee373833a8f831bd4059821b81fe086a193c87906520c9c75347b18d8a26fa10dc06127cd00f610d803c88d7185437a87b0879f11ac1e746c78d8e380a3ddd1372812082a3d8c65f0b1704042c547aba11a452c845476d97fe4bdc5b945a58eda4f942d247738f9206149f745a58b4a3c3214fc47b0c2e020403f806d22e248ec14f86cb0ee64fda290c47b13b1072e02985090a1e143429081cb0d390a7e38d829f0b8d1e3e34d85108ee70dc4241473d89ba144235dd03b0076163c48e467f85361e3a16fcf690f823d8a15ec2bd2922125a16cc03b007e0b7c73b80671c79084609f821105b114664f785190cfe0a12108c21d04211aa66db8e6103063bea2a4cf670a923d9220cc6f928750b6616c903b0f5e106420f88670ee6218473e441b800609ac00e818318c1051620d8144884709cc14385fa88432d0439e8b5887bb188c31093c287430f741d08309105905163d586bb028a38aa0a4c1490842) (ReplayFast.packedGroup 6 0x429a053c70f24da32e40bf8c8a810f14fc3e78c51030232e203bc38504c901a63258504809b01cc03684d2805b00340058001005a01a4026829f20ad01a6005800d005a00040b7804d8e52056c31d86f700a606fc18f82fb05fa04d43c5807d0fd21d8a016c001001a002c01686f9037e45a2016c0c3001a0004203800b037e0c9418f82fd026a01f402680c104ee00b2026c00d001600040df831f05fa1e2c203924108ea11b4a4f8544805b0034000840700d2002c0df8773084e087418f82fd026a01f404180850f16004c0988325248219345a280bd018218fc31c81111ff600b412b81e70792171c112804d07e2052435d40698226500a000c00d0016000403b80e100d20be4390837480d3000403b863b0dee021c03480770dee000492080e1001a1ca439086cd03ae1eac062813f0fa101a607880770dee000492080e1001a1ca431d80a70d924a04178872103ae031429d846d2476199405f93a900d102fe0e380be814f002c00680770dee000492080f101c21ca431d872103ae0314053861722e619c42a0949f1fba0af405fc13f05bd029e5a2807f01fe507c05f92a30056080c05340ff8c3245243c487bb014d03c603b86f70c76020400040e18016003407087190e42456c8a78fed26ca01b425a40e18dee1c643cf408781fe01845a2407780ee0004006800b01c21be417c93ed06f249042f785f901e2150c043854481c3030c03b8001248208da05dc02d269d02060808475168901de03b8001001a002c7d182ef0df2490417c93770a86151434480e1025e141c14c808080ef000404b800d001601dca018025017609a2061c6f50e6102ee04b87310a72501a000c00d0002056a040d3530ce101a61838af515d62c045638165047e1dba000c00d00160004034863b0e5214ec30b80bb0f361f6c040914f1fda3e8c3a794010bf2083a040c7db0dee028c0b98081264e010c18f93510f920ba413c9400817701a4000800d0e5214ec3cd800b0176453c8b48fed1f4651cc11681eb068a08e42a040bb8a76185c40140a785be0c9c33f8b4080d3000400685b302be002c0b8801702de150c2a282fd0086046c904914f22d23fb49de84fd0a0e01a435586cd22464fc41b183e1094a12f43638b5d09de2d3c1dc83d9088614cc41088230ff6223489f845a802f05bc8fb8fec800305c4326800d00160c140b78689275a0be48b4836f1f4608b405d81a71fe2206c06194010c2606e42fd810b24121c8c1a686cd1fc64d441e385430a8a072c09e8871052a13c428384810fd6006c3358425004204240e280a7023e16bc10a918d0e9a1cfc3b38761002e048c0008dda823f1aa47048d9f042a05d2084c4b9100a1da440981230a3a1ecc0c38e50818705c416e86190372482439183c6817708b40b7836f02e20034a2d81eb0c2606e42fd92090e461b347f183c7217e21c416085650dad00360db9271023e002c00680c302120e640b7826e801b003408f86990016030ca028151017600a488e832082a3047c0619405001a002c029869905ae1f7c190853b02aa1312061c11f001a023c046c5e90bc6055a006d2711f3a1ca40068f9d023e17cc046823101860b5c13d846101fe0e9417283bf00bd0236006811f0bd215642f1855b011a2314338408d823e0034a3e800b06360cd400183d90bd217cc34c85590ab60df4046833d072e0dec0af910727ae0b0c42f853b097a023c289815121b22ffc5ed91d30d3e21ec0ef8835088a19cc61b8c34867b047c006800b063617cc2f183a5051a11d40e9400d9f3a047c00183d90be217cc34c85e30e5251f400680c3067a0dec2308104867b047c0068f9d0e52030c00183d90be2178c1d2827b041311fc0e9400d823e002c7ce87290bd21a642ac85e30abe00343388209072e4b2a181c07300e245c2104c69904560b5a006cf9d0e5251f408f81430032000c01f85e90be61a642ad800b060a0234006839706f606bc883853b0586114c25e87b504124b942b5874b003a1f2c69f8d2b1a3a32c41948fde801b0e940b78303292209bc9988255027e349c6568d051a32003463c43038ab6157c19e820b092a403216bc00307b217c42f1810482870b5c66b814319510b5e0a0814d1955047e08f82d70dea424a16bc2d70016137418182f9073210bc3984237878a075c11b42d785ae002c18182f907321cdca3e87310e32456c33b854120d6074a181c11f05b31c241d242d785ae1374384811f074a1cc438c83ea85af1c2408f83a506d21cdc2a093710a750b560b18161175d0a7e287850922b5091e25387e0841f0fbc94641cb8a764dc42a241578a06055a08fc1b700160e7439886f70e6e18ec08f827305a9047e005839d0e621cdc31d8619072e1c6436e86f728fa091c2fd853b0892112c10782fb09761b44028811f0395091e005839d0e621cdc31d8619072e1c6436e86f728fa091c122824b0a76083c17e821103961b42108c05122a2127c1ed420f8d3a4a0427591af0a81072e17e813f03ae014c3c583da827f2b7c24d8aea822311d424985de81c313f487140818d2a0464a32400b80160384088855b0bc6156434c85f30bd204fc1bc837303964df49b293d7010201fc2e3867125ad072e08885f30d32002c09f8373016651f209fc709074e0444001803f0bd217cc34c85590bc6156c070800b0df2)))) (q (q (q (ReplayFast.packedGroup 6 0x233c46188c7116216440324003800a000c08193071bb240a400c8015003e15642ad800700163f940048a3f147228ec51785911a66029c65b40099bb22152003c0050d3200640018dd9063d000e00c8015000a007c0238003000e02cca458657035e07e43378855257e285c69d8cfd04c2319a003c003007e0012001c0050032011c00a801f00060f642ac855b001202cca458657004e1a3407080f110aa052451f8a39147628cc2c892f929060864003402781661f72004c0050032011c00a80df00060f645c18047003e1a642ac855b0646009c42a889d147e28e451d92e90b2200240a48ca519fa01246994047803e1a642ac855f001604945f3832280331c240028019007f19bc00e40198e12001400c82d7003e17cc230947d00bd0066002827b05ad0056002801f0b3100160db8005007e178c05985e90ab200640238671002a06bc092885b023e05a450e40478166007c34c85590abe03fc8af81308033007c2ac855b0b82005400c403f8e1200160db8004802b1a642ac855f01e607ba002c015000a007c2f486990ab2178c2af8047063e1cdc338803f03de016444b4047811e001400a85e90bc6057400e8585007e042495a822d05c500fe2f185e90ce217cc34c855906460a2c0d7812f10b5007600f87368033007c2f986990bc60c8c145800b257e348c69d8cfd166e096c50b4015800a023c00f86990ab2156c21e9171266a08d41178110800b023c963806b0ad6007c0068003007e156c023800503a6484c8b384530032050c972808b1f7a4c7c896801d002a34ac1708c9e81174b940a180190ad6000c01f80c10b3e07246744005811e01ac02392c70ad6007c0068003007e1a2c2f486970d321a442f180bf020a19c4046814d0032050c972829308b2022c265800508a61d243aa80af18a2313c99f8c4c820b007c93840bf803e003404785e90be61a642f18321074e0a3405f80590ce102fe34c8321003e1cbc95f812b258228f2023c01f001a4b1c00183d90bd217cc2ac85e302ba048c023947d0e621cdc2c28671011a14aca5780190a7a4c7c15f92b70a76439c146845310be28ac0a0859f1a9101ae00f808f087a45c42ac855b266a17040468143003208bc10692c7000601ac0a380bf03a6459c0828453058d02fe34c86970be6178c2af811d017e1fa414640ff816603fa098c323022321540058a3081ff007c34c85590abe457c19192fc81e7042418f4007800635740038c6681e3522c00f86991e5d037e0e7801f0ab2156c5388a7714de159c53a40a78656344a00fc1b7027e007c07880a70f8a03fa024c2190fd9009e19d808e803f03c434c813f063e0124013847501e217cc2f1828f011e1b8c2af855903de216c08f80e100060f6409f801f0222114c053855b0aba21540a480df13b200744c892b11ab1037e396838a804f012422980f1011e029c00183d90bd21a642ac85e30ab6157c2ae80f30d1a27644c88147027e0c7c3718671003e037c42a81ef004e21342c383df021623248bc826a81bf029c3678003007e4ac444e8d33115a33a2024c08f01e21b9c371800307b21a642ac855b0abe157409b89d9063e264400f80df01661cb40f7804881bf023c00183d913b21b9c0788699063e04dc21c84a50a26029c2ac855f01be07bc44b921f0e5605440d240df811e1b9c0788699063e04c2024c08f0dce03c442a86e30ad610e405386cf000600fc3ec84b10f22037c02480e1115a05243f68c92826f023c371800307b2178c2f4867101e603c437380a70d3215642ad855f0aba0c7c00f89d90a5226440ba81ef03da088c44b807f07be47e434c831f00060f645c1839502e623bc01481372556000c01f8156826f04dc12a4175811e1b8c37380f10d320c7c2f185e90ce2029c42a8173946628f451b92b1095a35720b4c25b04be314a0a3c003082e107c6aa4141828e05046434157829241a2078c709011e03c429184a506fa144c053855902a20694008872b15522ac4560854b10ee43420a8c55902a2156c8388aaf154e2a5c55e854b0d6e1a948a04151910e22343a087430a9651120a6c281035d04160a48003007e074c9098453039103c609f86990e1203c43e2832100060f642f885e3074e09ec0824149828e0522078c5e30bd203c4338808f0a46029c0a6801114e5053607887090bc617a4338873282930534649413f8dce023a098c855014e28c2070c89f00061564070412f8716047a091c00307b21a2c34b86910ab208b418d875c823f000c2ac8c5b19e2097469d4111801233540758c508213000c1ec85e30abe08b49c340f3801233940798cd481ff215434c831f146103164058a0081830304a20821719dd0126027804918f9030e27d8a0e814f06dc062812501864ddc05340c58e12031404785230a82150c2ce8228818b156c2ae808f0a462644061855f0f1a06bc011802901661fa2061c08f018a148c06140c580060f642f885e304120492061c08f0dce030c9098143258e000c1ec80f1170600fc34c855902de15042a188bf0e56004439080f5092e23bc27d915d1f9e09ec8a78453162606b40e492e88187029c38480a7011e1b9c07880c30a8e22fc9988497018a1cca078c6e3011d03866688cd918a219b467440c58bd2178c0b440c38be61a64390837b04550306a208d14817f1a642ac855f22be) (ReplayFast.packedGroup 6 0x29ac2be810e808f007c023853d017d011e01880c90a72007c2a284c904d607943ac86a10e4215f47744031836e032429c801f0dea1c24018873525ae002c29e8a6d099228042c980d300921f4c2be8a311dce0c2477040318e0e1c240db8539003e137437a86c50a461c9c2a28031012a1bac2b880490a220f1424f849d0932075c0238264812b00c43938709019214e400f858d2726025457b8107141e285450184ad0c060802083c1b7020e02c408b423d878a3c6208bc84b1d89041e03a856907022bec58184f715e9025639386f5035e0bc4064801f020e045c36a87a5012a01d45fe83591805045e00f81a905aa025639385450dea1c1c38481b70a72007c76285fd078a3b1c04a864b27a2018603086fc821f13cc53240318a461bd40d786c50a72007c26e810f022e09bc01889d88403031411e410f8a461b1429c84dd021e2762064c0c9031b1ca42a240c98a7a007c37a80c9035e055e0db802d017d032629e872d01e6002c00f80c9020f14e453c8a6b14b20a9453240f38c9a0794076c1b70059032629e80c90e5a002a064c72d01d901060ab804081873c1470f818f1db5007e07984dd0d92059400f853d0a721c2439493eb0e4e002c51580c30d4228045338a43143a29ac1db80c881e71c2414c82ff06021a3c2a284dd0dea03cc291824f0e5a041c1e3929306ee094c01a83fb080a0fa428881ad255a09ba083c24f08ae1c1c0e240f385320bfc18082f90d1e14e42a2800b14f203cc321840b208a46d494982a3040209349f4827f08ae03c415d81070b9610ec9c140f385320be40058a6d036e0bfc180868f0a7215140c68a2b04fe03cc518427fa8f21cd422b8055080103ce1a384dd0dea041c3058a75010e03cc389888b108614e4351828b04fe030c141899524be1ea2145c48b08ae0c3445082a71129041e26e861b278a2f74276810708ad06360798087036e14e426e8295078e1b7c1bb82530e6a0aac53a818d05a20a2c2768106831b021c07986352026222441a87bf111620f41a38a43053e169c19b91b91e1e063476f42ab942e28d47c18a32853f43549cf8a3a85331c248ac41d5976214dc60140f18dea18540d3407780162bdc37a81b703aa05bc03b86230e520e7429c92d70e321c74078811105fa0a6429e829f028607e493981d6853f13240db81f502f10a6602c815a81e309a4024815b0286075a03bc1d50dd205bc0db800d005a14e437d8ec500ea03c45968bcf00ee2fba078c075165a2f3c5f78bfd20b202ac07888210c9e19443fd8843081107560db800b0732509c29c872905260b9c37f81d507c10a4e1cc93ad0c4604fe8a793ed21b604fa146c52300210a2e01a83e905a1085e10b85e503f1095621d807d10e2095432085a30926047a142c38314b1039e30c80e6850318b42ca85350afd09fe30a818684f70ebc35c856f10464e342ee85d50fae0d7a13ccbf314ed086e6d1929d0dd501961dd83ad1771018610d806100c909de376868284eb0e34133426fa23a505a063c0c70d821b142a1426b89ba06e206ec3c706ed02868a880a101b903268bd87a70191018e4118743101e4b342a7854b00c6418a134c69b063d092e12585d6812322e4048426582b62802084ca79021229aa092c6190249098631a800484bb18b425940a18142047a12dc34d22d1019e81793748007000c03340e78006039a040c00301010956001865c8473000c2c540018006000211bc0030e3d00b6001802c83e3000c0f8423580061062030c00300c1086e001821a8463000c211422980061d6a112c00328d508660018588842f000c233420f80064a2a106c003055508260018274818f000c063420580060faa0fcc00327cd0436001810c83d7000c16d41df80060a120ecc003099d072e00186848393000c28d41c7800608120e2c00307f906fe00189968373000c21741af80060ae20d6c0030625069e00184da834b000c821418780064bba051c00301450606001943c82eb000c91f417380064ea20b4c00326e10596001915a82af000c9924151800612320a6c003241105260018318828f000c94041178006045a0a1c00324810506001923a827f000c209413780063f22099c00321bd04c6001901a825f000c27e412580063f82091c0030371047e00185fa8223000c34e410994e64f245334105875e2952081c4f5015d03fe17c879481e71ab435c8a5280b323bc02c40f182ca0f32071c63f066103861f481ea81bf0eb48d140cb832e3ac2060c2d5016302c457540bf94ea29641888a428167021c38940af958e0e4458040078c320924003405980b2075a053d2792551023e3d693b2811b406400180f90559022e33d8b28810f28041dd8a4280d72c041c78ad480cb09fc9f040598272433c09d4049800606fa023c003050a507a01fc6350765009e83f93ba803f0e6c1b2401d85ee2fc200cc09b079d005632285b48013038c06540078df21602002c60f07fd000e001806f000a01b40da4005800601b4011800501663f042a64005800e000c01180050f1a0022003c003003e15642ad88d7119e230c46380070d3e454c35785910a264482004c003003e003486d8086800f04cc00f830300ae014c2ac855b116a233c46188c70b220762002c01f00060c0c2f485e3000a003402386710039001602880570e2a007c18185590ab6)) (q (ReplayFast.packedGroup 6 0xdd41809164812b04d409c84e5022a06e2042c44707de440c042869309de10f405a91af097a16dc24b8095293e3f0427f80ba816b440c1f780850d2613bc21e86950bd61be429c861d2522111c2e4921513b214a40f88053286a03d4251934f07ce0e9418f40858a7218741f7929122063e5422380b5010a01f406c81e1030a172407485290f9204bc13481c30c8e047c12983a4838702d403e83ef030a14e43994005949e295c50c862f000906168d7914b02d1036605a807d0c3a0fbc94891031f2a070c2ed802b1f820954a1a40b58c3a0fbc94891031f2a07c4a1a80b50e36176c0c2816900563f0406c89d90a8502d61f7861d22064a4405a81f1887612fc02940b587de1874a1a84970a72440c22380b5086216ec2dc84a30c8e1cba05ac3ef0c3a50d47ca81e12522440c02980b5025e1b8c04ac61d286a125c2238095053a0b120c2c4470dee191c0f840e1806603820bfc7971c9505ee0bf817b030a38ea06fc36b0322065c6fb40a7814e037c3958bfc81bf08840538af70d921bdc536800b09ba051c0b282f101da30e45cf80df1785029e053822180ee3002053c22117622bdc53680a702c62fba053cbef0d92516405386a709ba05945b9422194da08841c4860115ee0acc5c8422186a2072c60041b5a85a185c03c416b861629ca054c165078900fe0b5822114ce00fc53681b50a5a214c8198441015106d65358a6f14da11043158453036a2084299815f003e041a110ca75007f29b453384410c560cfc01f8a6f0e4e29e43a9828a807f1c9c01f40a994d614cc15b815f003d00fe3838a67088218ac19f8a790152296414b823f0482090c01f822106a61af214bc6ef24aa0114535403f94f211043018a59007e08fc121828b0443110430187fb1086117c92f85a102f102a63778555088218ac301828b0ff6210c92a80a908be05e41cd8259143902a61108a1d088218ac400884301523f5c51542218c060a5c52186b920aa088444582590ff63e9a14bc34f0517222c82a8a42850b18740e242838c8e069213fc3e5026109ee16e824528b909be27083010221093e116831e849706d4022420d895a08820e2c447038907d6051800080ef1c9c03b8a6c83d7130c07441cd82c64b320e5c16f003d05fe763817f1c9502a642187fb0c06117c32c80a9059246ca0e4c5430a8a1434a4f41b5888612b43a941998c7606620d9c63b024906c6393800a834f17bc2f380fb026d06669f686f70c32028c0f5416b88a614ea08bc14f238d0006000811681e3000407841318002092a003c001000d03fe00080fe825f000428f40cf8002033a093c001089903a600084c681a3000426240bd80020732055c0010395022600081c880f3000403c40738002069a038c001099901be000841080db000425a406980021242030c0010905017600083d480af000422a405580020baa01ac0010069014e000808880a31bdc390871902ca185c0288001096a014a028c00102ca18ec37b805101fd014e0b4854080a31394091404d825e1502011d2cd0a66110c5e5400191c60004390806f00da06d4028805321b6075a000d0db0002261c037806d036a014402981d7078e0004028806f00da06d4029873504de1ccc02e80e9009a034432981270dc652ac011805700aa01a48ac81f50a8d017603788ab00da06d4028805303ae008c37c800100e20bb415a8060809b008c000806d00e61344249848b009a04c431081c50fa9009600f854280470094011816b00de01b40da805100a6075c02e800125ad0176037806d036a01440298025004605ac0eb8721049e150a000c3c121b609ec455806f00da008c028805300e201cc00088ed03ae083405e89a30362245405589c702c60172000c05100a6066447181d7075206cc455805700020f2c4e99049110e1d040d891e51219083613d906b0a8906c613d820d078d06664558053000209fc2bc88ab036609ec037806d00a2014c0388073050623b44ad81b103520664499857b041a18fc09389150b6e27b4352870512de093433590ea85070a0c1d4827f115606cc13d805100a61ad43178b212026221c3a0918923ca0a140d881a903320f1c2bd820d024e16dc597428591ce236c28a88d88507014402988c084ff22ac029800100ae0f2c4c1427b915601bc0368053036a1cac000426f915606a44be419980aa014402981988367263c39688ab00da01bc0d980530001099631d811e848f0e6c1bc42218c520dfa0ccce8d1c06066475f420d848a0b7431f90ea840308341e341f580ae014c347878e8363015c0288053044105e6315949c822f0464158816a821f29d419b8a30820f299453a8a6900f629aa069cb870712290a064c4470c4a047a058c23f070e1b6c1ab40958c3a4f2a032c77f14ee1dfc142877f1461011e8c88c12808b2084445834b0a5d00c63f28869052d007e0228a01008a00c40648539003e011c29e8247099206dc5788afd15ea2bac57780b1088a18ac9548603199206c44108ac70ff60e7422f80a902f1011e5818af515d609ec56f4045836e14e400f8047012a14f41e2804503520b547638065076101161e281b70daa0114763807518062fbc5e78b91232a416204ac0470a8a02543938076812b032429c84c9008e06dc00f81a903ea0b5476640478dea00c429c801f008e06bc3ab872714f2) (ReplayFast.packedGroup 6 0x44367810b01f61a8c18286f5068e14e453485170d621b6443687190e421d0c1128f711d6a065409682cf0aa5045604387290229032e0658e911c0e067c787411581f629ca085c0fb1401021e0d586cf060a002c53586ad0d9e0c1408585d5001600940af80872249042e3678305001614e453284430d66057c0124103866e290c07dc6cf060a002a078c28317b103ae0d7854281c301ac0d48bee81bf058c88592cc81af05bc3908e8481a30bdc1d684d71f6242dc26b93fc819f0dac06f8edf031e388a066c197032237d2065c7f50326032a062c14d23ed02f69d380aa80e70c5c0884067801214ea026c4430c52092a020c64b0081010e021804d0a85014e37c90ef01f6061c09b404d80a21ca429d404385f209ac02184c30a89010e37c807305f20de402680cd04321cc411b80670982014c0628043017a076c0784073849a0f1c0268073019a096a039c2f90086005c8c74043849e010a034c0d10a75013603e82f90df2197c33786690cce0c8c02680731fda0de405183c701ae0b040e08fbd00d24682039c083049209449c3846f0bbd013633380cd22d21cc417c83230cd246d47de84bd02aa0564337865f027a020c02686f9037604bc87184dd01c24b0c0f080730216033c7f681512949033e066830506a209340678115005a28ac5008609067244f40bf83e304be03aa039c6f900e6094c01a40cd819a0d0c8b440cd819a0d048b440cd85f21be40d780cd00a613042a040cd89861502026c2f90df210e418f832302ba08b402984c3009903161138223063901ee0628a7880d7040c5798af500f62bf406681790e5a2c0403581f882072bd403d8afd019a05e426e86c50e5a2c040de84e90e8e040c578417980f606d457e4103a0fa0622066cb03015f01ec57e872b036901ae50080cd015e01ac9f6914f02be0ea43fb407b830a01ec5808af511c2237457b810310fa21d443f88011086417c7bf8743022e2bc40ec81c51605045e30084450c56114425581790ffa1224242854b0aa2087c072841d022d040e580860102061c0a0ecd05f030a2bfc360807b16022bd4378853d15e6135c42c92cd0bb21c840ec8ad50d4e1d4456f41d982be069c0e7c12702c9061603d864d0d9e1cda022c443095a5094022407b830a01ec29c8aef003e2bd457990b510462234a338727160501ee57f818515ea14e45778af700f6007c5794185839e2c0c0c28af30e4e2bfc57a853915de01ec57b41858dea1b240a687270309073e5008af50a722bbc57b8577038b415456f418594022bd429c8aef0886180c57f93a702de40bc0af818515962b7c57b84ad06920a045638afb0c4607620deca0100d605940664103a2a62be450080cd020601aa0dac0ed140106268388afa82fb1bac3618206829f4a540c4410f9ec63aac1968f4e821300fc53241058dee0992075d187072500de07582a1103a50fa007c3a500a20e9a004ca6b038a003c004853900a21cdc004800f06a21d5c360816500da00dc1be872106e500de007810506a200243ab80510d82059426a803714da139c50e823b0c1e0a540b582e70df204cc8f1887d0f42210c13181cf1f2a29cc537825d08c612942b181b70a923c1a01bca2b285a472c1be815f0a62208c43f817c8013287408281bd14623e4c43d87b7001200dc52140938c7606d201bca310d4e0bcc0878275061e073c7ca8a6e801304145188f9310fe1d0c43a905f10fa20040e286a714da290c179803714de1cac0f88a730012299a01bc6c1006e103c2c683350dd60a343958a728013111425586370f7a4394315853309121544049814f0011018e43d883510fe1ac428b85a900c5003e0078a6909ae14e40848a61145208fc5008fad14a9003e29c8109001e2b0c104853d1521082629c810914c228a452a8445140241dc8418486838b003c53c417da3c6496c3958a248213296450e8a01047e0e1c0b38fb703fa0d74411867910fe0fb2023c16723a63edc43a905f03f9003e5358a43001e0414084817d143e07c42718047165d05f69e49037144a49742714109801e0414386817d24ba07c4084417d820a290c3078a6f008f1a9410b91e6801f04140078047143207145158a4914a6183c81b817d14821be41268a4502d229420e2c63514a61a7c3af87b8808f041435c804708062884513869f02fa3e148138a2502be185c104824d0c7e071403c8a1f06f20df427442099456198c82891e71116138c41e91032322163431940478d72041430782091456198c828888b110e210c3a09153233619d434f884915422acc2229103151e16340428463008d082600781050c1e082410bc3bb1401082610b82090c0d085e2ff8aa0841340dc8f385ff0d4a2a3c1428ab2820b14e453b400f8a7208245518a29042e041400788871f1a4e5c52a41058a72082408242178a720d44183420986a214e4104830704230ebc17b86b90e75082652485ed140107e635b84d71c2a21d438185cd0b9e44c20f8d147010904de06d863d026d070e37986be8377040410b41b98c461f020bdc17b0fa1033e1b080ce81eb128407a41a7818215f20c2d42703610106051804082a70e245f9412f8df21e6208ac5f7034d043637c826e813f027c10840cf86de033a07cc20903f103d607c810c81b308c40dd408980ae022205ac153016902ee8a58228816b))) (q (q (ReplayFast.packedGroup 6 0x1a402c82570d9e193452c8a4300ce0e0c07d86350d724144447804503e607dc73d8a7080cf174c8408881111e43448288ab724ba4704543405980f62964012805900ce295c1308a1880cf174c840888f20a229e202cc059012e01dc31a946c80c30b4c4438383055e41ec7c8405ba0661d04293404f89de4a0c1f2847903ea056a025c0c3019a3b0406180cd033a381201ec08b01da1e0c93092cc80772ae411e402f85fa047200cd15727d20ddc1ba85ef04a60c041da40098dc2002406085450a8600640b7816505f20184a10804c8033002406085450a8641f403384810c9a1b8437386e5003203fc55c803d01ee127c39e8049223a35146a08cdf1a9632646a3802f009e00ec10d8817042a341a01ec54500ce00f402485f5039100f60db810a8033030402d804c801306dc1a180950e3a1c8437b86e10dce1b9400c800900e2031403581271faa0274026806d0282000c3f584530d3604cc0008145063601cc025803d032e1e5c0c18d60807b1de43f78e8b007a3a5a025c04b033e06543bc8e01007a3832062cfed018a463a039c69b063605140268001026601b40938fd508a6000c0a0809d0fd637346e5817f00e6012c01e8db080e73a540c18d8a80e3006439082d900d60d0c04a816f004a03ba004c0190dee1b84373816500e6013494184070011006637b86e10dce04c42f285f902a2083c0a4807300e20a4400c84ee82a31a6c026826b22e504c638e86f70dc20544098807282a3054438e86f702ae04c602684e109be1894098811e82af1bdc37086e7041e052417e804d09de0f94098928e82a31c7437b86e70462077c0a88155a50601320a8c69b0645023e1e281bf078d019e26081ea805700ac017808e80030004033400f8002003a09ec00104f101960008064826f000430f412f80020772091c0010715046e000822a80bf000402f4119800216aa08ac00128f9041e00093aa820700040ff40fb80024132079c001283503b600090fc81cf000486c40e580021cc2064c0010e6d03060008732817f00045ea40a380022d6a04bc001145101de0008a5480d3000453b405980022b0a026c0010a750106000852900d10096000830680430004600401f888a3e4c43e887524ca09da00dc00117f1004637c82f901d50006008801f00020be437a85430036051a00fc0010022007c036871902c9007e008800107321c847f6401b809a0fda008c1b702de006c0268011176a166c008801f009a2cc41c2804d17fa1c248d68ec4803700440608011003e006c010868101c23b140128727001900860358011003e0084596838500ee0752010c011003e06a42df87091d8a0e1429c8b24803701ac0088bb1175e16fc3f140018022002c393802500b200449d38001036e0394026801f0dea002c2a285430d8a05340b6809700360cd438380a30082124c17383e105121ddc27d81fb03d20e8200dc0970022002c37a85430d8a05340b68545000206dc026801f0e0e169405180410dca124c173802100360f8432984fb0511025e008800b0dea150c0b78367035d000602680bf205e025c000816d0236016439a812f0a8502fe012805983620042026c72d01da0046008801f143900460268059002229a4518811514f10136008804d0e1a016400f86f514d629a451884dd03ca04bc94280bf14ea29c41cc80090aae18bc8388a651116110c3088525236e1aca026c10314da29ac521905511161fec35c86290c0a1bbc221804d095a0834a088a6f04b2495202cc4f1019229e402c8a750e5a29cca33888720660adc081405994da145c29c80c914f21adc53584d700b229b42788a65056e1b4c40f880d09f2065450040c994da13c400f87290e4e29cc004810680b329ac02c80c9216a040a064c8230ade1ca453c405994da13c4539853914ca041c85a88230ade1dc200fc0e70e4e039c02c8a6d0a72007c083872914e50166005801f019205bc073806b0e5206dc29c801f25ae016437e40e7803e150a064c2930a85029632380c8803f039c31186f5003e0464091871d01ce007c0b781190c461bd412481230d1e1a6c102902f0002025c14786610e6a02942a2849d096e06b495d40e784d6039c07984e5025e04dc07d412f8dea04ba09bc0e7001504be362811081e703cc09780e7036e0f140728ab9034e3b1a097c249048d03ce31186f502de05b4052839b22ba025c100843481cf1bd407380f3022a06bc39a411581e609aa085c1d700d503ce17c81ca81cf0e74073906d0e520f1c8a7872d02ad039e396839d0dea13740c680e70c7a1e340dc87e701e604449db86cb03c6079c13885c702821e1a07dc011146103960088568808b0eac17b82410e8a1f0c1549009065e0ccc072821d086d00fe2ab868680230044022803e810f0bcc521404581f6021c53c8a6b0e5a29cc3148a6d0a7229942218603008a44c41ec89d914d103ee07d806b0e5a021c0858bfb182e16fc26c410b810e150c362870901f606dc035872d0dea042c27d85bf0a7200940d7816f029a0db48ec8b8b077616ca085c06b01f606a429c872d17ea18a40358bcd095a404483a40fb810e1cb45fe8c030c522fbc0358b910e2e221c81990790ec900fe182803e810f00441828727007f002c53a4011802203ec5364011810e03ec08a80110a7a00fc081c53914c900460818115010e) (ReplayFast.packedGroup 6 0x1040358119176205840b78041074606dc0708ec48077019c08c806b0082058c056803b014e011c2b4807517ca1a9c17a404782de01ac0208163008d019e020806b035205bc0b18065008f0e8c0db8ec48077010403581630076019c9d8882f1046444443f918916c900ee0238041026e01ac5e281a9074606dc01d4047808204dc035804700da0eb45b44047808204dc03581630d4e3edc8b0865503f90106020800514b201ac034815314d6011c53a404194622964035806907060102005c00b0b2d0256a47821280071934001405780ae084a047c08f0425024e0d98212800b001410940438086084a007c00f04250246082821280a7014c109408d8126084a039c0730425022e13d821281130494109405180a2084a003c007042502060408212805b00b41094083a8b6084a03ed191042501e6219821280ef0fcc109406f82e6084a030d3af042501660b4821280971f9c10940498b5a084a01ec64d019100e632680c0806f1cac10940358c76084a018c6190425009e30b821280470b7410940218ce2084a00dc69f0e21005e089814a800701340018017049a19241df91cb01e6189403c401780061be41df80170c921c64102814d003602ac02e802280370efc96a40038006028c00d8647034a000c0358b4f0036000c5158b1523ca21d482f81cd0ae9006e0018a2b16a2000c5a7821300062d2c22284ab0b7a01aa00bc01b229e02bc0018213002e191c3248b4b01462d4459f87f9169d005e00d80170099006e010942d0602006c0a5802380720602010c003162a028c030821300062c543028b4105ce006c0af80af252a1c6438e802105f201bc8b78027007a043a010c0a316822c5494a8b3f05e61a9c7c9887d10f621fc86087b70e8600840f78b5303a217141338f47062a2d541948809272a044c3c540218df21c640a68b5101122d24a218a2a803702bc94a800327d6463c8f0837706ea179c1298301006a44d48f08b15231e2cfc051838d252a07bc5a981d11da63d1c0c8819b1dde02d47514017a52a457418080aa80070a5400182e7002e4fb42e19211241a473406482130e4201ac9f691e1020e006c0958233282d006e08381d7060204d200bc72100060a54173801704fa1c6437c871d046a05340a5401780060a54173824906e60c0438e80bd0099000e0db87210006012c37c80490036005c8f09085010612a403b401784260b2c595829501da1bfc035830b22d2048c0b18b19002e1fe429e8b2680370df4109806b01921b3c09482cd05960a5400d86ff01da23ec47f8b2b24b6016c43a87ff1056214c82f8117164e14f459481cd02d5006e1be806b229e006c0538a6d16e600845f78be50d4e180406f401ba5aa01ac367871d0e32008c034801b0b7e02fc08680aa804701ac92d887f0e86008c5359089288612ac0788bcc8047496c43f877b0e8621d43be905f10fa210c400806b0e3a008c29e8031035216fc0b1818b034200dc0d14031914a22a408b8a66804701ac2a081a50046058c22e4017842603b4300803c800701ac109804b052a016400192d50406082c89b939500fe3f6c01886530ef21e8c0ca81971089000e02c804b00fa4b5402c871d03ae1c6437c804d0006053489e80170156048a001c71d01921c6437c836706d2050406381330006138402e847f015600e203ec091032a065c14d8de080b31c6437c805900fa0be404591e1024603ba045c71900fa0c0417c91570e3a0f4c05581d280fb073c083404b8e321be4035804b0e4206dc19c809900b305348eb404b8e421c7403581b70df20a5438c841500b2059402590570226052c8fb811f009a189423c800113b2002a02cc0590a7a036c03e809480b304e409d807d00b101ee32381a5009901b60b3806c80ef453c0a740738e320662038c6f7014900be270802e80db3edc1ad85d10c61019e0b1919880c30e44515405780ae06fa02cc02901a9013e07a808c808b19f431387f28073032439087190dee179c022869b06e601341e984730c3a11f401c8009249e040c9d3915e808b1c64102804d036e000438c86f70192044438e806b09f60a34027401594d2005452c806914f2011451580590e72287202cca6b008a28ac52c8069002a29e435b8573110e3e341fc8a310e8240cc85a8a651f2e52a2022c01514f201a452c8a6b09ae011453994670eea22244438a650e824d8c51880591f2e29bc2aa86a50386290a02cc01514d629e4034802503f1011600a8067002a29ac53c806903f201a400a8a7914d60b7426b86b714b20df409e944914de1a948a24041a6c621d482f8faf03fa29aa00ac0150d82280427886f714b2290c11283ad025a069c06b4015940201a452c86f314ea1a7c3588a4301a229aa002c72b14b201ec0348015000a01040698a57149e0fd40308b930a2a28c2020c72b00d200540028a5900e218347d48a31110e14543a094a8800b01ec52c8025000a084453c40158e56011451585b1079601b4071848f00e20f2c3958045145616c403680e3085a005473d806900f629640308a3100b201cc34a8041020203a408d404181c609ec18d804102f901ce071842d048a186431f817304720f4413d840d06361ec2038c72b14f101b6395806794f2009452c8a4328f6287202cc619048a41b431f85b10796038c216823902021a54074831e808b)) (q (ReplayFast.packedGroup 5 0x477c01380fd013602440149165092e01ac0059197004a023c55c84288023125c03580050016465c0128045002610540aa400b82ee000c01d800506f20c0491c83770e42037402b812300f21be4035849723be02ec9398044800b000c00481b7000a00dc005400580220f4c0088009000600dc0024011836e00242fc85ef0bee000c044806f002209cc01b83c308561b42008c0030bf217bc044803b036e00242fb815b04da036404086e5009500260db80030059001e0118003807a06dc0268011000e00e403286f700061b0438e803b05b200240238625025e00544ec81af08de11a417e8020802b1bdc0358541044a01c40ba81d7005e027a008c039000605ba005c15b0082150a003c039000e000c01d800b051a06dc203804d02aa02dc02a400b806600aa003c039000600ec0038009063d001e01c828d009a000c01d869b0f92001c1929417045e0d52003c0390006002401d400580220b62000c06914d60004002870d0062002c0598887202e20bc3a0805b14ca057c8a9837d14de151403e80070109002e00086b9148500160008031000a0482000ca790002005452c8031000a29ac53a869f00d6069c29e8a6725522094411908110fe290c8c1801c800301340188a79000200dc0054001806229e45358001003628c41e98a1d011a14f400f8a2a800300c453c8a690032299401a8000803f007c5334035a2e6024a00cca6b003628c4353801914e2021c01f401b94f200c40288a6500360adc411887f22fe00dc53a401b94f21c641a887570dee051a00cc03114f20064028804c803329e45368a31003200d40058123003500d60188036803300c453c803714f229ac51886a7001628741e9919b10ea1c8429e905f00321e1453340318072000c5358035002a2964034803104d6290c1788759016228747cb8a6f22a621d482f8faf231601aa01ac0390006005429e8108806300ec00180388047005c026402188fe09fc08f401780b21512005c00b00f60392005c1b700460d1c00582490df200f40728115006200d404980170286019c02780a100a6022c03f82bf004201dc0f680491f79005e03580cb002e033a00dc06914ea29ac534801b00c61c02011c2490df24fb41cb8fed007a00c40218023010601848a4813f028601cc044804b00ba01b40548565012901ce124839700f23fb2011c03d004601b612483971fda01cc1e3406781221be40e390ec80cb1c8401c403b82de0e8c01d4047850e0134236847b017227643c085410a86191c07c40418a42013201dc1b700ca0104035804702b605ec01d8ec519b606740a18e08808f1c841e2403b808201ac0d480e70076) (ReplayFast.packedGroup 2 0x200240028003006d0016003816f0009001e072800502e2000c075804d06e2005a002c1b7001600149f68003005a00dc1e28ab902f6011c368400580761be4001802d006e0014003400b801a002c00283d305b2017c37c82f9035e01340019173001e023a006c00d001705dc00280030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29048 : (runProg 6 (evenMask 217) (s29048,get4 s29048 0) p29048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h79 h91 h96 h106 h109 h110 h111 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u128 (R u111 (R u110 Z2483 110) 111) 128)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29048 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z950,Z950⟩,⟨Z1790,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1790,Z1790⟩,⟨(R u53 Z2755 53),Z6932,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3879,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1119,(R Z4844 u78 78),Z1119,Z1119⟩,⟨Z1977,Z6078,Z1977,Z1977⟩,⟨(R u57 Z2926 57),Z7176,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4140 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2221 111),Z6406,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7423,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z660,(R (R Z4450 u32 32) u96 96),Z660,Z660⟩,⟨Z1506,Z5408,Z1506,Z1506⟩,⟨Z2648,(R Z6742 u74 74),Z2648,Z2648⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3738,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R (R Z4760 u78 78) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z5693,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2787 117),Z6976,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3992 u78 78) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,(R (R Z4880 u78 78) u109 109),Z1137,Z1137⟩,⟨(R u111 Z2023 111),(R Z6146 u74 74),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2948 57),Z7204,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4204 u32 32) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5087,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R Z2268 u42 42),Z6474,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7453,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨(R Z727 u47 47),Z4506,(R Z727 u47 47),(R Z727 u47 47)⟩,⟨(R Z1548 u96 96),(R (R Z5493 u91 91) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2679,Z6784,Z2679,Z2679⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3795,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4799 u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),(R Z5845 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2843 117),(R Z7068 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4027 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1178,(R Z4899 u78 78),Z1178,Z1178⟩,⟨Z2062,Z6250,Z2062,Z2062⟩,⟨(R u121 Z3026 121),Z7295,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4290,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1435,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1435,Z1435⟩,⟨(R (R u111 (R (R Z2449 u79 79) u109 109) 111) u112 112),Z6576,(R (R u111 (R (R Z2449 u79 79) u109 109) 111) u112 112),(R (R u111 (R (R Z2449 u79 79) u109 109) 111) u112 112)⟩,⟨Z3331,Z7512,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R Z4634 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5559 u109 109) u112 112),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2713,Z6829,Z2713,Z2713⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1093,(R Z4824 u78 78),Z1093,Z1093⟩,⟨(R Z1949 u46 46),Z6002,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u128 Z2894 128),(R Z7097 u74 74),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1221,(R (R Z4954 u79 79) u91 91),Z1221,Z1221⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6318,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u128 Z3085 128),Z7347,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z602,Z4378,Z602,Z602⟩,⟨Z1475,Z5263,Z1475,Z1475⟩,⟨Z2560,Z6714,Z2560,Z2560⟩,⟨Z3385,Z7641,Z3385,Z3385⟩⟩,⟨⟨Z899,Z4676,Z899,Z899⟩,⟨(R Z1736 u42 42),(R (R Z5607 u32 32) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2737 117),Z6904,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z968 u91 91),(R (R (R Z4744 u78 78) u79 79) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,(R (R Z5641 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u53 Z2759 53),Z6936,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3883,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1123,(R (R Z4852 u78 78) u112 112),Z1123,Z1123⟩,⟨(R Z2001 u47 47),(R Z6106 u74 74),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2935 121),Z7182,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z384,(R Z4158 u109 109),Z384,Z384⟩,⟨Z1300,(R Z5007 u79 79),Z1300,Z1300⟩,⟨(R u111 Z2228 111),Z6418,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u128 (R u110 Z3200 110) 128),Z7428,(R u128 (R u110 Z3200 110) 128),(R u128 (R u110 Z3200 110) 128)⟩⟩,⟨⟨Z669,(R (R Z4458 u32 32) u96 96),Z669,Z669⟩,⟨Z1510,(R (R Z5424 u91 91) u112 112),Z1510,Z1510⟩,⟨Z2661,Z6749,Z2661,Z2661⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z4766 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5720,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2808 53),Z7007,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z228,(R (R (R Z3999 u32 32) u78 78) u96 96),Z228,Z228⟩,⟨Z1155,(R (R Z4885 u78 78) u112 112),Z1155,Z1155⟩,⟨Z2033,Z6174,Z2033,Z2033⟩,⟨(R u57 Z2955 57),Z7221,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,(R Z4222 u109 109),Z493,Z493⟩,⟨Z1347,(R (R Z5118 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u106 Z2284 106),Z6502,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u128 Z3292 128),Z7462,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z762,(R Z4526 u112 112),Z762,Z762⟩,⟨Z1553,(R Z5504 u91 91),Z1553,Z1553⟩,⟨Z2690,Z6788,Z2690,Z2690⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),Z5954,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),(R Z7072 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z301,(R Z4034 u78 78),Z301,Z301⟩,⟨Z1182,(R Z4921 u79 79),Z1182,Z1182⟩,⟨(R Z2077 u112 112),Z6269,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z3037 121),Z7299,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4322 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5235 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2472,Z6594,Z2472,Z2472⟩,⟨Z3351,Z7525,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),(R Z4649 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5587 u32 32) u96 96),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2717,Z6846,Z2717,Z2717⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3861,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1103,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1103,Z1103⟩,⟨(R u110 Z1955 110),(R Z6030 u74 74),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u128 Z2902 128),(R Z7122 u74 74),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4102 u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1231,(R (R Z4963 u79 79) u91 91),Z1231,Z1231⟩,⟨(R u106 Z2164 106),Z6342,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3098,Z7364,Z3098,Z3098⟩⟩,⟨⟨Z619,Z4398,Z619,Z619⟩,⟨Z1481,(R Z5326 u91 91),Z1481,Z1481⟩,⟨Z2583,Z6719,Z2583,Z2583⟩,⟨Z3415,Z7688,Z3415,Z3415⟩⟩,⟨⟨Z911,Z4686,Z911,Z911⟩,⟨(R u106 Z1746 106),(R (R Z5621 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2742 117),Z6908,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R (R Z4748 u78 78) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R (R Z5646 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u53 Z2763 53),Z6940,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3950,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1127,(R Z4857 u78 78),Z1127,Z1127⟩,⟨Z2010,(R Z6122 u74 74),Z2010,Z2010⟩,⟨(R u121 Z2939 121),Z7191,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4174,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,(R (R Z5041 u79 79) u112 112),Z1311,Z1311⟩,⟨Z2239,Z6430,Z2239,Z2239⟩,⟨(R Z3233 u64 64),Z7436,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z708,(R (R Z4465 u32 32) u96 96),Z708,Z708⟩,⟨Z1520,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1520,Z1520⟩,⟨Z2668,Z6769,Z2668,Z2668⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z5743,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2819 53),(R Z7048 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z251,(R Z4008 u78 78),Z251,Z251⟩,⟨Z1161,(R Z4890 u78 78),Z1161,Z1161⟩,⟨Z2047,Z6206,Z2047,Z2047⟩,⟨(R u57 Z3002 57),Z7239,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z515,Z4242,Z515,Z515⟩,⟨Z1364,(R (R Z5123 u32 32) u96 96),Z1364,Z1364⟩,⟨(R (R Z2318 u46 46) u47 47),Z6514,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),Z7477,(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4546,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1567,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1567,Z1567⟩,⟨Z2697,Z6797,Z2697,Z2697⟩,Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4809 u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1919 u109 109),Z5970,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2869,(R Z7077 u74 74),Z2869,Z2869⟩⟩,⟨⟨Z317,(R Z4041 u78 78),Z317,Z317⟩,⟨Z1198,(R (R Z4937 u79 79) u91 91),Z1198,Z1198⟩,⟨(R Z2081 u112 112),Z6294,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3066,Z7305,Z3066,Z3066⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4342 u91 91) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1447,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1447,Z1447⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6610,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3357,Z7576,Z3357,Z3357⟩⟩,⟨⟨Z882,(R Z4655 u112 112),Z882,Z882⟩,⟨(R u65 Z1698 65),(R (R Z5594 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),(R Z6886 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1108,Z1108⟩,⟨Z1963,Z6046,Z1963,Z1963⟩,⟨Z2908,(R Z7131 u74 74),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z352 4),Z4122,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1235,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1235,Z1235⟩,⟨Z2189,Z6362,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7402,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4422 u32 32) u96 96),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1490,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1490,Z1490⟩,⟨(R Z2608 u122 122),(R Z6733 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3424,Z7700,Z3424,Z3424⟩⟩,⟨⟨Z916,Z4694,Z916,Z916⟩,⟨Z1761,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1761,Z1761⟩,⟨(R u117 Z2747 117),Z6917,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R (R Z4753 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R (R Z5651 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2783 117),Z6964,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3982 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1132,(R Z4872 u78 78),Z1132,Z1132⟩,⟨(R u111 Z2014 111),(R Z6136 u74 74),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2943 121),Z7195,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4194 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,(R (R Z5075 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2259,Z6458,Z2259,Z2259⟩,⟨(R u128 (R u111 Z3243 111) 128),Z7444,(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩,⟨⟨Z716,Z4478,Z716,Z716⟩,⟨Z1533,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1533,Z1533⟩,⟨Z2674,Z6780,Z2674,Z2674⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3782,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4793 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1862 68),(R (R Z5819 u109 109) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2833 117),(R Z7058 u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z270,(R (R Z4022 u78 78) u112 112),Z270,Z270⟩,⟨Z1169,(R Z4894 u78 78),Z1169,Z1169⟩,⟨Z2055,Z6234,Z2055,Z2055⟩,⟨(R u57 Z3012 57),Z7259,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4266,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1415 u32 32),Z5179,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6550,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3319,Z7501,Z3319,Z3319⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z4602,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1571,(R (R Z5520 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2704,Z6809,Z2704,Z2704⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3830,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1079,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1079,Z1079⟩,⟨Z1937,Z5986,Z1937,Z1937⟩,⟨(R Z2883 u64 64),(R Z7087 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z330,(R Z4052 u79 79),Z330,Z330⟩,⟨(R Z1208 u32 32),(R (R Z4944 u79 79) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2100 57),Z6310,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3075 u64 64),Z7333,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4362 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,(R (R Z5244 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3376,Z7586,Z3376,Z3376⟩⟩,⟨⟨Z890,(R Z4659 u112 112),Z890,Z890⟩,⟨Z1712,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1712,Z1712⟩,⟨(R u53 Z2731 53),(R Z6893 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3599⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1115,Z1115⟩,⟨(R u110 Z1967 110),Z6066,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u57 Z2918 57),(R Z7139 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4134,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u47 47),Z6378,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7412,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z654,(R (R (R Z4440 u32 32) u96 96) u109 109),Z654,Z654⟩,⟨Z1498,(R (R Z5348 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2613,(R Z6737 u74 74),Z2613,Z2613⟩,⟨Z3430,Z7810,Z3430,Z3430⟩⟩,⟨⟨Z938,Z4714,Z938,Z938⟩,⟨Z1782,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z6922,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u91 91),(R (R Z4739 u78 78) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1796,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1796,Z1796⟩,⟨(R u53 Z2756 53),Z6933,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3880,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1120,(R Z4845 u78 78),Z1120,Z1120⟩,⟨Z1984,Z6082,Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z7178,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4142,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z4990 u32 32) u79 79) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u111 Z2222 111),Z6410,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7424,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4452 u32 32) u96 96),Z663,Z663⟩,⟨Z1507,Z5409,Z1507,Z1507⟩,⟨Z2649,(R Z6743 u74 74),Z2649,Z2649⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z4763 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),Z5698,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2788 117),Z6983,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3994 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R (R Z4881 u78 78) u109 109),Z1146,Z1146⟩,⟨Z2026,(R Z6150 u74 74),Z2026,Z2026⟩,⟨(R u57 Z2950 57),Z7205,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4206,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5102 u32 32) u96 96),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u106 Z2271 106),Z6486,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u111 Z3256 111),Z7455,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R Z728 u47 47),Z4512,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5494 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2680,Z6785,Z2680,Z2680⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),Z5854,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2844 117),(R Z7069 u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z281,(R Z4028 u78 78),Z281,Z281⟩,⟨Z1179,(R Z4903 u78 78),Z1179,Z1179⟩,⟨Z2066,Z6254,Z2066,Z2066⟩,⟨(R u121 Z3027 121),Z7296,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4298,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1436,(R Z5210 u91 91),Z1436,Z1436⟩,⟨(R (R u111 (R (R Z2450 u79 79) u109 109) 111) u112 112),Z6578,(R (R u111 (R (R Z2450 u79 79) u109 109) 111) u112 112),(R (R u111 (R (R Z2450 u79 79) u109 109) 111) u112 112)⟩,⟨Z3337,Z7516,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z843 65),(R Z4638 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5568 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2714,Z6839,Z2714,Z2714⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,(R Z4825 u78 78),Z1098,Z1098⟩,⟨(R Z1950 u46 46),Z6006,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u128 Z2896 128),(R Z7098 u74 74),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1224,(R (R (R Z4959 u79 79) u91 91) u112 112),Z1224,Z1224⟩,⟨(R u121 Z2123 121),Z6322,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z3095 128),Z7353,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z603,Z4386,Z603,Z603⟩,⟨Z1476,Z5264,Z1476,Z1476⟩,⟨Z2576,Z6715,Z2576,Z2576⟩,⟨Z3390,Z7643,Z3390,Z3390⟩⟩,⟨⟨Z901,Z4678,Z901,Z901⟩,⟨(R Z1738 u42 42),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2738 117),Z6905,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z969 u91 91),(R (R Z4745 u78 78) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1808,(R (R Z5642 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u53 Z2760 53),Z6937,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z175,Z3884,Z175,Z175⟩,⟨Z1124,(R Z4854 u78 78),Z1124,Z1124⟩,⟨(R u111 Z2005 111),(R Z6110 u74 74),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u121 Z2936 121),Z7188,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,(R Z4162 u112 112),Z387,Z387⟩,⟨Z1302,(R Z5008 u79 79),Z1302,Z1302⟩,⟨(R u111 Z2232 111),Z6422,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u110 Z3204 110),Z7432,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4459 u32 32) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1517,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1517,Z1517⟩,⟨Z2665,Z6755,Z2665,Z2665⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z5722,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2809 53),(R Z7038 u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z248,(R (R (R Z4000 u32 32) u78 78) u96 96),Z248,Z248⟩,⟨Z1157,(R (R Z4886 u78 78) u112 112),Z1157,Z1157⟩,⟨Z2038,Z6190,Z2038,Z2038⟩,⟨Z2999,Z7228,Z2999,Z2999⟩⟩,⟨⟨Z503,(R Z4226 u112 112),Z503,Z503⟩,⟨Z1349,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1349,Z1349⟩,⟨(R Z2293 u112 112),Z6506,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u128 Z3295 128),Z7466,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z771,Z4529,Z771,Z771⟩,⟨Z1564,(R Z5506 u91 91),Z1564,Z1564⟩,⟨Z2691,Z6791,Z2691,Z2691⟩,Z3545⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1907 117),(R Z5958 u74 74),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2848 117),(R Z7073 u74 74),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z302,(R Z4038 u78 78),Z302,Z302⟩,⟨Z1186,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1186,Z1186⟩,⟨(R Z2078 u112 112),Z6270,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3039 121),Z7300,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4326 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1444 u91 91),(R (R Z5236 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6596,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3352,Z7529,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z854 65),(R Z4650 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R (R Z5589 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2718,Z6848,Z2718,Z2718⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3862,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1104,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z1104,Z1104⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨(R u128 Z2903 128),(R Z7123 u74 74),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4114 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1232 u96 96),(R (R (R Z4966 u32 32) u79 79) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6350,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3102 u122 122),Z7399,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4406,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1484,(R (R Z5327 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2585,Z6722,Z2585,Z2585⟩,⟨Z3417,Z7691,Z3417,Z3417⟩⟩,⟨⟨Z913,Z4690,Z913,Z913⟩,⟨(R u106 Z1749 106),(R (R Z5623 u32 32) u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2743 117),Z6910,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R (R Z4749 u78 78) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,(R (R Z5647 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u117 Z2780 117),Z6944,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3954,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1128,(R (R Z4869 u78 78) u112 112),Z1128,Z1128⟩,⟨(R u111 Z2011 111),(R Z6126 u74 74),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u121 Z2940 121),Z7192,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4175,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1312,(R Z5043 u79 79),Z1312,Z1312⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨(R (R Z3234 u47 47) u64 64),Z7438,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z710,(R (R Z4466 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1521 u32 32),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2670,Z6770,Z2670,Z2670⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z4787 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),Z5744,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),(R Z7053 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z254,(R Z4014 u78 78),Z254,Z254⟩,⟨Z1163,(R Z4891 u78 78),Z1163,Z1163⟩,⟨Z2050,Z6210,Z2050,Z2050⟩,⟨(R u57 Z3003 57),Z7242,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z517,Z4252,Z517,Z517⟩,⟨Z1367,(R (R Z5125 u32 32) u96 96),Z1367,Z1367⟩,⟨(R (R Z2319 u46 46) u47 47),Z6526,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u128 (R (R Z3314 u96 96) u112 112) 128),Z7481,(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4552,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1568,(R (R Z5516 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2699,Z6806,Z2699,Z2699⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z4810 u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨Z2878,(R Z7080 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z323,(R Z4042 u78 78),Z323,Z323⟩,⟨(R Z1203 u32 32),(R Z4938 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2082 u112 112),Z6298,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3072,Z7310,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z577 68),(R Z4346 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1449,(R (R Z5241 u32 32) u96 96),Z1449,Z1449⟩,⟨(R (R Z2479 u47 47) u64 64),Z6622,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3359,Z7578,Z3359,Z3359⟩⟩,⟨⟨Z885,(R Z4656 u112 112),Z885,Z885⟩,⟨(R u65 Z1700 65),(R (R Z5595 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),(R Z6888 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1110,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1110,Z1110⟩,⟨(R u110 Z1964 110),Z6050,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u57 Z2914 57),(R Z7132 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4126,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,Z6366,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7405,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4426 u32 32) u96 96),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1495,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1495,Z1495⟩,⟨Z2609,(R Z6734 u74 74),Z2609,Z2609⟩,⟨Z3425,Z7743,Z3425,Z3425⟩⟩,⟨⟨Z917,Z4697,Z917,Z917⟩,⟨Z1765,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1765,Z1765⟩,⟨(R u117 Z2748 117),Z6919,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R Z4754 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R (R Z5652 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),Z6965,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3986 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,(R Z4874 u78 78),Z1134,Z1134⟩,⟨(R u111 Z2018 111),(R Z6138 u74 74),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2944 121),Z7196,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4198,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R Z5080 u109 109),Z1325,Z1325⟩,⟨Z2261,Z6462,Z2261,Z2261⟩,⟨(R u128 Z3244 128),Z7447,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z717,Z4490,Z717,Z717⟩,⟨Z1535,(R Z5462 u91 91),Z1535,Z1535⟩,⟨Z2675,Z6781,Z2675,Z2675⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3784,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4794 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),(R Z5838 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2834 117),(R Z7059 u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4023 u78 78) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1172,(R Z4895 u78 78),Z1172,Z1172⟩,⟨Z2056,Z6238,Z2056,Z2056⟩,⟨(R u57 Z3013 57),Z7263,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4270,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1418,Z5183,Z1418,Z1418⟩,⟨(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),Z6562,(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112)⟩,⟨Z3321,Z7502,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4606,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1572,Z5521,Z1572,Z1572⟩,⟨Z2706,Z6819,Z2706,Z2706⟩,Z3569⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3833,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1087,(R (R Z4819 u78 78) u112 112),Z1087,Z1087⟩,⟨(R Z1945 u46 46),Z5990,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u128 Z2890 128),(R Z7089 u74 74),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4060 u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1211,(R Z4946 u79 79),Z1211,Z1211⟩,⟨(R u57 Z2102 57),Z6312,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3077 u64 64),Z7334,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4368 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,(R (R Z5245 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6654,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3378,Z7588,Z3378,Z3378⟩⟩,⟨⟨Z892,(R Z4666 u112 112),Z892,Z892⟩,⟨Z1718,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1718,Z1718⟩,⟨(R u53 Z2732 53),(R Z6894 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3876,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1116,(R Z4838 u78 78),Z1116,Z1116⟩,⟨(R u110 Z1968 110),Z6070,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2920 57),(R Z7143 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4137 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2215 u47 47),Z6382,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3158,Z7413,Z3158,Z3158⟩⟩,⟨⟨Z655,(R (R (R Z4442 u32 32) u96 96) u112 112),Z655,Z655⟩,⟨Z1499,(R (R Z5349 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2623,(R Z6738 u74 74),Z2623,Z2623⟩,⟨Z3456,Z7825,Z3456,Z3456⟩⟩,⟨⟨Z940,Z4722,Z940,Z940⟩,⟨Z1787,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1787,Z1787⟩,⟨(R u117 Z2752 117),Z6923,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z966,(R (R Z4742 u78 78) u79 79),Z966,Z966⟩,⟨Z1802,(R (R Z5638 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u53 Z2757 53),Z6934,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3881,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1121,(R Z4846 u78 78),Z1121,Z1121⟩,⟨(R Z1998 u47 47),Z6094,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2928 57),Z7179,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4146,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,(R Z4991 u79 79),Z1288,Z1288⟩,⟨Z2224,Z6414,Z2224,Z2224⟩,⟨(R Z3183 u46 46),Z7425,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z664,(R (R Z4454 u32 32) u96 96),Z664,Z664⟩,⟨Z1508,Z5417,Z1508,Z1508⟩,⟨Z2658,(R Z6746 u74 74),Z2658,Z2658⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R Z4764 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),Z5699,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2789 117),Z6992,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R (R Z4883 u78 78) u112 112),Z1151,Z1151⟩,⟨Z2030,(R Z6162 u74 74),Z2030,Z2030⟩,⟨(R u57 Z2951 57),Z7213,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z465 u42 42),Z4210,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z5115 u32 32) u96 96),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2276,Z6494,Z2276,Z2276⟩,⟨(R u111 Z3257 111),Z7459,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R Z730 u47 47),Z4518,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5495 u91 91),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2681,Z6786,Z2681,Z2681⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3800,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4802 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),Z5865,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2845 117),(R Z7070 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z289,(R Z4031 u78 78),Z289,Z289⟩,⟨Z1180,(R Z4905 u79 79),Z1180,Z1180⟩,⟨Z2068,Z6262,Z2068,Z2068⟩,⟨(R u121 Z3028 121),Z7297,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4314 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5219 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R u111 (R (R Z2451 u79 79) u109 109) 111) u112 112),Z6580,(R (R u111 (R (R Z2451 u79 79) u109 109) 111) u112 112),(R (R u111 (R (R Z2451 u79 79) u109 109) 111) u112 112)⟩,⟨Z3339,Z7520,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z845 65),(R Z4642 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5571 u112 112),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2715,Z6842,Z2715,Z2715⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3859,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1100,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨(R u110 Z1952 110),Z6010,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2897,(R Z7108 u74 74),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z340 4),(R Z4074 u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1229 u96 96),(R (R Z4960 u79 79) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2125 121),Z6326,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z3096 128),Z7354,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z609,(R Z4390 u109 109),Z609,Z609⟩,⟨Z1478,(R Z5313 u91 91),Z1478,Z1478⟩,⟨Z2581,Z6716,Z2581,Z2581⟩,⟨Z3412,Z7661,Z3412,Z3412⟩⟩,⟨⟨Z905,Z4681,Z905,Z905⟩,⟨(R u106 Z1743 106),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2740 117),Z6906,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R (R Z4746 u78 78) u79 79),Z970,Z970⟩,⟨Z1813,(R (R Z5643 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u53 Z2761 53),Z6938,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3885,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,(R Z4855 u78 78),Z1125,Z1125⟩,⟨Z2007,(R Z6114 u74 74),Z2007,Z2007⟩,⟨(R u121 Z2937 121),Z7189,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4164 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,(R (R (R Z5029 u79 79) u109 109) u112 112),Z1305,Z1305⟩,⟨(R u111 Z2233 111),Z6425,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3211,Z7434,Z3211,Z3211⟩⟩,⟨⟨Z706,(R (R Z4462 u32 32) u96 96),Z706,Z706⟩,⟨Z1518,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1518,Z1518⟩,⟨Z2666,Z6764,Z2666,Z2666⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R Z4780 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z5739,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2810 53),(R Z7042 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z249,(R Z4002 u78 78),Z249,Z249⟩,⟨Z1158,(R (R Z4887 u78 78) u112 112),Z1158,Z1158⟩,⟨Z2044,Z6198,Z2044,Z2044⟩,⟨(R u57 Z3000 57),Z7229,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z512,Z4230,Z512,Z512⟩,⟨Z1358,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1358,Z1358⟩,⟨Z2313,Z6510,Z2313,Z2313⟩,⟨(R u128 Z3301 128),Z7472,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R Z779 u32 32),Z4538,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1565,(R (R Z5509 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2693,Z6795,Z2693,Z2693⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3809,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4807 u78 78) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),Z5962,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2859,(R Z7074 u74 74),Z2859,Z2859⟩⟩,⟨⟨Z303,(R Z4039 u78 78),Z303,Z303⟩,⟨Z1189,(R Z4925 u79 79),Z1189,Z1189⟩,⟨Z2079,Z6274,Z2079,Z2079⟩,⟨(R Z3050 u91 91),Z7301,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4334 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5238 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6602,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3353,Z7567,Z3353,Z3353⟩⟩,⟨⟨Z859,(R Z4651 u112 112),Z859,Z859⟩,⟨(R u65 Z1689 65),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),Z6854,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3863,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1105,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z1105,Z1105⟩,⟨(R u110 Z1959 110),Z6038,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2904,(R Z7126 u74 74),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z347 4),(R Z4118 u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1233 u96 96),(R (R Z4972 u79 79) u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6354,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7400,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4410,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1485,Z5339,Z1485,Z1485⟩,⟨Z2602,Z6725,Z2602,Z2602⟩,⟨Z3418,Z7695,Z3418,Z3418⟩⟩,⟨⟨Z914,Z4692,Z914,Z914⟩,⟨Z1750,(R (R Z5624 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u117 Z2744 117),Z6911,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R (R Z4750 u78 78) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,(R (R Z5648 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u117 Z2781 117),Z6960,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3976 u78 78) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,(R Z4870 u78 78),Z1129,Z1129⟩,⟨(R u111 Z2012 111),(R Z6130 u74 74),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z2941 121),Z7193,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4188,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1313,(R (R Z5060 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2247,Z6450,Z2247,Z2247⟩,⟨(R (R Z3235 u47 47) u64 64),Z7439,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z711,(R (R Z4467 u32 32) u96 96),Z711,Z711⟩,⟨(R Z1526 u32 32),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2671,Z6773,Z2671,Z2671⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R Z4791 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R (R Z5817 u109 109) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2821 53),(R Z7056 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z258,(R Z4016 u78 78),Z258,Z258⟩,⟨Z1164,(R Z4892 u78 78),Z1164,Z1164⟩,⟨Z2052,Z6214,Z2052,Z2052⟩,⟨(R u57 Z3010 57),Z7243,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4254 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1394,(R (R Z5126 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2320 u46 46),Z6538,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),Z7490,(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4590 u109 109),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1569,(R (R Z5517 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2701,Z6807,Z2701,Z2701⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,(R (R Z4811 u78 78) u91 91),Z1070,Z1070⟩,⟨Z1928,Z5978,Z1928,Z1928⟩,⟨(R Z2880 u64 64),(R Z7083 u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4043 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1205,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1205,Z1205⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨(R Z3073 u64 64),Z7321,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4354 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1450,(R (R Z5242 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6630,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,Z7580,Z3373,Z3373⟩⟩,⟨⟨Z887,(R Z4657 u112 112),Z887,Z887⟩,⟨(R u65 Z1703 65),(R (R Z5596 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2728 53),(R Z6891 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨(R u110 Z1965 110),Z6054,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2916 57),(R Z7135 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4127,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2197,Z6370,Z2197,Z2197⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7409,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4434 u32 32) u96 96),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1496,(R (R Z5346 u32 32) u96 96),Z1496,Z1496⟩,⟨(R Z2610 u122 122),(R Z6735 u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3427,Z7803,Z3427,Z3427⟩⟩,⟨⟨Z928,Z4702,Z928,Z928⟩,⟨Z1770,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1770,Z1770⟩,⟨(R u117 Z2749 117),Z6920,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z5657,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),Z6972,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3987 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1135,Z1135⟩,⟨(R u111 Z2020 111),(R Z6140 u74 74),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7197,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4201 u32 32) u96 96),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1336 u122 122),Z5082,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2264 u42 42),Z6466,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u128 (R u111 Z3245 111) 128),Z7448,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨Z719,Z4498,Z719,Z719⟩,⟨Z1544,(R Z5479 u91 91),Z1544,Z1544⟩,⟨Z2677,Z6782,Z2677,Z2677⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4795 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1864 68),(R Z5839 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2835 117),(R Z7060 u74 74),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4025 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1176,(R Z4896 u78 78),Z1176,Z1176⟩,⟨Z2059,Z6242,Z2059,Z2059⟩,⟨(R u57 Z3014 57),Z7265,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,(R Z4282 u109 109),Z546,Z546⟩,⟨(R Z1419 u32 32),(R Z5193 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2444 111),Z6570,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3323,Z7503,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4614,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1573,(R Z5525 u112 112),Z1573,Z1573⟩,⟨Z2709,Z6820,Z2709,Z2709⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3837,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1088,(R Z4820 u78 78),Z1088,Z1088⟩,⟨(R Z1946 u46 46),Z5994,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2891,(R Z7093 u74 74),Z2891,Z2891⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4069 u32 32) u79 79) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1212,(R Z4950 u79 79),Z1212,Z1212⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6314,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3078 u64 64),Z7343,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4370 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,(R (R Z5246 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6666,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3382,Z7599,Z3382,Z3382⟩⟩,⟨⟨Z895,(R Z4669 u112 112),Z895,Z895⟩,⟨(R Z1734 u42 42),(R (R Z5604 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2735 53),Z6901,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3877,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1117,(R (R Z4842 u78 78) u112 112),Z1117,Z1117⟩,⟨(R u110 Z1970 110),Z6074,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2921 57),(R Z7145 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4138 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2216 111),Z6394,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7417,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z657,(R (R (R Z4444 u32 32) u96 96) u112 112),Z657,Z657⟩,⟨Z1500,(R (R Z5350 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2634,(R Z6739 u74 74),Z2634,Z2634⟩,⟨Z3460,Z7835,Z3460,Z3460⟩⟩,⟨⟨Z941,(R (R (R Z4736 u78 78) u79 79) u91 91),Z941,Z941⟩,⟨Z1788,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1788,Z1788⟩,⟨Z2753,Z6925,Z2753,Z2753⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u91 91),(R (R (R Z4743 u78 78) u79 79) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1803,(R (R Z5640 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u53 Z2758 53),Z6935,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3882,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1122,(R Z4848 u78 78),Z1122,Z1122⟩,⟨Z2000,(R Z6102 u74 74),Z2000,Z2000⟩,⟨(R u57 Z2929 57),Z7181,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4154,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,(R Z4998 u79 79),Z1299,Z1299⟩,⟨(R u111 Z2226 111),Z6416,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u128 (R u110 Z3198 110) 128),Z7426,(R u128 (R u110 Z3198 110) 128),(R u128 (R u110 Z3198 110) 128)⟩⟩,⟨⟨Z666,(R (R Z4456 u32 32) u96 96),Z666,Z666⟩,⟨Z1509,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1509,Z1509⟩,⟨Z2660,Z6748,Z2660,Z2660⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R Z4765 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z5719,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),Z7003,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z225,(R (R (R Z3998 u32 32) u78 78) u96 96),Z225,Z225⟩,⟨Z1153,(R (R Z4884 u78 78) u112 112),Z1153,Z1153⟩,⟨Z2032,Z6170,Z2032,Z2032⟩,⟨(R u57 Z2953 57),Z7217,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4218,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1346,(R (R Z5116 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u106 Z2282 106),Z6498,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u128 Z3291 128),Z7461,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z758,Z4520,Z758,Z758⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5501 u91 91),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2683,Z6787,Z2683,Z2683⟩,Z3542⟩⟩,⟨⟨⟨Z88,Z3801,Z88,Z88⟩,⟨(R u117 Z1056 117),(R (R Z4804 u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),Z5923,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2846 117),(R Z7071 u74 74),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z291,(R Z4032 u78 78),Z291,Z291⟩,⟨Z1181,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1181,Z1181⟩,⟨Z2072,Z6266,Z2072,Z2072⟩,⟨(R u121 Z3036 121),Z7298,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5222 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u112 112),Z6584,(R (R u111 (R Z2452 u79 79) 111) u112 112),(R (R u111 (R Z2452 u79 79) 111) u112 112)⟩,⟨Z3341,Z7522,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z849 65),(R Z4648 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5586,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2716,Z6843,Z2716,Z2716⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3860,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1101,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1101,Z1101⟩,⟨Z1954,Z6022,Z1954,Z1954⟩,⟨(R u128 Z2899 128),(R Z7118 u74 74),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4100 u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1230 u96 96),(R (R Z4961 u79 79) u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6330,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u128 Z3097 128),Z7356,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z615,(R Z4394 u112 112),Z615,Z615⟩,⟨Z1479,(R Z5322 u91 91),Z1479,Z1479⟩,⟨Z2582,Z6718,Z2582,Z2582⟩,⟨Z3413,Z7662,Z3413,Z3413⟩⟩,⟨⟨Z908,Z4682,Z908,Z908⟩,⟨Z1744,(R (R Z5619 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u117 Z2741 117),Z6907,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z4747 u78 78) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R (R Z5644 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u53 Z2762 53),Z6939,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3886,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1126,(R Z4856 u78 78),Z1126,Z1126⟩,⟨(R u111 Z2008 111),(R Z6118 u74 74),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u121 Z2938 121),Z7190,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4166,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1310,(R (R Z5038 u79 79) u112 112),Z1310,Z1310⟩,⟨(R u111 Z2234 111),Z6426,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7435,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z707,(R (R Z4464 u32 32) u96 96),Z707,Z707⟩,⟨Z1519,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1519,Z1519⟩,⟨Z2667,Z6768,Z2667,Z2667⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5740,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R Z7044 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z250,(R Z4006 u78 78),Z250,Z250⟩,⟨Z1160,(R Z4889 u78 78),Z1160,Z1160⟩,⟨Z2045,Z6202,Z2045,Z2045⟩,⟨(R u57 Z3001 57),Z7238,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z514,Z4238,Z514,Z514⟩,⟨Z1363,(R (R Z5121 u32 32) u96 96),Z1363,Z1363⟩,⟨(R (R Z2316 u46 46) u47 47),Z6513,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u128 (R Z3311 u112 112) 128),Z7474,(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨Z780,Z4542,Z780,Z780⟩,⟨Z1566,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1566,Z1566⟩,⟨Z2694,Z6796,Z2694,Z2694⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4808 u78 78) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1913 117),Z5966,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2866,(R Z7076 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z304,(R Z4040 u78 78),Z304,Z304⟩,⟨Z1192,(R Z4934 u79 79),Z1192,Z1192⟩,⟨(R Z2080 u112 112),Z6286,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3052,Z7302,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4338 u91 91) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1446 u96 96),(R (R (R Z5239 u32 32) u96 96) u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6606,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3355,Z7568,Z3355,Z3355⟩⟩,⟨⟨Z864,(R Z4654 u112 112),Z864,Z864⟩,⟨(R u65 Z1692 65),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),(R Z6884 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3864,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1107,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1107,Z1107⟩,⟨(R u110 Z1961 110),Z6042,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u128 Z2905 128),(R Z7128 u74 74),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4120 u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1234 u96 96),(R (R (R Z4979 u32 32) u79 79) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6358,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7401,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4420,(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1487,(R (R Z5341 u32 32) u96 96),Z1487,Z1487⟩,⟨(R Z2607 u122 122),(R Z6732 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3422,Z7699,Z3422,Z3422⟩⟩,⟨⟨Z915,Z4693,Z915,Z915⟩,⟨(R u106 Z1755 106),(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2745 117),Z6915,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3730,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R Z4752 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R (R Z5649 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),Z6961,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3978 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1130,(R Z4871 u78 78),Z1130,Z1130⟩,⟨Z2013,(R Z6134 u74 74),Z2013,Z2013⟩,⟨(R u121 Z2942 121),Z7194,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4190,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1315,(R Z5073 u91 91),Z1315,Z1315⟩,⟨Z2248,Z6454,Z2248,Z2248⟩,⟨(R Z3237 u47 47),Z7442,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z713,(R (R Z4468 u32 32) u96 96),Z713,Z713⟩,⟨Z1531,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1531,Z1531⟩,⟨Z2672,Z6779,Z2672,Z2672⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨Z1018,(R (R Z4792 u78 78) u112 112),Z1018,Z1018⟩,⟨(R u68 Z1860 68),(R (R Z5818 u109 109) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2822 53),(R Z7057 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z264,(R (R Z4018 u78 78) u109 109),Z264,Z264⟩,⟨Z1165,(R Z4893 u78 78),Z1165,Z1165⟩,⟨Z2053,Z6226,Z2053,Z2053⟩,⟨(R u57 Z3011 57),Z7248,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4262 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1398,Z5159,Z1398,Z1398⟩,⟨(R Z2321 u47 47),Z6546,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 (R (R Z3316 u96 96) u112 112) 128),Z7491,(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R Z4594 u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1570,(R (R Z5519 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2703,Z6808,Z2703,Z2703⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R (R Z4812 u78 78) u91 91),Z1076,Z1076⟩,⟨Z1931,Z5982,Z1931,Z1931⟩,⟨(R Z2881 u64 64),(R Z7085 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4044 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1207 u32 32),(R Z4943 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),Z6306,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3074 u64 64),Z7323,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4358 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,(R (R Z5243 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6634,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,Z7582,Z3375,Z3375⟩⟩,⟨⟨Z888,(R Z4658 u112 112),Z888,Z888⟩,⟨Z1706,(R (R Z5597 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u53 Z2729 53),(R Z6892 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨Z1966,Z6058,Z1966,Z1966⟩,⟨(R u57 Z2917 57),(R Z7137 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4130 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z4984 u32 32) u79 79) u96 96) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6374,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7411,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z653,(R (R (R Z4438 u32 32) u96 96) u109 109),Z653,Z653⟩,⟨Z1497,(R (R Z5347 u32 32) u96 96),Z1497,Z1497⟩,⟨(R Z2611 u122 122),(R Z6736 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3428,Z7806,Z3428,Z3428⟩⟩,⟨⟨Z935,Z4708,Z935,Z935⟩,⟨Z1773,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1773,Z1773⟩,⟨(R u117 Z2750 117),Z6921,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z4757 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z5660,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),Z6973,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3988 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1136,(R (R Z4879 u78 78) u109 109),Z1136,Z1136⟩,⟨(R u111 Z2021 111),(R Z6142 u74 74),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2947 57),Z7200,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z461,(R (R Z4202 u32 32) u96 96),Z461,Z461⟩,⟨(R (R Z1337 u74 74) u122 122),Z5086,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R Z2266 u42 42),Z6470,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u128 Z3246 128),Z7451,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z722,Z4502,Z722,Z722⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5490 u91 91) u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2678,Z6783,Z2678,Z2678⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3794,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4796 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R Z5843 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2836 117),(R Z7062 u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4026 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1177,(R Z4898 u78 78),Z1177,Z1177⟩,⟨Z2060,Z6246,Z2060,Z2060⟩,⟨(R u57 Z3015 57),Z7294,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4286 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),(R (R Z5195 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R u111 (R Z2448 u109 109) 111) u112 112),Z6574,(R (R u111 (R Z2448 u109 109) 111) u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112)⟩,⟨Z3327,Z7510,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z814 1),Z4620,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,(R Z5535 u112 112),Z1594,Z1594⟩,⟨Z2710,Z6823,Z2710,Z2710⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3840,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1090,(R Z4823 u78 78),Z1090,Z1090⟩,⟨(R Z1948 u46 46),Z5998,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u128 Z2893 128),(R Z7096 u74 74),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z334,(R (R (R Z4070 u32 32) u79 79) u96 96),Z334,Z334⟩,⟨Z1218,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),Z1218,Z1218⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6316,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u128 Z3084 128),Z7344,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z599,Z4374,Z599,Z599⟩,⟨Z1473,Z5262,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6682,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3384,Z7633,Z3384,Z3384⟩⟩,⟨⟨Z897,Z4674,Z897,Z897⟩,⟨Z1735,(R (R Z5605 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u53 Z2736 53),Z6902,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,(R Z4843 u78 78),Z1118,Z1118⟩,⟨Z1973,Z6077,Z1973,Z1973⟩,⟨(R u57 Z2922 57),Z7173,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4139 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2220 111),Z6402,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3180 u64 64),Z7421,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z658,(R (R Z4446 u32 32) u96 96),Z658,Z658⟩,⟨Z1505,(R (R Z5351 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2635,(R Z6740 u74 74),Z2635,Z2635⟩,Z3467⟩,⟨⟨Z942,(R (R Z4737 u78 78) u79 79),Z942,Z942⟩,⟨Z1789,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1789,Z1789⟩,⟨(R u53 Z2754 53),Z6926,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29048 ok29048)
