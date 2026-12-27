import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s29971 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 140750642462788) (lf 90117)) (node (lf 3825541159) (lf 139646433132572) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 139653412798566) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484325) (lf 1153022669072302092) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885787659) (lf 963857187447488519) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 8486421095098641645598) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8265082710607389065360) (lf 9371909873022863589454) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1108019663920054450) (lf 990869989656068110) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1237139) (lf 17046757502) (lf 1237139) (lf 1237139)) (node (lf 8120639529) (lf 9371954890327439704108) (lf 8120639529) (lf 8120639529)) (node (lf 1728715) (lf 124807187431444) (lf 1728715) (lf 1728715)) (node (lf 140754603131118) (lf 855766398881218582) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 6375858207) (lf 94563637493788) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 7896044232040197341236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8707908163813707907236) (lf 140752723623998) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359035) (lf 7231979461982978293816) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3375485) (lf 140753058463838) (lf 1204359)) (node (lf 15637815465) (lf 1135033558256893980) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 963872580610719802) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958063) (lf 7969876222341210996748) (lf 1958063) (lf 1958063))) (node (node (lf 81000833945388945089052676) (lf 1026915281966759980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 8265105202209998159902) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51132995510293) (lf 123153356161108) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 7010555462912068419604) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 963883579015348302) (lf 1237015) (lf 1237015)) (node (lf 12685107371) (lf 11677925422) (lf 12685107371) (lf 12685107371)) (node (lf 139103322218701) (lf 1022435872735952918) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178761) (lf 7231952429390097743908) (lf 3178761) (lf 3178761))) (node (node (lf 10625756948515482959888) (lf 98961684070428) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 127007486189767) (lf 117660227125306) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076843046387410583718) (lf 1044959922079203408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227975) (lf 990893079400251448) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 94566925828124) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 7895990176750040891422) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 8486430127586663841868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248919729) (lf 6124994650483552600078) (lf 17248919729) (lf 17248919729))) (node (node (lf 113811198713999) (lf 12080685108) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959857203) (lf 1144001175227400222) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 8486529217773582450784) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496542763149099064) (lf 103364025892884) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 204821) (lf 1135024762163740679) (lf 204821) (lf 204821)) (node (lf 8523341883) (lf 9371864819434403758126) (lf 8523341883) (lf 8523341883)) (node (lf 6510338137) (lf 1022431475763118118) (lf 6510338137) (lf 6510338137)) (node (lf 3227925) (lf 8117396151526836600880) (lf 3227925) (lf 3227925))) (node (node (lf 88255274378863047984037892) (lf 17046683676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 13825114190) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 7305550241306580729868) (lf 909421) (lf 909421)) (node (lf 3539285) (lf 140750777450566) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1253511) (lf 126452763508764) (lf 1253511) (lf 1253511)) (node (lf 103915728511117) (lf 117658348077086) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523155985) (lf 9298167931624653324364) (lf 44535523155985) (lf 44535523155985)) (node (lf 974931) (lf 846777894545326094) (lf 974931) (lf 974931))) (node (node (lf 401425) (lf 1089620) (lf 401425) (lf 401425)) (node (lf 103916265447589) (lf 837764094328520748) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769431) (lf 1022425976460066828) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664527037) (lf 140747421237268) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302667) (lf 810734797835190300) (lf 1302667) (lf 1302667)) (node (lf 4228325425) (lf 1026916380605972526) (lf 4228325425) (lf 4228325425)) (node (lf 843875) (lf 1022425979412856888) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 1153029268558086192) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 112158239719452) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 125358687682646) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 1153003977374351372) (lf 1958059) (lf 1958059)) (node (lf 3514795) (lf 936853182406590526) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3424627) (lf 140750776680518) (lf 286727)) (node (lf 7046766629) (lf 117655797940252) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 7600977394952135344186) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 972880883000999948) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476770955) (lf 1026907583170199557) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510351) (lf 927828390294700062) (lf 97318524510351) (lf 97318524510351)) (node (lf 5704933395) (lf 9298194954321929224270) (lf 5704933395) (lf 5704933395)) (node (lf 8121131093) (lf 846759203250028564) (lf 8121131093) (lf 8121131093))) (node (node (lf 1728659) (lf 1008908580172857402) (lf 1728659) (lf 1728659)) (node (lf 12416614568) (lf 7527082325669036064814) (lf 12416614568) (lf 12416614568)) (node (lf 68725987057749) (lf 1022431474555158548) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249067261) (lf 936831192174034966) (lf 17249067261) (lf 17249067261))) (node (node (lf 10671546511) (lf 1144008871808172060) (lf 10671546511) (lf 10671546511)) (node (lf 125907840344261) (lf 9371864822732938641460) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 1022438074846249028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 855785090578890808) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 94568603549726) (lf 3959791659) (lf 3959791659)) (node (lf 8707800064226900869260) (lf 963872582892437562) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 891789698342109196) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552868493) (lf 94566926450732) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 9298122870339612098590) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 138546787582036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800679) (lf 846777894947979284) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777031044749778950) (lf 1144027563506122759) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 103916399665325) (lf 7600896323561772761134) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690001951) (lf 1022418281489170468) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293449) (lf 140750106165284) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 98964099989532) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 12483231802) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 124809066037336) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457357) (lf 882809993186279486) (lf 3457357) (lf 3457357)))) (node (node (node (lf 122887) (lf 1089564) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 783713204634501150) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 963882476215369804) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638077617) (lf 7674521152677973508110) (lf 15638077617) (lf 15638077617))) (node (node (lf 6420178585566483398790) (lf 1008905281503756340) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 98967589650476) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1144037459111116896) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 8117423157731438084116) (lf 2072701) (lf 2072701))) (node (node (lf 729113) (lf 1035951068523839584) (lf 729113) (lf 729113)) (node (lf 69823216705583) (lf 9298086850338686091310) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288977) (lf 1022418282294476848) (lf 6510288977) (lf 6510288977)) (node (lf 3211543) (lf 882808892869345328) (lf 3211543) (lf 3211543))) (node (node (lf 99517145063587) (lf 963872580610506780) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047094345) (lf 126457662455886) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 639588119208902668) (lf 909411) (lf 909411)) (node (lf 3473751) (lf 140751448539216) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253509) (lf 8053293063) (lf 1253509) (lf 1253509)) (node (lf 130303739076749) (lf 10604183582) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632368042000) (lf 9371981929517390020684) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 140750105985038) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 15033491552) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 8265060173910305767468) (lf 134702591025317) (lf 134702591025317)) (node (lf 103971162662587912732344344) (lf 124803965763596) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153060609204256956) (lf 792716004097916950) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 102265185779850) (lf 927828389891653660) (lf 102265185779850) (lf 102265185779850)) (node (lf 175926021652528) (lf 1144009971320422446) (lf 175926021652528) (lf 175926021652528)) (node (lf 1859747) (lf 1022438074040942648) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 990888681353740336) (lf 3309863) (lf 3309863))) (node (node (lf 10847144904496058220550) (lf 963883575726948380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679563) (lf 139652339056726) (lf 1679563) (lf 1679563)) (node (lf 1071986468854513834) (lf 846767998806310924) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3457381) (lf 990896377935134782) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 1153040265822011472) (lf 548875)) (node (lf 11342766245) (lf 1035951066443415580) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082829) (lf 8412634134196832010298) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 140750105968652) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 1134993975837704197) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 927828392710619166) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728707) (lf 1008923970718318676) (lf 1728707) (lf 1728707)) (node (lf 8389566517) (lf 1153003977911222292) (lf 8389566517) (lf 8389566517))) (node (node (lf 83418980732527781374738436) (lf 102262634921991) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 102266258800686) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 1044959918052671508) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304291885280) (lf 1044917583902130198) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 253981) (lf 963865983540641820) (lf 253981) (lf 253981)) (node (lf 1026932878448541828) (lf 8412724202890844700724) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 1022431477910601798) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408193) (lf 882806688343162936) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 8264916051025648255006) (lf 11745468587) (lf 11745468587)) (node (lf 52232238784583) (lf 1008908579166224442) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040927441) (lf 1153040261258608652) (lf 16040927441) (lf 16040927441))) (node (node (lf 918828891447050372) (lf 927837189810274350) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 9371954882630858309662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 1008923972329013334) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 8117396136133673811988) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 8053751813) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916332548268) (lf 837765196256067630) (lf 103916332548268) (lf 103916332548268)) (node (lf 52232641437727) (lf 1022435873675477028) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260685) (lf 846777896155938854) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 13825064988) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 13690896460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 1044959922884509788) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211601) (lf 990896384243367998) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1171591) (lf 5637373957) (lf 1171591) (lf 1171591)) (node (lf 97318390292645) (lf 7896017198347805163550) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405532684431) (lf 1135019264605585484) (lf 131405532684431) (lf 131405532684431)) (node (lf 1071986469257216176) (lf 1153003977508569102) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 7600842271574514024582) (lf 98964972961844) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339638579221) (lf 11543412780) (lf 31339638579221) (lf 31339638579221)) (node (lf 972895731106496662) (lf 1022398488668962828) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1711436586065690716) (lf 8117450179329202356244) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14563877015) (lf 1144037459580928096) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866543) (lf 1135002771931168814) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345474257) (lf 1022431476434206768) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490077) (lf 103365904941104) (lf 3490077) (lf 3490077))) (node (node (lf 99517413531813) (lf 102262634922012) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 14362001492) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 846758103201513484) (lf 614443) (lf 614443)) (node (lf 3162463) (lf 120958896291932) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1384593) (lf 783713205641134110) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486540) (lf 7896044219945569435678) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448521) (lf 963883575726997582) (lf 14027448521) (lf 14027448521)) (node (lf 2007251) (lf 855762000834707470) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 1089656) (lf 14027202705) (lf 14027202705)) (node (lf 6936804533563976614036) (lf 8265069181109560524844) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866687688) (lf 1022413881966198798) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089087) (lf 1153022669743390742) (lf 2089087) (lf 2089087))) (node (node (lf 51129237020685) (lf 1026907583170199580) (lf 51129237020685) (lf 51129237020685)) (node (lf 13624713411) (lf 12080283700) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 124807724630084) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440941) (lf 855787295641944120) (lf 3440941) (lf 3440941))) (node (node (lf 783718705347707014) (lf 1135020364117164060) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 138553498501216) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 7674638245168773726220) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 936856480941473860) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 990910671586295896) (lf 1204357)) (node (lf 11879653541) (lf 1035953265466703900) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 927843783457488954) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 855760901323079692) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143932939) (lf 918828890909671468) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384938639) (lf 1035914782559600670) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 1135024762163740756) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 846767999343181844) (lf 16980549861) (lf 16980549861))) (node (node (lf 83572884127876) (lf 112158239719429) (lf 83572884127876) (lf 83572884127876)) (node (lf 1414197357163462698) (lf 117659421818926) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 68725718491165) (lf 124807187447830) (lf 68725718491165) (lf 68725718491165)) (node (lf 3449251) (lf 7010555471708161441828) (lf 3449251) (lf 3449251))) (node (node (lf 237593) (lf 1135002771930857500) (lf 237593) (lf 237593)) (node (lf 56630687948871) (lf 9371972909123995729972) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 140752723689542) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195205) (lf 8117504242315940200504) (lf 3195205) (lf 3195205)))) (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 95668115193886) (lf 11745452195) (lf 11745452195)) (node (lf 52232104501263) (lf 9298194943326812946490) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248919785) (lf 5534689832924518449166) (lf 17248919785) (lf 17248919785))) (node (node (lf 81604190059559036492267526) (lf 1035923580733145134) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879686313) (lf 9371972897029367824414) (lf 11879686313) (lf 11879686313)) (node (lf 52232641372183) (lf 9298194958719975735382) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 882808890990297108) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1253401) (lf 1026938371845161046) (lf 1253401) (lf 1253401)) (node (lf 138551150149804) (lf 7896125293534955274286) (lf 138551150149804) (lf 138551150149804)) (node (lf 12913288357932668993566) (lf 1022418281623388198) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3244303) (lf 8117423167627042734118) (lf 3244303) (lf 3244303))) (node (node (lf 55528357437477) (lf 15301640220) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 126457528238156) (lf 4899528773) (lf 4899528773)) (node (lf 15638257833) (lf 140753059471464) (lf 15638257833) (lf 15638257833)) (node (lf 3375445) (lf 1044942878306795588) (lf 3375445) (lf 3375445)))) (node (node (node (lf 204807) (lf 117656804573212) (lf 204807) (lf 204807)) (node (lf 95119232770189) (lf 102265185058846) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416623758) (lf 9371909871923351961676) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974965) (lf 7010555459613533536270) (lf 974965) (lf 974965))) (node (node (lf 5435957263) (lf 13691314252) (lf 5435957263) (lf 5435957263)) (node (lf 11363716796102272647188) (lf 126455380754476) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1108003719927611542) (lf 1022418279878557708) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224719037) (lf 936830092662407188) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 972878684850667668) (lf 126452763656294) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 139650796044462) (lf 9298122879135705120814) (lf 139650796044462) (lf 139650796044462)) (node (lf 140752589652184) (lf 103366441852984) (lf 140752589652184) (lf 140752589652184)) (node (lf 3244321) (lf 8117423173124600873008) (lf 3244321) (lf 3244321))) (node (node (lf 8412490009117514285188) (lf 963882476215304220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 983124) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 1153002877862707212) (lf 1941707) (lf 1941707)) (node (lf 3342687) (lf 7969876249829001691198) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1646761) (lf 927828393717252126) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 7600977379558972555294) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206733) (lf 8265105228598277226574) (lf 15101206733) (lf 15101206733)) (node (lf 2023603) (lf 1153030365788028942) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 16912539772) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 9298122878036193493036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 1022431474152505358) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544365527102) (lf 103364160110614) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 4228112407) (lf 1144001175226662940) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 12080578612) (lf 14161633475) (lf 14161633475)) (node (lf 134706081079461) (lf 17181728956) (lf 134706081079461) (lf 134706081079461)) (node (lf 3309873) (lf 990895284463304760) (lf 3309873) (lf 3309873))) (node (node (lf 1035923583015338118) (lf 125351037141020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 138553766936676) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941733) (lf 846777894411108364) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 972885277960503364) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 8117504250012521594950) (lf 155653)) (node (lf 7046766631) (lf 1008923970718318620) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 16912449656) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 855787292689154060) (lf 15906676941) (lf 15906676941))) (node (node (lf 5033287691) (lf 963857190736281630) (lf 5033287691) (lf 5033287691)) (node (lf 91277957943850287122169870) (lf 918821193455861790) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 1008919574282502222) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1153042460416114702) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 927843786880041018) (lf 12013723795) (lf 12013723795)) (node (lf 8120639513) (lf 1035922480349102124) (lf 8120639513) (lf 8120639513)) (node (lf 14765670602) (lf 1022421578950361108) (lf 14765670602) (lf 14765670602)) (node (lf 140754603131070) (lf 1153025968278323222) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 52228882882575) (lf 963864884028997660) (lf 52228882882575) (lf 52228882882575)) (node (lf 97926681079912863791333380) (lf 9371783757939645825076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003056068993060733092) (lf 1022425980218163268) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391803) (lf 7674701319752812838968) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 1144040757645852700) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 102262635135034) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718439) (lf 8117450174931155845132) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 1026915279751708679) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 8412679154799943008286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632900) (lf 1144039658134208596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523817079) (lf 8117360107336654782484) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256524826167014998022) (lf 1008919575289135182) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819325107) (lf 138550143057966) (lf 12819325107) (lf 12819325107)) (node (lf 138553499295948) (lf 124804636852246) (lf 138553499295948) (lf 138553499295948)) (node (lf 3211529) (lf 8117396144929766834212) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 1008905279020367900) (lf 2617548835) (lf 2617548835)) (node (lf 127008023060679) (lf 123157785346106) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 140752723771472) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 1153042463234687032) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 98964972404764) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 8264925058224903012382) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929432590) (lf 927853681478058060) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906513073) (lf 846759202847375374) (lf 15906513073) (lf 15906513073))) (node (node (lf 113810124955787) (lf 837768495663366196) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959840787) (lf 95669054717996) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748119) (lf 9371972933313251541088) (lf 119311441748119) (lf 119311441748119)) (node (lf 1024123) (lf 1044938477575929876) (lf 1024123) (lf 1024123))) (node (node (lf 3825410069) (lf 1026943867054456837) (lf 3825410069) (lf 3825410069)) (node (lf 4228243487) (lf 927837186387722286) (lf 4228243487) (lf 4228243487)) (node (lf 6510338129) (lf 1022435873809694758) (lf 6510338129) (lf 6510338129)) (node (lf 3277077) (lf 828759094768107568) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 918836583665713180) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 117661569302606) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 7674485122781442850828) (lf 893027) (lf 893027)) (node (lf 3359063) (lf 972891881338503248) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1384583) (lf 126450682527751) (lf 1384583) (lf 1384583)) (node (lf 130304812916909) (lf 123155906297886) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553310987325458780586000) (lf 9371954907919625748556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 8117396132835138928654) (lf 974899) (lf 974899))) (node (node (lf 663569) (lf 1106004) (lf 663569) (lf 663569)) (node (lf 103916265447573) (lf 8264979109117012951084) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769429) (lf 1022431474018287628) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104664395965) (lf 738672808569372694) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1532063) (lf 10603446300) (lf 1532063) (lf 1532063)) (node (lf 516153) (lf 9371972905825460846638) (lf 516153) (lf 516153)) (node (lf 1876195) (lf 1022431476971077688) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 1153030368069730352) (lf 3309861) (lf 3309861))) (node (node (lf 56628003266595) (lf 1135019264605519900) (lf 56628003266595) (lf 56628003266595)) (node (lf 5302231115) (lf 126458199326806) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 6789140486433576091660) (lf 1859787) (lf 1859787)) (node (lf 3375461) (lf 8117540274411494113342) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548871) (lf 3506547) (lf 8117540284307098763344) (lf 548871)) (node (lf 3825606697) (lf 1135024762163740700) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114897932) (lf 918836584202731578) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 990895281510514700) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 86869471903749) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155303) (lf 7896134291938117009438) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761491) (lf 9371981930616901648462) (lf 1761491) (lf 1761491)) (node (lf 8121131061) (lf 7969669061156398088212) (lf 8121131061) (lf 8121131061))) (node (node (lf 1220629) (lf 1026922978548154426) (lf 1220629) (lf 1220629)) (node (lf 12416614552) (lf 810743596075876398) (lf 12416614552) (lf 12416614552)) (node (lf 53332555767837) (lf 1022435872601735188) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304359002337) (lf 972859989193064470) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12819095703) (lf 11677319196) (lf 12819095703) (lf 12819095703)) (node (lf 918844288368394372) (lf 1026919677798547508) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798918) (lf 124807723860036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 1153025970560024632) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 7600833264370896437278) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 9298122885732774887482) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718383) (lf 936825694615896076) (lf 17114718383) (lf 17114718383))) (node (node (lf 774698310208405636) (lf 1135001673023848492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719405) (lf 9371909846634584522782) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400518164) (lf 139646433427540) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800663) (lf 7010591491709087449108) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171548823) (lf 117656670355540) (lf 118208171548823) (lf 118208171548823)) (node (lf 139100906021045) (lf 837765193840148526) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701903) (lf 124807187562532) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 972867685774458916) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 1144013269854748700) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 138550948364346) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 1044959922616074328) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490125) (lf 891817192441036862) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 1105948) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 98966650126366) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912858267791) (lf 1008918473160163404) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248690353) (lf 7969669057857863204878) (lf 17248690353) (lf 17248690353))) (node (node (lf 7600770206283894702214) (lf 1008905281637974068) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824099) (lf 102266124582956) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 9371981942711529554020) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 855765299369590804) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5973155865) (lf 1035951068658057312) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705567) (lf 9371873826633658515502) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 124807187660848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227927) (lf 936852088397889584) (lf 3227927) (lf 3227927))) (node (node (lf 99517413499043) (lf 1008908577555300380) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047159881) (lf 13825409102) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 1152999579327774732) (lf 909387) (lf 909387)) (node (lf 3490135) (lf 990910677894529112) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384581) (lf 139646903238684) (lf 1384581) (lf 1384581)) (node (lf 6936768500368374268044) (lf 138549069316126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573325) (lf 1135019264605880396) (lf 123709085573325) (lf 123709085573325)) (node (lf 111830139851395718072385586) (lf 7305766415188206534670) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940559) (lf 15301910628) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 918828890037256236) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048137830297584074776) (lf 1044959917515800588) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1153060609204125884) (lf 1153018271696814102) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1946329101) (lf 86867055984668) (lf 1946329101) (lf 1946329101)) (node (lf 1597507) (lf 102266661453876) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1044959920468590648) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 1153042462697816112) (lf 3244331) (lf 3244331))) (node (node (lf 96218610196643) (lf 1008919572671741980) (lf 96218610196643) (lf 96218610196643)) (node (lf 13758980235) (lf 125359358771296) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 8117315066942334484492) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 1153042463637340222) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 990906273539784784) (lf 286739)) (node (lf 11879653543) (lf 123153356161052) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 918836586618650682) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 7231979437793722482700) (lf 7449927727) (lf 7449927727))) (node (node (lf 1400971) (lf 810742499852582956) (lf 1400971) (lf 1400971)) (node (lf 96218744414351) (lf 9298086841542593069086) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728659) (lf 1026938369496236116) (lf 1728659) (lf 1728659)) (node (lf 7852564565) (lf 6789140490831622602772) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980840616371656237060) (lf 1135009369605242938) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11585104751532957909034) (lf 112161863598126) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68725718556749) (lf 140752723279892) (lf 68725718556749) (lf 68725718556749)) (node (lf 3162371) (lf 140747555454998) (lf 3162371) (lf 3162371))) (node (node (lf 6509813789) (lf 1026916379263352860) (lf 6509813789) (lf 6509813789)) (node (lf 1026932878649892996) (lf 8486511179185817124916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288167) (lf 1022435875957178438) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522881) (lf 1153029269094957112) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 8412490003615593103390) (lf 11611234467) (lf 11611234467)) (node (lf 44535523106831) (lf 9298167921729048674362) (lf 44535523106831) (lf 44535523106831)) (node (lf 17248936145) (lf 990868890144440332) (lf 17248936145) (lf 17248936145))) (node (node (lf 918828891648401540) (lf 1026916379263352837) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 8486529181489698734110) (lf 11879702701) (lf 11879702701)) (node (lf 65427317923927) (lf 1026938370838528086) (lf 65427317923927) (lf 65427317923927)) (node (lf 16577781975) (lf 828743701605318676) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 9060679764) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1135011022429913260) (lf 9371783754641110941742) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364418591) (lf 1044959919126413348) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 855787294433984550) (lf 3293453) (lf 3293453))) (node (node (lf 8338730055520019054755) (lf 688156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489772093574) (lf 117661435084876) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282128667113555558440) (lf 140752253116508) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244369) (lf 104466221875262) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 8926167068) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 8264952079822667284510) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071971074416656582) (lf 1144026463994544204) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1153052362329948336) (lf 846767998940528654) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1187857) (lf 1135006071070359604) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 117659287601196) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068054) (lf 1022407284762116108) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675347548) (lf 882786897133862932) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416393365) (lf 1144037459110920199) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866527) (lf 1144009971320127534) (lf 140200551866527) (lf 140200551866527)) (node (lf 141302345441489) (lf 1022438073504071728) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522845) (lf 1044938479454978096) (lf 3522845) (lf 3522845))) (node (node (lf 125906229469349) (lf 1144016568389681180) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 15033172052) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 7010429357724455305228) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244383) (lf 140752253845596) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1646737) (lf 810734803405406238) (lf 1646737) (lf 1646737)) (node (lf 8707709974640019669132) (lf 8264979101420431556638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206735) (lf 1008919572671791182) (lf 15101206735) (lf 15101206735)) (node (lf 2007219) (lf 1153025967741452302) (lf 2007219) (lf 2007219))) (node (node (lf 936845489248256140) (lf 983047) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857885867424759972) (lf 927836089292013612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 124807187382286) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544902529118) (lf 855787293360242710) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279072873654419468) (lf 1035914782559158300) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 14161584323) (lf 117659824472116) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 124808529936464) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 882808893406216248) (lf 3457325) (lf 3457325))) (node (node (lf 8486285992611741450374) (lf 1144027563506122780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 139653010145376) (lf 1663171) (lf 1663171)) (node (lf 8389501005) (lf 8117360102938608271372) (lf 8389501005) (lf 8389501005)) (node (lf 3211625) (lf 8560226106682844512324) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1153042465382170712) (lf 1335429)) (node (lf 12416524453) (lf 125352379449372) (lf 12416524453) (lf 12416524453)) (node (lf 130306960662733) (lf 8412643141396086767674) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958119) (lf 8560145011103226118156) (lf 1958119) (lf 1958119))) (node (node (lf 42333143965709) (lf 918828887084204039) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458745999) (lf 86869472346142) (lf 131404458745999) (lf 131404458745999)) (node (lf 51133264076869) (lf 1144031961552699476) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549813) (lf 8117315071340380995604) (lf 16980549813) (lf 16980549813))) (node (node (lf 810731505810817156) (lf 112159112495180) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957909034) (lf 123156980039726) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305037) (lf 1022424877619511318) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 8117360116132747804708) (lf 3514795) (lf 3514795))) (node (node (lf 237585) (lf 12080021532) (lf 237585) (lf 237585)) (node (lf 98530627489893313900199942) (lf 112162668904506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 1022435876628267088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260741) (lf 8117540271112959230008) (lf 3260741) (lf 3260741)))) (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 7527055295275178770462) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929465414) (lf 1144016568390189114) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906709713) (lf 6493920524759159963662) (lf 15906709713) (lf 15906709713))) (node (node (lf 81605370651179753903570950) (lf 95665565057029) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879686289) (lf 9298194927933650157598) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151174) (lf 9371981935014948159574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164280) (lf 936852086518841364) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1677910037) (lf 1035945571099918422) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 8412634127599762243630) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 124807187578918) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 846777896827027504) (lf 3260687) (lf 3260687))) (node (node (lf 55528894308389) (lf 15435874332) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 13691191372) (lf 5436416071) (lf 5436416071)) (node (lf 15638241481) (lf 5460875833932270125068) (lf 15638241481) (lf 15638241481)) (node (lf 3424597) (lf 140750643232836) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598057) (lf 125353251864604) (lf 598057) (lf 598057)) (node (lf 103915460059277) (lf 112160789856286) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071970524325265550) (lf 8412724216084984234060) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958563) (lf 8117360104038119899150) (lf 958563) (lf 958563))) (node (node (lf 139277) (lf 13825515598) (lf 139277) (lf 139277)) (node (lf 101716973740197) (lf 11543707692) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 124807187365900) (lf 1777753) (lf 1777753)) (node (lf 141304224653533) (lf 8117540251321749930004) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550660243) (lf 138546787581957) (lf 12550660243) (lf 12550660243)) (node (lf 139650796044446) (lf 9371909855430677545006) (lf 139650796044446) (lf 139650796044446)) (node (lf 140752589652176) (lf 124807187726392) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277089) (lf 855780692532379696) (lf 3277089) (lf 3277089))) (node (node (lf 8412526037914533249156) (lf 1008918473160097820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564335817) (lf 16912449620) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 846759202713157644) (lf 1941675) (lf 1941675)) (node (lf 3375457) (lf 882809986878046270) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7379454317793767374980) (lf 86867055984647) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 918821191039942686) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 8412679181188222074958) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 8117504219226196017166) (lf 1859795) (lf 1859795))) (node (node (lf 1220755) (lf 17046683653) (lf 1220755) (lf 1220755)) (node (lf 9002857885867424645268) (lf 9371909854331165917228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866572952) (lf 1044959917650018318) (lf 123159866572952) (lf 123159866572952)) (node (lf 115457101795695841518534718) (lf 140750106050582) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375596055) (lf 783720896249823260) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 138550545711156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307497435301) (lf 1022424880303865918) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375413) (lf 103366441812024) (lf 3375413) (lf 3375413))) (node (node (lf 1384489) (lf 126450682986524) (lf 1384489) (lf 1384489)) (node (lf 51132458688525) (lf 139653278580836) (lf 51132458688525) (lf 51132458688525)) (node (lf 2072813) (lf 7231952416195958210572) (lf 2072813) (lf 2072813)) (node (lf 3391851) (lf 8560262135479863541828) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 90119) (lf 3359091) (lf 1153035867104346182) (lf 90119)) (node (lf 3288670245) (lf 1026938369496236060) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947140) (lf 17046683768) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 882808890453426188) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 1008893186875850782) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 9298077834343338311710) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 1026933972792016974) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 140747018584078) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 102263507550266) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 98967723868206) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1810525) (lf 1022424877485293588) (lf 1810525) (lf 1810525)) (node (lf 140754603065534) (lf 882787996645490710) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 52231030431767) (lf 1008900880973791260) (lf 52231030431767) (lf 52231030431767)) (node (lf 112713432342723) (lf 918833285667848244) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074083391570215076) (lf 1022431477776384068) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 7969849224932702535736) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 138546787581980) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 1144016568389894202) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 882782499087351820) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136398098436) (lf 1035922481221517356) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715618958) (lf 8486466131094915432478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400632852) (lf 126451891093588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 792714904586289172) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517438318590189256710) (lf 1026933971449659399) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325099) (lf 139649654702126) (lf 12819325099) (lf 12819325099)) (node (lf 53332690001999) (lf 1022408385884373028) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227913) (lf 1153022670682914852) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 1026919677798285340) (lf 2885984291) (lf 2885984291)) (node (lf 118211393151171) (lf 125356808634426) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 1022438076188426328) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 140749837156408) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 98959536390151) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 8412499010814847860766) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 9298086866831360507980) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248886993) (lf 7010438366023221690382) (lf 17248886993) (lf 17248886993))) (node (node (lf 113811198697611) (lf 918833288956182580) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550840499) (lf 8412499018511429255212) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1035951067651424352) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 140750106034196) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 1026943867054456839) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 8412643134799017001006) (lf 8523341871) (lf 8523341871)) (node (lf 6510321753) (lf 1044959919260631078) (lf 6510321753) (lf 6510321753)) (node (lf 3293461) (lf 1153022671488221232) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414894044227608580) (lf 927843783054671900) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028805) (lf 123159127523406) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 7969633027961332547596) (lf 893003) (lf 893003)) (node (lf 3408215) (lf 114361826525264) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646727) (lf 8053293061) (lf 1646727) (lf 1646727)) (node (lf 130304007577741) (lf 125354929586206) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 9371972922318135263308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811091) (lf 855787292823371790) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 14362386518) (lf 5436219409) (lf 5436219409)) (node (lf 134702859493557) (lf 8412553061706957799468) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426865737) (lf 1022435872064864268) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104127525053) (lf 747680007824130070) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1532051) (lf 837756396002066460) (lf 1532051) (lf 1532051)) (node (lf 516145) (lf 9298194936729743179822) (lf 516145) (lf 516145)) (node (lf 1892579) (lf 972878681226281016) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 1153035865627951152) (lf 3162407) (lf 3162407))) (node (node (lf 10846892702916925472774) (lf 1144026463994478620) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13893214411) (lf 14362280022) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 738667311011233804) (lf 1859755) (lf 1859755)) (node (lf 3391845) (lf 972881979425620030) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3539315) (lf 972891875030270032) (lf 155659)) (node (lf 7046832169) (lf 1144031961552699420) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 7896125300132025040954) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 103363489021964) (lf 1957999) (lf 1957999))) (node (node (lf 1171595) (lf 86869471903751) (lf 1171595) (lf 1171595)) (node (lf 97318524477583) (lf 8412643126002923978782) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 1135020364117508174) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 8117243013746342936596) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801187861) (lf 102262634921989) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416516248) (lf 8264952088618760306734) (lf 12416516248) (lf 12416516248)) (node (lf 68725987057741) (lf 1022438071625023508) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249067233) (lf 1153040261929697302) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819095695) (lf 918829986595848220) (lf 12819095695) (lf 12819095695)) (node (lf 8412634141899923931268) (lf 98964100251700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 1044959921273897028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 7969876246530466807864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 3959775267) (lf 774706002963824670) (lf 3959775267) (lf 3959775267)) (node (lf 8707854107422429315212) (lf 9371909862027747311674) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 8117540246923703418892) (lf 16040714415) (lf 16040714415))) (node (node (lf 918813498284261508) (lf 11678031918) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288703017) (lf 1008893186003435550) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 1144052852273938516) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 7231952420594004721684) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171532435) (lf 117656804573268) (lf 118208171532435) (lf 118208171532435)) (node (lf 139100906021037) (lf 7896044228741662457902) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 1022421580024102948) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 8117360117232259432486) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 12482723868) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 139650460008506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 140751984681048) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457359) (lf 936853188714823742) (lf 3457359) (lf 3457359)))) (node (node (node (lf 319495) (lf 112159112134684) (lf 319495) (lf 319495)) (node (lf 11068532859376786292748) (lf 7527082316872943042590) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131405666967695) (lf 1026932871938080844) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153052362330144976) (lf 8117243010447808053262) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7600842263877932630150) (lf 1026919680013271092) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837768498751226002) (lf 112161729380396) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804116066455) (lf 1144039658134372452) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756268) (lf 8560145015501272629268) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10268893333) (lf 123154228772960) (lf 10268893333) (lf 10268893333)) (node (lf 69823216607263) (lf 963865983540953134) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709890961617) (lf 1022421580829409328) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277079) (lf 972880885416919088) (lf 3277079) (lf 3277079))) (node (node (lf 125905692565667) (lf 1026922976333217820) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 138552290541646) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 6493920523659648335884) (lf 909355) (lf 909355)) (node (lf 3178841) (lf 118759873036376) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646725) (lf 139646432673799) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486564) (lf 139648580960286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448525) (lf 1144026463994839116) (lf 14027448525) (lf 14027448525)) (node (lf 2023669) (lf 7674701296663068655630) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 15435874309) (lf 11879456909) (lf 11879456909)) (node (lf 103915996881045) (lf 9298077842039919706156) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622509769) (lf 140752723214348) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153060608667254972) (lf 846777895082197014) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 6241361941) (lf 963857187447488540) (lf 6241361941) (lf 6241361941)) (node (lf 4765294659) (lf 112162266251316) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 140752723574840) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 140749300285488) (lf 3375405) (lf 3375405))) (node (node (lf 127005338443943) (lf 1026933971449659420) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893198019) (lf 126458870415456) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 6789194529629104635916) (lf 8389501029) (lf 8389501029)) (node (lf 3359079) (lf 140750239809598) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 1153042464845299792) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1135030259721961500) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 9298077849736501100602) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 7969849200743446724620) (lf 8523735119) (lf 8523735119))) (node (node (lf 1663115) (lf 11543814188) (lf 1663115) (lf 1663115)) (node (lf 105015105904783) (lf 963857187447930910) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972369477) (lf 1035945568885194836) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564533) (lf 1153011674492731412) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516071190675) (lf 112159246417996) (lf 99516071190675) (lf 99516071190675)) (node (lf 1414197357364863026) (lf 113261375242286) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 51132995575837) (lf 1022408384944848918) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227907) (lf 6789194542823244169252) (lf 3227907) (lf 3227907))) (node (node (lf 253969) (lf 1035923578652311580) (lf 253969) (lf 253969)) (node (lf 1630279) (lf 1008905280631341108) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 124807858077766) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 8117459206319666413624) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 774706005379743774) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784527) (lf 8486529196882861523002) (lf 52232238784527) (lf 52232238784527)) (node (lf 17248936113) (lf 1153042460281896972) (lf 17248936113) (lf 17248936113))) (node (node (lf 1171471) (lf 1026916381478387758) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 1026907584512950302) (lf 11879702697) (lf 11879702697)) (node (lf 52232775720983) (lf 9371972927815693402198) (lf 52232775720983) (lf 52232775720983)) (node (lf 139654554501334) (lf 1153022669609173012) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 963857191877664902) (lf 1008923973335646294) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 138551150198964) (lf 7600977388355065577518) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364353055) (lf 140752723410980) (lf 69825364353055) (lf 69825364353055)) (node (lf 3162383) (lf 1044938478783889446) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 14362001436) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 123158993305676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757367775272) (lf 127558583386206) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3260753) (lf 1044939579771912254) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1368199) (lf 5637373959) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 9297969747952281223198) (lf 97318390292621) (lf 97318390292621)) (node (lf 936862535504150670) (lf 963882478497087564) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153052362061512880) (lf 7305658328797149446158) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1140973581) (lf 12483338298) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741530148) (lf 123156845821996) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076770979996205891734) (lf 1022408384273760268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585663037532) (lf 1153029266679037972) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14563877013) (lf 125352379449349) (lf 14563877013) (lf 14563877013)) (node (lf 140200551768223) (lf 8412679163596036030510) (lf 140200551768223) (lf 140200551768223)) (node (lf 1153045214430691536) (lf 1044959919931719728) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3178785) (lf 140750106263600) (lf 3178785) (lf 3178785))) (node (node (lf 125906229502117) (lf 927853678659469340) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 15301640276) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 7674512144379207122956) (lf 1958125) (lf 1958125)) (node (lf 3277151) (lf 17181409374) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1384601) (lf 10604290078) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488437388) (lf 837756400163045406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448465) (lf 113257751412814) (lf 14027448465) (lf 14027448465)) (node (lf 2023651) (lf 1153029266276384782) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1106040) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 8265105209906579554348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687640) (lf 1022424877082640398) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884496544902529086) (lf 891816090379272214) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302559) (lf 86869471903772) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 123157382692916) (lf 13624729795) (lf 13624729795)) (node (lf 134705812644005) (lf 124809066807384) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408175) (lf 936852088934760504) (lf 3408175) (lf 3408175))) (node (node (lf 1035920284480454790) (lf 117653516222492) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663115) (lf 126459138850916) (lf 1663115) (lf 1663115)) (node (lf 8389500973) (lf 792710506539778060) (lf 8389500973) (lf 8389500973)) (node (lf 3228009) (lf 1153035866970128452) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 140751984640088) (lf 1597573)) (node (lf 15637749925) (lf 1144039658134208540) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 927843785873408058) (lf 121510062301325) (lf 121510062301325)) (node (lf 2089199) (lf 1153025967607234572) (lf 2089199) (lf 2089199))) (node (node (lf 42334217805837) (lf 1008900883457245228) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 1134993975838146590) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51133264076821) (lf 1026943867054456916) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547829) (lf 6789194534027151147028) (lf 16443547829) (lf 16443547829))) (node (node (lf 98966046916740) (lf 1135019265344110668) (lf 98966046916740) (lf 98966046916740)) (node (lf 105016045559979) (lf 125356003328046) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980386013) (lf 1022425977131155478) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 1153018272636338212) (lf 3547567) (lf 3547567))) (node (node (lf 794653) (lf 918833285130780700) (lf 794653) (lf 794653)) (node (lf 98531217785703672605851654) (lf 113262180548666) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 1022438075651555408) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293509) (lf 972878680890736696) (lf 3293509) (lf 3293509)))) (node (node (node (lf 565253) (lf 123154228576263) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 7600842271570151194654) (lf 11745452171) (lf 11745452171)) (node (lf 100948774286038799349235726) (lf 7896134317226884448332) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906709681) (lf 8117234003248553295886) (lf 15906709681) (lf 15906709681))) (node (node (lf 96217938927759) (lf 95666438078510) (lf 96217938927759) (lf 96217938927759)) (node (lf 797232803100295312) (lf 9371981904228622581790) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103367511432038939215151126) (lf 1135024762164019286) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466033208) (lf 972880883537870868) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 204823) (lf 117655797940229) (lf 204823) (lf 204823)) (node (lf 4228341807) (lf 918829989548884014) (lf 4228341807) (lf 4228341807)) (node (lf 6510338141) (lf 1022424878693253158) (lf 6510338141) (lf 6510338141)) (node (lf 3178773) (lf 7231952435987167510576) (lf 3178773) (lf 3178773))) (node (node (lf 55528894341157) (lf 983068) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 138552156323916) (lf 5973286983) (lf 5973286983)) (node (lf 15638241449) (lf 6493893502061884063756) (lf 15638241449) (lf 15638241449)) (node (lf 3473749) (lf 972886383780364358) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605869320014184452) (lf 125351036682247) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 113260301500446) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 8486511192379956658252) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 792711606051405838) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 13825064967) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 138550008840236) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 1022421578413490188) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224653501) (lf 990873288190951444) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302675) (lf 138547391594616) (lf 1302675) (lf 1302675)) (node (lf 1144019321196232862) (lf 8412724199592309817390) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140752589619408) (lf 1022421581366280248) (lf 140752589619408) (lf 140752589619408)) (node (lf 3326241) (lf 1153025970023153712) (lf 3326241) (lf 3326241))) (node (node (lf 8412526040113556504708) (lf 1026932871938015260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077641) (lf 17046683732) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 8117243009348296425484) (lf 1958115) (lf 1958115)) (node (lf 3473761) (lf 1153029269497610302) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1138699) (lf 86870478979102) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 7896125284738862252062) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 8486466157483194499150) (lf 15101206729) (lf 15101206729)) (node (lf 1859763) (lf 1153035863346249742) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 17046741118) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1008900882584829996) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1022413882368851988) (lf 1810643) (lf 1810643)) (node (lf 141304358953151) (lf 7674701301061115166742) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 4228112399) (lf 11543085084) (lf 4228112399) (lf 4228112399)) (node (lf 1613893) (lf 139650057355316) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 104460249186366) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 1044938479991849016) (lf 3424565) (lf 3424565))) (node (node (lf 2751782949) (lf 8053751836) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 15436021862) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941709) (lf 7674674273965792755724) (lf 1941709) (lf 1941709)) (node (lf 3457387) (lf 990899676470018116) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 990900775981645894) (lf 155655)) (node (lf 3825541157) (lf 1035945568885194780) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947084) (lf 139654889193596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 936852085981970444) (lf 16980484301) (lf 16980484301))) (node (node (lf 1155211) (lf 1008893187010068510) (lf 1155211) (lf 1155211)) (node (lf 97318524510375) (lf 9371864810638310735902) (lf 97318524510375) (lf 97318524510375)) (node (lf 5704933443) (lf 9371972923417646891086) (lf 5704933443) (lf 5704933443)) (node (lf 8121131109) (lf 6789077440436839301140) (lf 8121131109) (lf 8121131109))) (node (node (lf 1466515) (lf 102263641767994) (lf 1466515) (lf 1466515)) (node (lf 101716906541208) (lf 6862999539014284247086) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555767885) (lf 1022425976996937748) (lf 53332555767885) (lf 53332555767885)) (node (lf 140204243271870) (lf 891795195900248086) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 52231030431759) (lf 1026915279751708700) (lf 52231030431759) (lf 52231030431759)) (node (lf 125907840311491) (lf 8265060178308352278580) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1022435875822960708) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 8117423177522647384120) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 139646433427484) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 8412679170193105797178) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 1153029266142167052) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835723) (lf 94566053412869) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 963857189729648670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974708232082422267924) (lf 1144040757645852756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147479) (lf 1153018271562596372) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777027746147745798) (lf 1135020364117164039) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855787295844221098) (lf 7527109347266800336942) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701911) (lf 1022413883442593828) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 855787294299766820) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 1035926877187244060) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 126456320278586) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 118753900347480) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440973) (lf 1153049060304551992) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1105927) (lf 98965106622492) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 8486285987109820284958) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 9371873843126332932172) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248886961) (lf 7231799294908138962958) (lf 17248886961) (lf 17248886961))) (node (node (lf 113811198828687) (lf 98964972666932) (lf 113811198828687) (lf 113811198828687)) (node (lf 12148170915) (lf 9297942734051098345516) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 9371981940512506298464) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 7969849205141493235732) (lf 1007675) (lf 1007675))) (node (node (lf 466969) (lf 1026943869403299936) (lf 466969) (lf 466969)) (node (lf 8523341855) (lf 8486430111093989425198) (lf 8523341855) (lf 8523341855)) (node (lf 6510321745) (lf 140752723427366) (lf 6510321745) (lf 6510321745)) (node (lf 3162391) (lf 855787295105073200) (lf 3162391) (lf 3162391))) (node (node (lf 95119098552483) (lf 102260219002908) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973352521) (lf 125358150811726) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 8117206980551277395980) (lf 892971) (lf 892971)) (node (lf 3424599) (lf 1044949475376562256) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187973) (lf 8926461980) (lf 1187973) (lf 1187973)) (node (lf 103915460010125) (lf 126454441230366) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502259728) (lf 9298194953222417596492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 103363623239694) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 15033475168) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 918828887621337132) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 1022438071088152588) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153060609204256988) (lf 846773497035620374) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1532043) (lf 918821190502694940) (lf 1532043) (lf 1532043)) (node (lf 466993) (lf 1135002771931463726) (lf 466993) (lf 466993)) (node (lf 1859779) (lf 1022435875017654328) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 1153040263674527792) (lf 3227943) (lf 3227943))) (node (node (lf 88859811084653856798556166) (lf 113255335444508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 138552827412566) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 1153011673955860492) (lf 1663147) (lf 1663147)) (node (lf 3424613) (lf 1153040264614051902) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 8560262142076933308496) (lf 286731)) (node (lf 7046897705) (lf 1026943867054456860) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301387) (lf 8265060181606887161914) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735143) (lf 1044938477039058956) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476787339) (lf 86870479274014) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 8486430102297896402974) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 1144027563506466894) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 675621314274443284) (lf 8389566549) (lf 8389566549))) (node (node (lf 83417800140907063963435012) (lf 102263507845178) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716906541208) (lf 9371756733043346669614) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332555702301) (lf 124804502634516) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050849) (lf 990874387702579222) (lf 17249050849) (lf 17249050849))) (node (node (lf 104464276177038) (lf 95663149137948) (lf 104464276177038) (lf 104464276177038)) (node (lf 1026930679425286276) (lf 8265105214304626065460) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563297027211302) (lf 140752723673156) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375425) (lf 8117450199120411656248) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 7895981169550786134046) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 8412724206189379584058) (lf 1695823) (lf 1695823)) (node (lf 17248936169) (lf 972854491634925580) (lf 17248936169) (lf 17248936169))) (node (node (lf 7527046280383705464964) (lf 11678048302) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 9298167906335885885470) (lf 3288702993) (lf 3288702993)) (node (lf 52232775721043) (lf 8412724221582542372950) (lf 52232775721043) (lf 52232775721043)) (node (lf 17114783975) (lf 7969822183543728963604) (lf 17114783975) (lf 17114783975))) (node (node (lf 711652314142883974) (lf 123154228576340) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 139100905971885) (lf 8412553062806469427246) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418639) (lf 1022424878559035428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244301) (lf 1153018272770555942) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 13690830876) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 113263388508236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 140752723837016) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178833) (lf 972881985733853246) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 113254932381703) (lf 581639) (lf 581639)) (node (lf 11068532857727317475340) (lf 810734799982854174) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 113813078204559) (lf 112158239785036) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153052362330144944) (lf 675618015739559950) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 7600842271574581174406) (lf 98964099989509) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1482805) (lf 113261241024556) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068102) (lf 1022395190134030348) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1711436586065756252) (lf 1153025968144105492) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12416393367) (lf 123154362990688) (lf 12416393367) (lf 12416393367)) (node (lf 105015911243935) (lf 1035923578652622894) (lf 105015911243935) (lf 105015911243935)) (node (lf 141302345474265) (lf 1022424879364341808) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326231) (lf 990895283926433840) (lf 3326231) (lf 3326231))) (node (node (lf 125906229436579) (lf 1035930175722176540) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 139651802185806) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 6789068428839538032652) (lf 811051) (lf 811051)) (node (lf 3277145) (lf 140751985410136) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1253521) (lf 774706006386376734) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 7527109338470707314718) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858316945) (lf 9372081008709192351820) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007267) (lf 8117423154432903200782) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 15436128358) (lf 14026940557) (lf 14026940557)) (node (lf 134702859460757) (lf 9371864818334892130348) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622509721) (lf 1022398488803180558) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139544861982818492) (lf 7674674279463350894614) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 6241361933) (lf 1008893184392282140) (lf 6241361933) (lf 6241361933)) (node (lf 13356277955) (lf 113261777895476) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 124807321976894) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391789) (lf 1153049059767681072) (lf 3391789) (lf 3391789))) (node (node (lf 127005338427555) (lf 113257751363612) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695947) (lf 15033368672) (lf 1695947) (lf 1695947)) (node (lf 7315693645) (lf 846773496364531724) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 7969930296323065118788) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 140751447769168) (lf 1138821)) (node (lf 15637749927) (lf 1144037459110920220) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301381) (lf 9371864826031473524794) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 8117423153333391573004) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 837764097616855084) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 1026907583170641950) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972369429) (lf 117655797940308) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852433461) (lf 6494001592850987663380) (lf 7852433461) (lf 7852433461))) (node (node (lf 810731505810817156) (lf 1026932871938015239) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414197357364863018) (lf 11677630510) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 68725718556701) (lf 1022413882503069718) (lf 68725718556701) (lf 68725718556701)) (node (lf 3416479) (lf 846773497975144484) (lf 3416479) (lf 3416479))) (node (node (lf 794655) (lf 95665565057052) (lf 794655) (lf 794655)) (node (lf 56630687899719) (lf 9298167918430513791028) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 1044959921408114758) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 1153030368606601272) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 9297933719155262193694) (lf 11611234443) (lf 11611234443)) (node (lf 52232104534031) (lf 9371972912422530613306) (lf 52232104534031) (lf 52232104534031)) (node (lf 16040730801) (lf 140746884366348) (lf 16040730801) (lf 16040730801))) (node (node (lf 43433863667727) (lf 1026916379263352839) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 9298185920734395400222) (lf 11879702673) (lf 11879702673)) (node (lf 48934106488855) (lf 1035945570093285462) (lf 48934106488855) (lf 48934106488855)) (node (lf 66527500640313) (lf 855787293226024980) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963857191810515078) (lf 1026938369496236039) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 138551150198956) (lf 918829987132964910) (lf 138551150198956) (lf 138551150198956)) (node (lf 12913153249393488019486) (lf 1022413883576811558) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211535) (lf 140750106181670) (lf 3211535) (lf 3211535))) (node (node (lf 55528894275619) (lf 15033171996) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 125358016593996) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 17181728862) (lf 15638257893) (lf 15638257893)) (node (lf 3342673) (lf 140750240579646) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 117653515763719) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 9371756724247253647390) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071971074416656526) (lf 9298122895628379537484) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1153051262549885104) (lf 8117315068041846112270) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 139279) (lf 13691297868) (lf 139279) (lf 139279)) (node (lf 11363716797751741530132) (lf 125355869110316) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108004270018969750) (lf 1022413881831981068) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224719069) (lf 891794096388620308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14564139161) (lf 125353252028516) (lf 14564139161) (lf 14564139161)) (node (lf 105015844126878) (lf 963865985822670894) (lf 105015844126878) (lf 105015844126878)) (node (lf 123709823844560) (lf 140752723509296) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211553) (lf 7969849220534656024624) (lf 3211553) (lf 3211553))) (node (node (lf 6641602578041397330052) (lf 112155823800348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270277) (lf 15435874388) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 666609716973174796) (lf 1941731) (lf 1941731)) (node (lf 3318163) (lf 140753059151976) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646745) (lf 10604306462) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 9297996769550045495326) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1144027563506171982) (lf 14027432137) (lf 14027432137)) (node (lf 2023635) (lf 8117459183229922230286) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 16912523388) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 963864886311043116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 1022425976594284558) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902398014) (lf 972880883672088598) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080563215) (lf 1134993975837704220) (lf 2080563215) (lf 2080563215)) (node (lf 14161600707) (lf 126455917625396) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 127558584074344) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 972880885953790008) (lf 3457327) (lf 3457327))) (node (node (lf 1035923583082487942) (lf 123151745450012) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 15301804132) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1153018271025725452) (lf 7315497005) (lf 7315497005)) (node (lf 3342697) (lf 8117540277710028996676) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 140752253075548) (lf 1138823)) (node (lf 12416589993) (lf 126451891093532) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 9298086856935755857978) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958095) (lf 7674728317161321299980) (lf 1958095) (lf 1958095))) (node (node (lf 80999653353768227677749252) (lf 1008900883591462956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 1144001175227105310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1035951066443415636) (lf 48933972254741) (lf 48933972254741)) (node (lf 138554908639412) (lf 846773496901402644) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 98966248267908) (lf 113258758045774) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819341499) (lf 126455514972206) (lf 12819341499) (lf 12819341499)) (node (lf 16980353229) (lf 1022431474689376278) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 846777896021721124) (lf 3383707) (lf 3383707))) (node (node (lf 794641) (lf 927840484519739420) (lf 794641) (lf 794641)) (node (lf 118211393167559) (lf 12482936890) (lf 118211393167559) (lf 118211393167559)) (node (lf 8781695141208057757862) (lf 124808529166416) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 1153040264211398712) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155205) (lf 139646903238663) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 783713202218582046) (lf 12550758563) (lf 12550758563)) (node (lf 100949364581849158054887438) (lf 8265069198701746569292) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17248919761) (lf 666610816484802574) (lf 17248919761) (lf 17248919761))) (node (node (lf 113810124972175) (lf 1135002771930857479) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466419) (lf 1134993975838441502) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 1144031961552978006) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543862660726840) (lf 990895282047385620) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5972893719) (lf 117656804851798) (lf 5972893719) (lf 5972893719)) (node (lf 4228341791) (lf 9298077843139431333934) (lf 4228341791) (lf 4228341791)) (node (lf 53332690018385) (lf 1022425978204897318) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 7969822198936891752496) (lf 3195157) (lf 3195157))) (node (node (lf 88253503491431971867082756) (lf 16912449564) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 139651667968076) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 7231763265011608305676) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490133) (lf 108864268386374) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1187975) (lf 125353386082332) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 10603888670) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 1008918474770874444) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 1153018271159943182) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 13825531982) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 139649520484396) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882133) (lf 1022424876948422668) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224522429) (lf 1153042460818767892) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550660235) (lf 139646433427461) (lf 12550660235) (lf 12550660235)) (node (lf 139650795946142) (lf 1008901982096457774) (lf 139650795946142) (lf 139650795946142)) (node (lf 827491) (lf 1022424879901212728) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 8117450194722365145136) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113757855876) (lf 1035940071326973980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638143177) (lf 123159664394326) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 675616916227932172) (lf 1958091) (lf 1958091)) (node (lf 3490145) (lf 891817186132803646) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1006739467) (lf 963857187447488517) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 8412634118803669221406) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206673) (lf 9298122896727891165262) (lf 15101206673) (lf 15101206673)) (node (lf 1728691) (lf 972855591146553358) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 17046683655) (lf 14161191059) (lf 14161191059)) (node (lf 8120639541) (lf 9298167914032467279916) (lf 8120639541) (lf 8120639541)) (node (lf 1810635) (lf 1022418280415428628) (lf 1810635) (lf 1810635)) (node (lf 141304358887615) (lf 8117423158830949711894) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375596047) (lf 918828887084204060) (lf 6375596047) (lf 6375596047)) (node (lf 55531042086981) (lf 7600896326860307644468) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 1044959920871243838) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277113) (lf 140750106329144) (lf 3277113) (lf 3277113))) (node (node (lf 3288670247) (lf 138546787287068) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 138553901154406) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941677) (lf 8117396131735627300876) (lf 1941677) (lf 1941677)) (node (lf 3506539) (lf 1153042464039993412) (lf 3506539) (lf 3506539)))))))
set_option maxRecDepth 524288 in
private def p29971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d522c6c60f0b1945ae075844922d545b62239056a2d70244065516980a20154150516787d20c942f451658be206f4125516380ae13428b0c5690bca076c137515f86ce3e928aec6a90d5632e28adc6170c1e2d92764ce1702d63b227f0c3d107ae0dea183c157060d3b7630f83e508ad375e76e816d02de375a76ecedd02d638ca76bced91c7e10cc76b4fdf9ce23f842198fde955f2abc0c8819714292abe557819d12ed456630f846d0ca5455e30f84750ca5429636190a4a2ab40a43f1478184560d2430b86cd8d861b3238fc71f0f01454e34685ed213d1dce4018772a2a30e646ca514f8c3e11cc22c46cf8d861b3a81bc22b206d094e12985e8a29b07841548280a137187c23986529d9b186c32746cd8d9a1bd684d86f48f5b200c3d64e1b9d9a05ac70d50a5a14a1e02860c6c321821b32260c4c10d013376681816b19b90b5616082d4a29700fc02182b3046209ba831d0630cd545260de8d2aa28f07f46a2512b80ba44ac05251458c3e11cc3265143807e010c32785e104dd450630d859ca27f3e9c792856d1f2544f682a878ea277148c82247e990061fa289cc60f0b151c96407872500b91d763db81a10f1a1d7289bc4672233446402e511b80ba446c0df51358d1a17b42af82f7036a15c436691338fce205c4135131829e01ea897c7cd0e8f20743a34807904a201c335473f903e1cfa896c05d013e44ae3968722a25303dc092512782a204ba892c47f00f5447e88f8c06a2470b045bd4809902e20243354735903a1cd2890c34117551f2635684bb0f92162a3d8c7b10e5b207c396511f86922c8a88ec37d0945446e3af87228e4f017439387cea2331c9440787b28ec3203c3b0511781d601ea815d02b06d144560ab807aa2270acc888c6210545443e24583770759443610281bea21718a41f791098e0e441e33b8502a20b08cc01946d18bea1b42116c229045a06fa3e3c8170f8d440e078807a8f171e543c547f190061fc2850c5d321421e1a417c2ab05051bd6417878106271b1437a86630625440682a8820a1ff1ba43398326a1fb42cc2f4458f8ac2163a87dc6a90c1e1bca87cc0e9019543de1cc858aa1eb02741bf8408a1e70f9421250f18e4e0172877c3510e0943b62ca85be8e3f1c7c3b650eb8bfa19323fec7fd0ba543a630e8700a1cf17fc1f790c48dd7147437590e58ce2140a871c6b10e0143861cc9008a1bf1b0c35586f6a1a712440194823846a182486983268e2f1c5c41150dd847617a286dc3e521b3031c22b50d784760d4431583270cf21c1a37cc6c50df1435630a86f8a1a719cc37750d18c3a1c123efc61f21051c6e38d87dea19f040409b50cd89fe1bba27ac4dd097913c6278807709e9432e1a98706a1931b0c36850c78bfe0ce226bc1eb054d134626b867709a1431630f85e8a1870fc41f680328d971b1436590c1a14e42fe36286a90c1e1bd25c6c68f171942f62f986d58d1e1b5285dc217042215fa85cc5650ad207ca3fcc71f0ff2174a85bc6d30ba6208441887f8a16b02540b283f300650fae1f583e700650de604a8379021200ca3f7c7ef106942ce2b38569006542c6355852f0de51ea640187a8a15f0f8c04e8406a15b182c84150ab8d8a1bd2767cecf02d63872854c23b0545429e84d882ea14b1c7c41086cc8fdf205c3f750a384560a022c7c3990b1d1f263f888030f91428640187fca13f1b0c366509d890a12ea379c6c50de5426e41888208eef200c3bb509980aa07c4313906c8e4f2004393509786de0eba17dc0430422069c0ed42f185e219cc17d40ab807e098405540ff8e7e207c3ab40fd81fe03f43405095858a0c9a849c6790cfe133a848c04102a601ea847c5650b2e17a2846c1a703b1422e02b837507ca0eb2844c5630ace0e32843c213042209b2842c3cd079e1092841c2350bd1420602a821500f541fe1ab862b06b5045e07d8153022d41f683780ad20f708c4305907987d217a283bc26720dd41d607d82e7022d41ce83780ad0c1609b2838c31f02d141be01f80aa8ebf207c3af506b80aa41aa836c21100aa069c0fa506b83ea006c03d400180220014000805d07361c843cfc81d0f3d41a630086990dd1419e1ee807aa0cb419436988210e3e1e0440283130b9e19aa832c5c30b8e19ac18990639012205c3c247a781f2047238cc51506fe1a4c04e855f0ae61f9c38c87718ee21e9c81c90618ba2102282fc7ab0ba61c6c3ff505d890a137425d505b8c5a116a82cc15d02c200ca82bc3f3075d41564188780a0a71f6c2a55051874a00ca827cfa91c060ffc7d650398bee40e2826c6c50692185c11586f9207e0c5a825c2c505f115f62b1857ca09306d4154824a8f2708a418b471d8e3a1e4a3edd0290fb5411e36885c706254116245904387de140a81dc6910bea1b323c1c6c520761c7c41087fb0f061c5c41986f70df219642e086cc8ff70c5432e87faa08314b4362851120761c7c41086cf0cb2197437b8315207f20cc81ec8250f0540ee3628781105e0c5433186f6a0730274127503785820c4a81ac45f0a951fee18b85c70d991ebe39a881d0f5d0c2e3628617044e1bd42e98833104a1fea184c30b00ea0c22819c6850be61b32818c4e10d4e40be34582ff0d7940b61558617068a0da437a902b8f1e40a6418882ea04f122c28150258a0e128a811c3750769) (ReplayFast.packedGroup 6 0x1b4c85386f6a4271594908c6b30d01483e23583e523ab18948ea520d8d3a15f2905c6910da512f626f84bca413137c2515207829a04ba902c1d50afd480e359859ca4030aa414151ff8d221b3a141c0b70c320a0a8fec729104147ee03c807509f513d624284f4a3f3179c13851f782a204d28fac21503ed43f60b38165064a43f28f9c2c505e9474e35887069e1714d48e94e7f9e1605dc73f51f1a0aa1e4a8f7c5e3223146d624291b4a3db07543028584a3d701bc27d51e98c5a17a28f3c4850945479618f835aa0830d2c8205119858a1a02168c7bb0fb2202425282d10d79119688c8464a3c717b434686d2a3c3023c06851df846a42528eec08920dd470635191c0a3b7072c136517987d245e28ecc395099d475e28d855aa3ab0eac22951d3868e43528e8c6af0c461c028e7c5f5213d473685386f2a3830d1c37b50bb86fe17bc349848509461ef43dc87e90f8615bc25d8f978b4a0e542cd4ef19f2e12dc77845a18b3616842ea8627217647040f851cb8b4a472626d86b8a38f429c84f51c5821a12a436991c38f7e20aa8e0c1a70afd46fe1b783aca37b427c8ddd101062946e62f784dd0d261214283837f094610143d487bca31b14848c651b7842e07c28dac4df097546ce30086990dcd1f863f08810a363180c1c4857ca32718048c951af811a03228d6c717102546ae10d830ca16f0f8c85b51a98202469e0a7812ea34b055c27c51a382ae13ea8d0c6870b4e1aea8cfc7230ed207928cec2a3054a08e40fa519b84760c9a8afd15f1ed946662d390738bde41ca832c1d505e540868329020a32f17d4369519586fe3ffa812c37f09ba12143499024a3271a642be51918d3218048c7c51d0dcd463630386e6a317023487c5189811a032a8c3c10102d1461623583e508a5460e31590e2a30318ac382517f8ade128c3df87eaa2fb17cc36951778c0e147c373517589be40728b0c3ef0a3a140a89cd101062d44d607580cea25718a487151298a9a140a886c5df0e0142de361822b216d43de04680d0a0fb040409750758d12138c35c507386fe15ba838c22b063511562ef8454a0cb3e9435b901ca08f0dbc1d850378c521c02389c7130e2940b626f86b89063013c8bb4825806e44aa40fc6c3226920763619064902f1b0c823481580a245d2407c56322c11f262b087c8901b00fc83e480b807e41ca3fdc6c30ff52016362902c90071ab487b47198bee1c622c6c5610b19200636390368fff012c89447fd8ac244e2116c03b04591e4e36387928fef00ec88646d18d861b4226bc23909ad1fd60a990748fdb021c83843178d8e0c5a2b7c55f0add043e01c810e8b1715842c541c1807607020e1c03b038506fe01d81be870700f41c14381807a0e02051c0370145027e01b809e814300dc05040a5806e0292093c04b024d049602581248253012c09441238096048a05cc049017102ee02480ba83cf01340f341e9809a07a20f2c04d03c9044e01c8112838b00ec0e24111807204421cec04f07390e6e027839a8def1b1437b476f904a1dba3f2c8250fc91ca641887288fc320c43f647c390621f0a3cdc8010f351cc640087308e77200439d47b590021ed23d1c8010f45005640780148f43203c3fa4767901e1d9a3a5c80f0e951d0640787408f2b203c3d047538f2a1d4a3e5c7e10f951efe3f087be8f571f843d547518fc21d423f3c8030ff91f6640b88148efb205c3be47bb902e1eea3ebc8170fcd1e363c687d88fa31e343fb47b78f1a1eda3d2c78d0f491de63eb87788ed31f5c3b447638fae1d8a3ccc81f0f311c4e40e87128ed720743e84765903a1d92335c80d0cd51cae405866a8e53201433545d38ffe174a117c76b045d0176395805c8e471ca402e47218e46017238ac72100b9005638a8014a2f70dfc2f786930812025c13981b50ae5435636290d486371b1c18d43158d8e0c5218cc6c706311b4e36186d2a0671b0c81946fb8d8a1bea2b8c55f0ae115ce2af8572a0af015c82b516d80ae45b27f0c5671fc1449e0299126a1f3014487c51418aca450276ec46d1db945662fe9158a21f015c88751138462444a877c62b21dd42661089098815703b405550bb8ac642ea84bc057212d433e02990cea1631854858508d8422423208bc041022d41de043907683e301540f841f380aa07ca0fac05503e907e602a81f88763015c1d843b580ae0ed21d7c057075d0eb602b83ac8767015c1d9502380ae408a0fbc05503ed076602181d8816300fc05840ad807e02b20d9c56903650dee2b3837a823b010408e411980820462066c0510199034602880d08b4715942d147a780821e9a098c053026104ce0298132826f014c09b413580a604d2067c051019d032602880c88197014406540af807e02ba059c03f0165046e020811a825f014c097411f8082047a2bfc5630afd160e2b185828b4315942d0459f8aca167a2cec5650b39166e2b2859a83af010c0eb41df8086077a0edc04303b5077602181dc871b01141c6438b808a0e2a1c8c04507210e3e022838e872701141c9503b8d8640ea2c0c5630b0116162b18584a2d701448b5514b8bfe452a85cc055217142260229088a2f3146c28147138e2600528bbc0e5077644da8bac0c9011e45ce04885e8a2e30174087873f0e450dde1d8856706ee1a02247c48d091e00ca8b7cf7f06ce)) (q (ReplayFast.packedGroup 6 0x36942b682d309422e2a6cecdb9139f36bc35b8d6c932b0bfc6b647918c1236743c885dd0ac61594326865305720f7c2df47919b3a4dd4196832f0bba158c2b286090dbe4e049c287090ca20acc154826119ce4e1c51189a7139e26541a0861705fe08ac3c88368a70f169c35289a5143a27344c9860f068242ac81f8800a70b36c42a38da0a70702fc22b53818ac6159432383df0b7e088c9c08d690a8e358a9c0d38106ce35429c0c5471a1936769b986df1b3a15242a38da49b3b36742a28d9aa6ff158c2b4821d03b545fe2f7837f22fd4df66c7849f1b5d4dee15d8652a6f3158c2b3838e901f019c03880ef01e2203a9bbc27b0561211e421884700f54dd69a686df17de158c30493691436158c2b2936f26e216fc1ef83dd26e736bc2a48da2a6e30ae41118d56a6df17742b185670c9a193c6dc825d1a6a15b46c7936d882e4dae1ea838ca6d306745f753678572088c327534f80824d3a9b2cd331a220b4c6b553638dbe4d329aec16d26b94d866b583671aa94d7667f816d06ce4d729afcd290ada357a9aec11f19f934366b483671aa5339e9ae8ce702d64934686535d82de05b49268cd0a6b303bc240515182c24d624a5c6750bba178c33d856500a6014402b894b09b2116c49a915112454d6e10d81daa6b305748594d579ada0d9c6ab53579b2a36a425b8d22a6ab063422d53538566193a418c43310614d466d8816d02de3444675934f81f6021c859534d8bc619ec281534b906640f491a51518a5e4542996c3df26594d2638490e8a40b1a7490250ed87a643b2393c72709d14d1e0d782cca68b18142be52a582a24a929a1c151098e4cfa876c21721d94d061b7838e8f371e6c3e7533f87a213da99ec3ef08ad132e26584cd0d014cee10a81f4a67303e40a68132a66f069c0eb533581da41ba193c2cb047e0c9a8dbc5a3236e166a999c585043a15f2998c603070e16121c2c5fd08ee0e1421446378c8618dc2f4532f8e124bfa996c15109f54cae30a91cca65317ec19592248caf0d8c35e46558cae175432a53278bfa11e432648038ac2200a992c6d3264746b435c5321829e04d28e3d1c721554c7e1d586b3099d4c761f1843aa637471c37953198c0e4c5e28f86eea62b0df42b7531387de114a988c7090dd14bb62f882ff037a4bb2987c72f013d4c363f286b88fc31ae43f0858aa61742ac2e6831aa6131df43ec880905ae125c35e530785fe0b52982c6b30b354c0e2db861b0c994c06277855ca5ff187487147eb8d6e128a3d5c4090f561faa97ec21d03bd4bee1ec8392a31b1c3c8c652f98e1e463a89ed13d06d14bde114831a92f708a44bd52f584460c32879c46b21e51fee81e87faa5e719e417952f1858a412c17992ef82a6046293ed27d10694bb62b886bb0fcb1f9440952eba05242aa974c51121914b9e2458680a40b181490246d58a121b52921c3b1075a422c92152e58266041608281030d014b8e04280e720de02b494a80c907ca18b4963442382a2131c0984415884610542f4475d81c61d7423141e78b12079a970c16b014918c631d86310bd14b7e0b58110a5bb17e42df52db8a9e153432944598d3a161222ac45508b14b66027804b1e0d1de6311870685631c8c3bc82b0a5af0d1419e8baca5ab152480e52d3896a2a9a968ca5b07ca2972967c20310494b3631583550e094b2e2ea85df08554b26292901ca58f182c90f52c582ae0c32961c7470ffd4b0624584cea24f040489352bf81f2046295ecf6d0a863d9295dc3bf0e494ae6348909ea56f17642f3826ca56b182434d86eea567104420f85e8a5630fa421552af8356076a956c4ff0bd14aae2a684f28aeb15d40ed52a9842207c2953c10f001a027a952c4c702654a8e07d8118a54315dc1c7529f882e0e2a94ec73b0fa94a6e04380aca5331acc26947458ec61d1239bc72d0e6d4a5e087924502494a5604280e701950c4e814905506251e463c8878f207a40a418952938d8e4a443f38787106e0c4a948c65f0cce4a3e855928da07e0c6a945c08901de02b2944c21903b54a1e10d81d8a50b1a3c28486cea507068c0e181e90ad6161c2df5281878e15240719136a4ff0d64063835aa4fb1f6435d4fc39f9a150c7e1527b8b8242aa93cd063100149de331831aa4eb054c171830ea4e7187c22b5271878e3682937c15305f149b62b1856708520f341c7526b9b26350c2c48daaa4d303a41478814a4cf1d8c3914cc980ee01e41864cc39992169c661525980e24962932c48b09a5498e0a7830ca4c317d4347909ea4bf1e343a7525d891e134a8e2c6912389496e35490bf0fde1ff292cc06f0619495e03b830ca08f0f348235255846617a2929c7d91069494612f81d8a49f0a3c07482bc8f83011401f84288ea71d4c3e0524d82aa047a925d0a70d9d492626e810d090a1292923c10f248b1cfc3a452438c4a17a2920c0e7016548fe30b86faa47b043416b523b8d0a1b3a8cbc68f232d48e62f7921aa46f1cc43a1523585820c523d8c6a30ded028e06f84690f62028a919c5f3219148c61a18227050548be41c882b0df21bdc2e086590da548b63519214a457189435983ab0b3548a60de86950ae1489e34786cea44b1a6c3745223846209c2910c2310545487e11885e8a43b18ac1a88706a4370dfc2b9521983aa0be290bd0c30bd1419634e9064a42b) (ReplayFast.packedGroup 6 0x13c4256927d2536107412f8cff0cfa19bc179934f1ab6446c6bb8d011ae234646b9820f078a2e1c02580e30e2a064c9614cf3827218240f185a90ace158c33781c5071e4d942f293710cfa15a413981db059e0bd407d8155216602346ad8d771ae2336c6ba8cf30796083c01e80db0d6e0124878877f06094dc6021803f04e507169b285a90c1219bc0f186ef0bca19f42b1856900ca01b4039807700f20edc93681c524fa4dbe13981db25460bd293ec25f269e19f433782f3135335dc6ad911b1351071693682451aee356c107814726de097c043929b269e34ac8598421083a49f488d81011ae235cc68c856d01c6012c0e2536fa5464222936c5e50cfa158c2b4866f04e209b49a7926ca6cb16a4304866f03c61ba432393639ab60d9c6a552898ac615a4944535d82aa13ea967c11905e94afe93384d8a4df0f5c1c7526d85ea076a933c14d257d495e1aa8706a23734041698d2a8b5316a46d8c5650ac6088c92b85be9287127c4a14d43883a02b22d4c5a90c1219bc0f186ef0bba19f44ca8651043e097c6a049a98ac615946d889a89a830c24937830c9a4b08241018d24838b499c0e24cff807a00ec6974b9587920f146c24b938346446a5c3c5630aca2e545c885a71725265620e894781de4a6a434c153254516a6304866f03c61ba42f2870f0aca15a4122827304e2086c2d582e70c960acc16781f30b520c3409c8157211221a46888d8d1b5633fc4ca4869a6c6251c07183c90a92361c6a18ce5009a080c1ff88248b5315a430481e30bca09cc10d85650cde1ba413882b303e616ac167864b05ce1c3c2f185630ace09149ae83f724da0e3c1db83d7211216a46bb8947170e05042d693650a92138c6718d4110d24b3a9b2c56524d6350c6728863259d4d762b18567072121769ae87208b5342246bb8947170e00e40a081130e861cfc2d485ad81b6038c67145a98ac615942d48a1b10ba28642d690f08b534d9450f88690b5243c29b2c5a70b62218c3904947928e284a9b1d27d1a1236146718d4102820f1406d804d04064d7e39287210e5e4a9e39f92a6a6bb1cfc089535b88420e4293ec039007a3412844ccdb02d63402843c01f00be02b26d4c2e70b5534de0a98d0d843e0c3267fcda10a9236aa673c0850199325684381f49927324c6aa81ff1a89324e10682031a6d31c66388d9b0a82367a638c5490a8636a25c3cd0b0a9234225aec74d0249283e3f387870631273e038806f061d251603b8079061d250e21884b118e1078e0f1866f0c124d8c8c748cb824a44bc274485f81f60472407c2ff13791e462b18565044616fc03b830e83c70cbc18481e28b57158c2b4935a83c74dd43c8880f128e066c0cc885f065e159446586df139e355c926825d03c62e4c17f8cd902d633fa0f1c5630aca15a412285a70b5616b45c8894512861c8415c82b305fe1d7c0f98b5d1a5207040f18d38928f158c2b28a110b4e283a465cce7119605bc67286b719b1232e6b486b71b49203e42f880f0f224dd4197860919d6251c5c38d6b05fe36e446588c913461b7c9a84b87843e49d41878d1100ee055c0b58dab26f236344cac49f13ed251e2f285630ad209bc9ad936090bf203c3c89375065e182413382610612217a3bdd0550ef5217e2ee85651aae4d8436f8d0d128e169c5c98a1105fe217c328935f00ee324a4a3c5631722283c4a382ff02da4d3c67f480f8f224dd4196832f0bba178c2b185650c12203c2df807707ba0f641878c950dbe194c1308429211226545c350899b46363c1ff8cec992b169433786e70c8e1c2464a480f8cde182440786e70e120884111807526ea16943c8832d065e325664a885f823e217a64ac5630aca284450789a3142e272c352868706820bfc93e90be90bf4d74686480f8dbe4dc23c8c5630aca1e4442f83db192a203a6d8c9a70b4e26925c5c13d0249203e3c8885f07b60cbc2b185690c1213ec926807502ae076c40786df0bba158c32782611ada344c69a936f19da0b4c0b589a4901f0cbc2b185690f22217c1ed937509f601d40ed8157249a159c1c7866f0c121b9c5c5880f26be357c67f8d69094205b44fc4b8b9a2236349b28b8b1b61203e2b38563071e178c407842d04c24e1417f90891a194e161b38d4ea1132e2c1b38cfc971712840b689a0901f203c2f2864b253609ba42fc79126ea0cbc2b1856910be01dc03c83dd07aa0c3c0ed8d9d023e1b7c5c593870d6e4e12649c4192111217e3c893750ac615942b3838f1926138c6c3885f192b19149b885be90bf138c19785630ad232540ed885f0c9636ba42fcdab1a6215b42ee85e50ac61824327826f0dbe369428584a110be4d3c6854c95865e177430480750572047c3278d0b0dbe12846d24c93865e4dd46498c9527124e1c35b832f0bba182415c864f0dbe0c249c25387a70e1b7c6dc5389a7121e4264ac79126ea32546d593898c8a4dc264ac32f00ea047c68585dd0ac6159430485a50572193c36f8da502da27ec2d389f89927159c2b1838f0aca15a40ed85bf1926361c6988dab0ada06744fc4c938aca158c2df84e1192a1b7c6ce830f029e4e046498db8992b13842b285630b7e4e1c35b938519260c3c0a793809927158c2b28c950b4e324a9c3c5451b614e162a28d6897172e2c6d553818cea19ec2694b8b8ac6361c6988d671a16))) (q (q (ReplayFast.packedGroup 6 0x1e41ec946ca8e30e24a37c4f70aad51b60eb857ea8d7137c7cd546985fe2deaa33c30d05ed4cce2c2933303ad519635186ab192d437e1a3853321bd518e2fe861f07ca3b742299393268210a286cc62d21b151861f285fd1dba4e4c21552cf810e02c2825c2c5259e03ec825928705e94b3e16292f103b201d410d92cea8bf17fc329514d8c3619448a69140a5e719b497951db8466476aa2ecb9f06822f72a2dc23b212904c607c8130a8b34c8409a814d05e9515e1f485fd21f951568a9882120aa40a434685ed237a0c5c33185cd2155514e15486548ae317b43468570a8a30fbc87e544f87ea00caa26c49107e6140a856c3e92159512e021806b008201a418682f0a8933504179541f8066015ca0f5447839606caa22c5fd07d245e4a21c67b0bd151062ff943f846a09b2507c6c7141d50f60de92f70ef64b1aa1dc2ab044e4592a15c8210b9a50aaa1cc2310bfe17a23efc5ff07de1f7aa1bc48b22f11bae28e86ed0bb21baaa18c02904664b8287fc609046a43fa892c47d2249505695c910110014bde16092f6a50707f494140ff828203fa1c0c3c307010bae0a982eaa5db1a54976528182924a021bbc05706ed4f961de9414a3cf1a3c8f352918d464f92903c0f9240d17262e49290a83f188ca1853ed8a3e4fb29ccc0d927310e761e2839ca6cf17fc9b352df82824b7a0f3c20303cd468635291a0a7570544a0f4575843a15d2073c0e727554e6e1ec939aa78b085c9e2539f87ae4e7a1c2c3e70709200e3088802a60717e49815251843249422c6c6a90b191ffe09d87fe8ffb1aa43fe47f580821fd2a0dc0e728354e4e0429392a6830f349a04ce781ce339aa1ac3d726f11de63578778a3db1a748f651bf879a46fa8b6c3cf22d942660d39098a12f0f3484b508d80864232a19c62d018e0a9aa18c6af236d50161649404a60f05ac75452c78d164c1a209d2c7082609baa17c70920d150b619e913d271d488e1599222a857415418d51b18b7646c2a14c66d269148961979224a84f4ef42cd54258b82171c947542387be13eaa10c3e9204d445610f9114a83f1324099536582a64d92a0ec0ef01651fce3cc87f2a6cb4d9407e541b810a4a5431680c8a6df075c90681d88383080c2b681a3038145ce07480cd26de45ca11ec23d053245caa0cc14b0e49505e2ff8650a82b12c429f84eaa82703b49f3541181d246ba3d7c0d500fe10d42a193990f5e118aa07c5e10bce116a07fc4a101fd50361b38eeca81703ac06650678442419aa04c095012617a2a03c17502d150161638032a80700c40ec52a9834e4aa2a00c61f07ca4ffe2fe85e8a7fb0b049c7877b05ad1e6e0b2803287031e6c1c053fb8bfa0f9476e93f985124fde0748814a3cf144c8f353f587c610129f9c4e30a121af433084a2a7e3159c2b2867b0cea133c9f7c3cf075d0a9639a874701760034091429d854a178414e53ed87d2181c28186710ddd4fae41d86f8884f109c215860326814fa6015802f02d14f9e043906ea7cb1a1498d53e3a7c627dc28989daa7c7146428b8c4aa7c3186c2cd53dfa05242c23e4c3990b4e1f22680c0f71a014f7687887cf09d5422e22a9047277a422c3128456a7b70e2c9de837108a54f662fc857e822f0eb408b83b0a7af01fc06a80a0a7ab09642f453d386da49129e8c43124894f3e95980aca79b0f3c22583aca7970fdc23153c9a1e21d6c0d04d4381de350a13ac53b09f509ae13585db04e94f1e2568126a787041c9e1479b8f3613a29e2c59503e94f0e0848680a7830f641c7534587a60ec20edc1d7268a076a9dfc42101594ef61b783cd07154eee20c8480a7731ac49c8524587760e6a680c13b248a34029dbc07f276b035405d53b38bf2193a9d8c3d107594ebe0808132a75b021407380aca7574a541a78ce6a75303e495253a78c521c12405c08710154e9607d9386a577013c95d41ab83560b329d1c017003e01ea07ec0fd02310ba617482db0d014e861dd843108c54a9e39692a6a73f10841c5539d844616fa175c11b05ba0bac34042e382f62e2a08bc6250b39022e17181168113022404585e8a73715dc1c65399886a05fc05d52a187b24a829cbc27f01714cde1089336873b0db42c4839ca72b06348d7537b8bfe4dea9c9c0e720dd1126224844d0bd14e463148706a71f0cf4400538d8d0a427a95ac32f25694e2e1b98390a6ab17e48a2444f8c524d543824291889e11442f4428985120a442f4538987a6165482b538782aa04629bac1fd0346070a922d24502214dbe0478289019903fe0b681a101fe0442833c0f120cd4a7e1ea929ea6cb0bac08b52e184da09cc07680aca5870d946a5527d81b64b82936cdab0a8236d28a3c08d2165446e88d8d5a9a4b035c67c4d198276340607b812299e70f6c27d4b95972a36341e08da0970f34948a38d328b5305240a08d0a83c7039c04280c8838b078c2f28609038a16a4139821904e116a630481e3038a01c433786ef26ca177494d841d0b52086432845a98bca0ae413641c58c1219bc0f186ef0b52071402f8b870a3e4a6a5c3c0610042182433781e30bca19f42b1856904e64b3c0ed41c58ac6182433781e30b52179433e856924da071403780ed26dd071630481e30b5249b42b385630cde1bbc0e2838f26ca17949b8807b027233cc043929b269e42cc290810102b2) (ReplayFast.packedGroup 6 0x134c268848d075d4fee9fd9158aa2f18548e3551597be359636391bd06121a2424284df0d4e51ec6b28813100e0b045ba551389be2f7aa87c3351efd530ea0494c2a2ef26dc0c88a62995f18ac83d4a739dbe05ac71a488594e622148bb8b8f8cda43a257acb8f195e50f457a523da47a1dec91a4b0da97e48d458655039faa39a40c18efa814f11b40534a738e1222165f8950f110a2e8c443c16314c52216344861d110a543c4db85170d9e208482a8a63110e1c1c1aa94bf1635221e34485170d9e208482a867520f2089418b83632a0522161f4861d0d12409c35885050e0e543c367882120aa544444294ef17452216442888728ae29caa88d4bf14c651c458d550f832226daa86c3210bd151862369460aa17539440355078b6e1942a81c8270fb251ec5ef54ef8d62432a86dc61d08da436aa76c46d07ca10a2a73c3d507254c2619683092611531e07b813b298d52ee1aa9390a3370d448cd54ad8c46166a90fc609038a487aa4fcfa91f5e52561eb8392a0bf417c9fa54718d62468aa36c6990c02161292bc04500861612910d46d293d476635884cea37b0bfc5ba51a38c56495a763c94523452bee27194ee887f10fc3868c04887f1c34a4a8ec7087e50dc28d85fd08f20fa4212837d0856025c8de8afb0c425134a0993e70ca201bca3893c095f7476441387bb0d1e2bec24284df0946145ca8351d98d1e473c3678517131146f628d85fd08f20fa4212944d237a1884159907b282e158c9e051bd88f2146c2fe83e9084a0df434791bd104e20843dd90551382145c9049437297e2d6a8dec68f0d9e145c4e0443f8e1a10fc5df458b890a52b2272c1b505e110fe7639495087e1c34a81882120aa20a43b9870d138252ec56f443f887e542ca4a8ec70e1a540c41487e909c910fe21f950b056617fca4a85f30c421c3476395031042415441387d90f7620a43f887e92a021a3c18b91bd0b9a19a433187eb2442153c2a884ff09fa1944a1c85a50aca158c33a902d199632d48ec858aa4435254347870d2a023b1ca8188290fd2209c3dd843f0cd21faca85862105660c44364922108262fea910c33506ce3d3a21fd50b0c4252542f98ec70e1a540c13b88290fd2540421f84e5856608c42ff85f30c420c4434786c90676444c91093ad066a09bc20981b529cd10fe2ff8245105a1c744109055104e1f643dd88290f5a1a3c1b48317237a03842e685d10cd2198ca6286bd0d7653b427284e7041a117423982b1009e012421f8928aa1752543868ec72a06208482a94bf164912f624284bc9d8f1c34a858bac9c2b38540b58ec6aa171c34a8281630151542623c85fd2563146c9584afb95f652d45ad5507931652d44c455058e1a2702a80c5132a01540e34786cf2066540628b89e4a9ff209c3ec947aa96b17d48e782ab044e52d441454fd8d72126c2b747eba0e60dfc3f550498bf21944824857ea9f7137c81694f9a9ba128aa76c82d0e3a209c3ec836929da1aeaa7bc5a50ca153d6310835ea9e7072c13740a787ca187c2fe84531dba4d0405384288153064453640a7814e02a406454f1844e0aaca4b40b1811202c2a77c4e509ce4f22906c5f9241953b62d282a90ca14f761e593dca9d7501434054e9a3da2feaa73d21b17f553962e78667063512ce2598808a9c7533c7a054e186fe4fd2a6fc62d08ad53762d2837d0af9536e1e193dca91311aca4454d987c61f9aa6bd4d50d9d42de2f98619216d53564109055297d534e02a80570b4553462f3826e83e701e40f9428386860a0aa67c3631eb1533635892c0a99718ac8e954c98a26145c4e154c7a48e048aa62c039007a12a2a61d3c302d153061f790d8a97f0cf41158316a3631a748d854bd8be215ba91ec2ff247952ee114949706ca1e4a395c4a30f7e1caa816c689205951ee344947aa413121490454b98c5a0fbc2f4523d858248f275cc16b1d7152de3168452a05b1a9c81654b58ee60932a59d44d20b144f689e92f6a9630754a50802b25c151e611894792442426413654af9f1e1e12869d17902c205748695447858e511aa56c4df094952ae11287e6a613217c7544f8f8d124c227c6c3d707153ab67c68ead1f1d511e1199446882708c41b8860b0462158c8f681d508250dc62b1860523da0dc4a5054a98472529e0f781b2a94b010c01f826aa93f1164a4f857ea94740f418b4e5982fe396225ec6a7097952868f69205293f0f641c5549da07a1e4a90cc69d243141e62fe9078a9374ef42c054998ea205caa4bc09d0bee093275fd48b039642d487e4e0b9d7e05ac70554958e1a1c3c60354939bde05ac74f54918bee1f9a7c6cf8f093a12847c6548fa91e3be40bf8e42a91f05ec0bb8e669d5b3ab424d8eaea3bf0ca48ef5469a8d2300aa46c0890159522e970808704e552261f290d886e30dc42f4548781da02caa42c5d50bbe1092a41c371072151b60e78032a6674ccca36838aa9030dc41c5434f869e516aa3fc3e10bd151f602e87b708c53b262bf8583079a0dbc301838a9ba73b240b6816f1ba551ee35384df0d7951dea3b8c04a887015c1d480329e7f0d8c79f52fda886140a7cdc62703de06cc97e859c9f1f3e6c758849f1f1d3cfe1b28f3ea8f309c49d6829ca8ef0bfc5be522184e24eb4910547580a601440c750f9853e43e4153547394da0d0c592546da666)) (q (ReplayFast.packedGroup 6 0x5442443c34117e51e266318c5b18c2303c61f86a30bda0d04a8b478386821e0a37fd0270bbe438a24ac5ef2435047e2f383f307ea4dc401940b195aa1bfc4db80b1237a0c2424a8331110a058c5da809d0322380452980b3021a01bc08f8eb48dff02c48de8309092a0ce444286df136e2ed404e8515259e37fa36ed32f17e514e6a0e94870ca502c624a888501620cac29185390de21c4436e84f114062f7c26f901b27c6145463046dd816214e444386a3110a125419585230d12411436e8ae915fe2bc42f995168dbb02c444284950656148c34485390d4641144438bf123e22f1229cc49501620cac29c86dd02c628c236ec9b709e222142918bb509aa1b7229cc885092a02c4195852302c614e437f8a168a7314e456a46ff89161ac48f790268a73221424a80b106561a243368bf3176a4874a5540b1892a0cdc29c80b10dfe1b9436f89b717462b541a084f1110a08a45da95130bee02746b28e310166521c8ab8bc48dff2b542788885136e2ed428a86dd813a544c9678e2c816345dc24a833701621b7c56a89b709e222145f98bb517be4b3404e84df163638c415594871ecd02c624a8337110a2ed44db8ba317be2b54278851509be406c04e84950dba13c44428bf317be298c26f8da51fc638b437f80b08a73125419b91770a721b9436f8ba3110a1e2456a8341176a08a42fb8d65136e027437888e711d22f141f7861f259e05740b091511c3a17a41ac927f04724144a074789a5fe2fca29cc495066e1a6c8bb8885208a409ca2692cf02ba05842ec8539113e1e244848c0f15c62bd428a809d185e0e441bf8e228f1322149678ad5068212b40ba888504522ed428a85f7013a3594719878924be14da44fc9cb0682261229cc495066e1a6c8bb90270bc60584a26848b110a2ed44db8ba30a72227444f8b01280a276e35886808a73145444292cf095a05d404e8e3313b6497c29c49db910a4b3c24a83370f12298c5f9478982ea385c3c9818b0f1237743a887ff02e526164e5898513b640e44f54a0389e2148c50a8a0327c64c5a50bcab10322285a518c985032228c29c3c5fb0e121b9a910d1010f2547c630a951c900b0bfc3518804a07308a42fb8d649f0b3cfc7c24c3389e22f7c26a946a95eb495c9104a11910a1a245da8beb06fe128c5f887bb104e45f24a5c3d508a5139630e8706892b12540b1917685071ddc14144d5a7c6318428a8a148933027426f8e08892b2e8c56a8af506821bc41148885092a2ed42fb8d6509e2544c7d783590c4226dc5e2809d24fe3824a0e933c892b2bd42e48b7518662bd4378869b068208a43448885176a17dc6b286a30bf612541ad84d506b2188424c44d58916125c26a944b0d02252c8a844d589b608a41a086a3057e0b24404831b270e1f643c386bd0ee60bf44db84e520711266378835b0cea512c5e2927f07de52e482d91f12812057411c9050892f122c0c584d2892b122c1a08d6f092e1acca138681092a0afc16484db270e19aca4f84991d6d125e1a092cf0f26380c3c5809d107642fc50844959f5e35bc34082bf0cd6125424b8fa91d6e4ef493384d4a85f010c02082f8a3e3015c22d89229acb18541f1929298672bd437887111aca22146078c330a2654b26b2caf5068222148f88bb495eb54bc5f98af51746298e19f833d14c62c6c5c8c70925992bd65d1861d110a2ed4384942f1722438c16784f11aca2bd25c8c61d0e122e4289ec2ff227954bea879533067654bc5f9861d23a554be278888517e22f7c289952eaa6f0d647db5535a9aa45f2a99d50f174647c65f886890a2645f441091f115a954be26f85231f95486e17e837f0d121f5c3dd921b20e606d435b82f1021612aaa96c5231fa504c60a68130aa1f22145da54b5868a54aa7d1c309237a3e8a918c2ab246152ae5f88b1b136e0274a5a54278c36509a97dc5fb0ddd45ee3d487e90abe17bca55917a972341a42fd92fb0dd23eec34d837f1721509e2db94270af91eae063829c812f17bc1bf85fb0c420acc90f823107c24adc13881b5012e1eac90d52fba5f60e4c1ea864ca62f137c80d4885aa5a1a8ca87952f07d2181c98b91bd06122214a99832d110e239c4748ad5100a2c6c31090dd21fa3572a99c3e90c0e356c0b190dd110e0d7c7b8552faa5a4c5c5ba85c91745543e98b8309237a22143888f7f2a5a543c98b8309237a2214388816314c60d1c18f8f8aaa1f4c5c18491bd110a1c44a87552989e23e7a98bd529262e54a4a96952f110f0d1c443552f910a1c441f495292a5e2b54305832923be35e40b19531a1ba0d7aa97c9b707d254b435195290d1217f45f885170bea5474365861717da2c6c2b290dca62f181c34d832b262d54a65d1952d06820fa44db952917e2147c95a8ad50452409c5ef83170f1620ec8589461178954a61a086a30d12549c41090292156064430b861514c62c6ca948bc48cd71b14335552d910a2fcaa85c6c7207a542aa95c6172155330e6618cc6aa5311b486c52eba5d62082a93c5170d9d54961128316aa47188483d4a43868e290a7c7c6df1d4517261a086a30d8a0bfc16085c91f1e20263c295228cd7172433588090f16548e41a930a8b93173c2e44a43868a290aa90c18f011a0332a8fc617068a492c85550dd8c424372a8ec5f5238d50e63109438aa370f5c27d551989f6) (ReplayFast.packedGroup 6 0x1c9aa9fc5fd2a7d13562f884d4aa8f1a3ca93550788e649caa76c5f92a0d509e3559426a4731a4c91c46dd8d1e1b72914c5fd29d941ce3499072a20f17c491450ff865a43fa385c70b220d0b4634582d0aa8b17f4327554396b22d941cc8b489c430dfc710510d8bde5462883c51d220e1b9c872866d2219441e2ea85d9220e1c02209c6210566104aaa0c3db090125ee115897aa95b1abca56525f87d2181c92f553f88f2194aa9ed393208e53b283fc46d08a51c0e380907f0e053b269548ec8aa7706b40fc4807a5521672394c4e30d12201c3945515809e012c25f5257aa2a478a300c60124ad54661bf9518aa734d042cd55338b6e1602a98c06f09011f962d38c2f0fca41d2607c625181d54562d39514aa5f122c1f79045263e15348ea51eb80e647aaa96c0c720b5417e1f1905eaa33117c9fa5515a35a41d2a7cc4e30d121eec3ec94f890271c3497f47298e52204c3dc94f9a9f241d2a48d4290dd14a5e07b9296a37746ec36754538d66514a607d491181d544e2fd95118e1e1bb21c6c36f07194d4e2ff862126a530ce30a8c32aa1f1594313907aa63b117c98e55078c36541a98ac651084a169498a49099026204438b90291211485e30f9216919704fc46554fba75a115aa6cc5f329b153762af85ef29631b1c30b822b0fcd52ae0e59430a9431f64404549f874e4162a4dc05302564492912c609244952461d58e30a8f342ac85f8615191151ce118862105660a7a05ec3dd222602f4240546b89c602c281ac52b20694be62fd92f8a8c70c44198545387561362a27c45d27e9509e30a852f0df54c2e30b930aa8471acc24583ab282f062c26c53098a364c22a0ac23105414f8e2ec85df0c9d4c5e35986270b394c2e30a8b48a61311e42ad51cba1ee4bc2395c55f06fe1caa523ca3d2456291a1f5d27b2396133a1c3c60307d60e1c019519789161acc8bb9197099d4c1634e8bb4a5e302dc29a8e70870f0e1c2124bb58d122ed2970d1392a4d4ae611a82bc95eb17e434e8af4a51f50948e3521f8c5a487a8bbc56522ed49ee31393048afb1acc2be525f8a3e439687286e6a437186c35985b70b3504de2af85ef0fcd040e0818136a42317fc3274a438c36290a8ffc61b06e147c6a2185a28b171a242c551ef858a0be407d92f0a3330e941bd45a1a552526a2bec57d277a16828cbc2c722f70ea482c5177891648428abc3cf0901414601681689f4717ec34c9426981f122c6074f97a2fa399685390b09c631acc24584d9099e166c711c12b2845385e0a78132948717e45214da58c2a4baa631c22b14613186114926122020c6a62dc6c7045230ca61fc3e90a3e409a619c3e3292130be3449198981f1acc1d5931f224e13625e2c46d28c52ed624294fa972f1f643dd86890956537435c4b0d87c645ea3bdc2c1045206f418c877b05b12c0604e837f0be21fa43d4877320e6102ca4b85a508ba514a57fc34915e3185c115928e95d350240b44ae3a3a6177c8134ab19dba148a531c17f1cc9290e2db864e946318641f187f8942f48848cb4a15a08a029c2914a118a2e47fa501c5e104e127ae2fc857c939717fc1374985904e1eec2524909a4f61b4a473c38706f5221ea26944f0a05221681490552615203630a85350de51e2691591cb263d15d62ff827089ab169c91444bba2721b3a1b8c6a709be12143e387d909763e5c816426b858247f495c40b184d646f4184857509aa0dc4058832d038a1824442878902c60cb41af8f71148651ca3c4c7df046a437431082b311ce0fd4a20827101ce203415080ef20da0bec2db941689ab15d4388826b110a148c26a8fa28aeb09ac1b880b10f1246f42ba89b7021a4c223c4c78904d646f418488850a4630ca3c4c37104d6221435884e5061246f429184d5063e3de21b8cba306e213c4135951486e30dc45d146dd8a2645f21b8c3710aea17245f9457584d62dd21b8c6b1269215d43c4826b0d12543c1b88bf10be6505458d4371972e144c1b845758d624d2405894710d6209ac8de8309110a0cd415985ff046218ac6ad827104da52e494a82a120da069c17d94270aea52b4a0b83cf26b10dc65cb917d10424154586426b81620dc434d8609038a4ad419786e904d6477c0b184fd09fe446437e953084d72e8c36e888706e202c419786090dba09ac27892b50a0a22143448bb517be137c7d783590462025ca588bea8dbb0dc434d80b1065e1824988426b97461b741b880b1110a1a2413548e9a77a1342473c2b328f109ae443869b065e182437492b50a0a2fcc5da917704d62fac1bf85ef012e0d6458d949f1f5208ac26d93bd0726359426883d5178a227e0c4845484d72fcc8f6920529420754a5893bd0b4a18bc32286470b6e0fcc118845304d62f145f68359275a3f7c92d84391cc91e2619d833d29962c6a36ec3710de21b721b8c0b1110a0dc4194852309aa1e242788bdf09be3f2a3c4c5230652512c3c487111fa51e26822816506520b140b3823523361ac4813944d0bb24b840e590b5283e019402980612a310dc6442852309aa227c388837109e2544c80d4371974622142919045113e1c4426a80b10d12221c7f58359204e08c4a2685df06e20e443c48fff06fe2faa44fcba3113e221426a852301625134a508bdf090a137c508489f97e2221426a86890d9e208482a89b70322)))) (q (q (q (ReplayFast.packedGroup 6 0x2b142f6855f0d065684ad28c310506317c289837f07c628c436988290fd21ea491c8409036a291457e809d142529162ff8329291528c6361822504762d7c51888210da50a0e336861d21962ab434186710cde17f452283e920f242b486e8517044a2bf45af86d305560a0c41455a5975218740cb866d219606744ba55a1ab3e18743368ca11846432c0cb8a9aab3f19b4ac85599814e148a82fc37f0bde141c82f40a7814e2f12acac9932b27063476e55918e1a43a2ac6c3ef0a4650e45e255878b7e1952a44c50729112856a1b8a14a9131214a4452838ed21d8c94152479a3203dc923550f87de0624a8394d39dba264aa44c4dd0945417e22f905ea41f0d04a2a50b7869629a2665c16317fa26f45d486f506322c84114950f15b52cee1bf8ffc958b1a6c6014a45a2f2284a519c519216d2736289851713c1264e2919042930f144c83991330da524dea6a9152924b1c5c8a944078d3a101c5fb48b3a97e44049c647d18c4241e2203c69d17aa561c20380b1250a1f4445948b78d460d8c37b48b3916656423e8c68319961a8cac384070162138c41387d90d7a41d410785090f76563c415871b104240a44e6869d0c36161c33695930de6152c1b881470c2a038c1e485b30fa201744928c0f126d22ceac38ccb080e02c430b86a32b320d146654407a91220848148ccb0d4652d44c38ccb0d3a101c1a38341148a058c5974407ab0e1a744c3920f158a17d44c98517116e22cca4488212052209c3ec88290ee61ea429d8ccb0d46273485585cd0b9618545198bc50f122cec5aa809d292e40b4a3d8407055e0ab418183c9226d483e34e920f13711e2634186710f11483ea44882120aa40a44c38ccb0d46561c34e94d30c2e1bd4855920f0676477aa69c6a30d3a19bca698b2f23be0cec85586150fbe2d12a69c3412156527e2e68316a41f52d45974a33a96a2d124c3d587139a1a74313920f14661b74341866f130e549c85689dc94671a744e68ccb241e209c51986270cda54bca4f8be10a660dc2a4fc16314c928ce34e95871996483c41090290d46569430a90ab0676567c519520f99961a8c34e920f178e1854a448821205256548555489ab0e1a7433886dd22f22eda991d0b10a5e0dc441a520fab0e332c4e6869d241e2f849918827106a1b7486f8bb729122992991c4df0cda189ca6986a30d061f641b886b90a6623ac2d28a650b3a166c0f7949ea41f332c3519587139a1a743418671241e4c7c9158bb709b6169499186dc99972734ad08ccb29af02c421f91d099971a74665958ca44348ac32291d499972734ad0877906aa332cac385090d061a749104ccb99961a745d25221a9ae2c7275fd22b263e388ca294ccb939a5684311866d21961a74ac64c35864a3afa572d22124c127364e695870d3a19c466580b115ca1a8cad394b510661c5c36e8c34ab4f273457286a32b0e1a0c28b951e8deb185c11583490dea551a572c69d15ca2fea665cae51996568634e8bfa99971a74ac389cd15ca332c30983450d4a5664ac34ccb8a121a0c66586a32a3d563e01c803d0955492e1d284d8986b45e44ee4ae58de22e3c21f80b12b0e2734572833d045644e49424ae58de22e3c21f80b1032e2b92608d1ad0db92b9634e8ba50c3a1a7433690cb14c9273634e89cd16392ace1ee85be94ff17f486e49cd8d3a563c05889cd0cda2fec3158a19887e1c024e6c9cd0676561c34e89b90d06145c5fa924b217d2736ac895870d3a1a0c53f95a1139a477c4c38821205242fc50c816303222aca4c3c6cf24c2145c4c349cd8d0619bc61a89cd0a2e1b2c2f985f51822188457255a1ab0e1a74ad088330e2e4984aa386dd0cde2774a918986ab431a8c34190bf215617349708a1894ff29fcacfd5870a2e1a74acf83411399567e1a3816312e129feac3958f01621a74ad0959f1467477c0b186a30d061b3c4109029101a20ac3a888270fb220a43d4867112e228cc8bc85f514fe0f8c04e836302e6102424f86bcab435684ad2c69d178d56861a395912b1e568405855a388e65302ad0c3ef0d3a11cc86c8a64ab3f1a74acac3411749564634e8b1cab1f563c0ce898aab1f563caca9590ab3b13c47f3559b868256668559597a14e4a12acac6832b0e1424352869d17f6183cac9924b0de52b9683d8ae4ab2714ac29685270a761a7434d8a65178e2f8482280c71561564634e8bf4ab1f1a743368b1d09ca0d54ac6c19714c928568228523142a2f12ac5d4570a455626a5a903f297d561e34d869d17f1091e1238408a373117c1f191b8ab0b18a42295583811a461aac0c4532aff0f441d8557d811a05a2abdc2ff06d155e674281771e251a2e17f868b0d7555de1f7952ca32b14548ca557589c240baab9d0e90cee45e2ab8c71723c555be35186f2aadb17ec373556b847252e2ab4d0a70db9559e81494b4a0b7031c1f79059074a416aab1d5631739559632886550bf61c42143c213035a0a1c0f85563a4562e824e9c34713a52e4e0fe8b92aac301fc05c555f84c2504aaaec4fd0d014fde07493f70c3e033aaadd3411fb555661b28f8aaaaf17f4328864f2aab11e43884771813a17dc3b85553887e02c2aa8c43f0e21553e1f2846d084955361af9094aa970e9c35a50eb88da187c87551e9847647a2aa4c5712266478a98ac42b28264c52001c8cb0006) (ReplayFast.packedGroup 6 0x18541f18c5b29621f9c116876308c22b745ff89bf0c3617fc1598515289e1942230c4070bde157c41b83e30fce08943f492390076066483985b10b5e30bc1bf87a90d3a1a6c3378999158e22fc5b285150bfe2c3430d93f50bd20b94177846129063b4c39181431f211c6e522891088cb291434d8bdb0ce21a6c4c98199148a02c4a3587d7033a066434186a306821bdc41a87d90d7a0c0c20390750b62169c2d785a510721c6c522869b059e152c0cf8bbd106a1eec41b87a90fd217bc1bf9519291211946444a778d362eac522c40722a625042038199123a1e04351869b0ce219b44138821205243ec37994b5174e183452289932a5e568c59583711659291630a8b9c9283058c3c0491d8d4629123ebc50b0a0e278a3c0c781155a066435186f70d360d1c5354781923a2ab40cc8781128202c4203869b0d0620dc41a87e90f761f643eb8a7715da2be42d3902d17cd2be66338cb90bfa11e428d83e909be121488e842495db0dfc6179209197129de3eb88370fd206643c0894101622ab4203869b286e29dc6178bfe8faf06643c0894101622ab43eb88370fd2186c336883523fe2bb4338891d080e1a7453b837f20e616948a0859b26822be47fe90010a9e3fe426986b71f2208549314af98cda06644a0883523fe2ab4579c69b17cd2bb6203869b0d0619bc2fe84790a3650dc1f490ad262a17c457c4a77955a29d634d8bbc8faf2ab43eb819912821a8c37884070d3a1a6c3368a7714ea0d1c60a86f706fe20dc3f48c2f20e630e42d2861b0b364d041ad8fda94eb06643c089410162146c55687d70d3629dc0cc8781128202c435184070ce219b48219437183e30ac30a880d09be12143e4883523fe30e248ec69b12822ab448e8515137d247655687d70d362eac556869b123a2ef428281990f02250405884790bfa101c2f88245155a1a8c34d86830ce219bc82183e921ba1094985837d0de620dc3f49315297a186c2d38bfe923b2ab434d891d06522b7248ec6f10d3619bca258af306be0c943109079123a29d45764af3a3be2b72556c19912821a8c2038af30a2e2ab437b8af7868e258a579c683080e06644a08af30d4617b43eb866f23c64854414882106760d1c1a287a92052299c51c8a590de6189c11d91df0b9641e44b18a2921ea296a579c5ed0d46169c87d8837106a20cc3f487d90e2e53f48f14ac5a86e259a1d2c3a508a529d62ff8c348faf066435184070fae29168a9882120520d0437b47d783320c443c0894101621bc4203869d0d3619b41a08a450fae1f641ad8a7517ce40b42d391ff17fd29d6a1b8bbd06fe41cc6178fdb0b4a2ffc30d9538948f19c433684ce948b0d0441a87b0929f0fbca83494d87c653724a0c69b17b625344a08a5e929b14140cc84070bda1a8c3418671129a4c6c8218615151125362038aad238206624a0c1990d46101c34185ed124f0d1c90a4781832e1e02232d58f124e1c84232873f06fe1fac2558489021d249e4a0922b124d244634d8bda916f291c52046578d46138c32b47a18d3629aa3c0c4070d361e04419871722a629aa3c0c69b14d6066435186f30b821e0436a92e912d51e060cc8683104e1f643518a5f09c622dc35e4199880e2b140cc894d137a14448f18821205241544a787a1122206644de8ac5129a253c8208683080e17b43c087a1149214ec34e869b0cde14ac2938a91154e563482247a1948a2b1420385ed033226f4288894d23c6208482a902917b22f2c30a852b0f421bcc87d866319952916341894f158a101c2f68199129a1a6c29d87810ce216d45904a15874a44124e6c19d1379253e4a78ba902c629a24a7c199032626f2488d0b70df11e8641487a92a322eea2dac0c729a5102e2f686d4848f174412342af81da4a6a141c9cd13fa14646274199958a25344a784070bda157c16786830ce20a0c6118c3113a2145ca93882910421fa481482af06fe48e4839840b14ea066460e83ef08e616d486c8c2916621aaca5a419984121ea4488890d0d8618541f194d927ea10240d283c901be02740df875f03321c822dac4732a5e53045d38b31068a1b2a205c3471e16437c85f8c1d185254bc5d342afa2f2304a141c9bd142a2b144a684070bda1a0c28c9153104240a41418ca1055e058c54d42af868e3c2c86f86cb18ea325ca978ca485072b14203915310521ea43f48a150a320fdc14185ed0d361a0c1bf9239036a2914157871116022bf2157ca1507ee2b14203894d22a620a43f49239036a291434185ed130e08241bf882120521dcc3d4851902c62bcc04e8409081617441f183c9292e0abc23387b30f4216d41b286ca95e728d41a38f0b21be1b2c5798af72a5e2c0a50acbbb158a101c50a8aad924a20ca50ac5fd0cde0fa486e8671158a253420385ed0d3a1a6c341917916be0d14a5a90c10d563314658861b02c628548b38aad2396320a62fc345068e2922580cb01013a4182522c235148928c606f91368df31be437b85cd24ed284e24f8eb6929f2b14203920f129b3014141d59f17de065c3368283234629a2141c407158a0a0c49b8b208507567c34d86710cda0a0c4a6894f183a4e44aca819714e9253eacf861d0d3a1a6c338866d2196253c9c8904306a256624a7c19715212536acf861d0d3619c4336894f129a320c61893912b16410a141d59f080e)) (q (ReplayFast.packedGroup 6 0x42ac2e58409080a037c23391370f6600243b081bf21ea218c45f885689cf0d1c04043eb8d0606643518465045e101c1bf85130dba209c3dd87d908c220a43f4923920e616c42d7882120521ea42f6822d010214b429a82cf07d600ec204840501be119c3d98761226e00240df809d109d118627386bd028612aa1f5c5cb068e42aa123ceb91c0908be11680810a6a1a6c5e6819901020d1c338869b045a101c232822f034a14cc12388bf0322282a123c191144108be116867103321194040852d016245e453a4081810208bc3d04081880e483c203819908ca08bc11686a30de21a6c338866f0102091c8f1882710421f6481494b507d645e405887110a4e495c83a85a5116e1184547862d27f50fae0cc84070ce211941178081048e478c41487e907d630bc3eb8a6708c308bc3388a61117e29721f5c22f14b5091e282851325a2140a040c22f08ca08b40cc86710a5614bc05891790102145c2898ac514f9020611686710332119429580b122f2185411786a30d8a101c16791e31052208481494b50102296a117c19908ca08b435186c5080e0b3c3418671045e185429580b122f2091c2f6878907d620a44109029296a11840408163173511860b194c887d7058c48442478d36058c5d5822d0a5e1a6c5f381990d4618541a090ab106a1f6441b87e90ce21194116852b016245e436284070abe1a6c3f08a750bde0f8c91c94b10fce06d41128bff02c205740cc86a30d3623dc1f58b22845f1a6c338822f0b9a091c0b1846118ae311460a88bf06821f84633446182c61bc434d867122f21c4438d912103321194338917928d61a6c3e095952b39091e0b1840722a6209c3ec84070332119411786a308c2091c058850920ea495c2d2881a848f19c48bc82468b9b08bc0cc84650d46101c3de86dd105220843f4902920aa30bc83985a5122242ac2e68163062e206a488c465080e06643de86dd10521fa483985a5185e08bc1a081631037558c5d347bd845e1a6c40d87bd02c644823dec69b0f7a058c60f47bd88ca101c1bf83f70d3a1a6c338866d2a1e1ef40b184db09a630aa40dc465080e0dfc1fb822f0d3a1a6c338866d06821c6ca8787bd09b6134c5f347bd87de410c30f89932a0e11cc0c6845326823f742a78fd888c30d04a2a8406845f19c40cc8465045a149c058917909be1a8c203869b045e11843c0869b02c62eaa230c24702c63052123c24702c63022123c6710d06410c23981630a0a5304a8f8b26845f101c1a0945506820664116867108ca149c05891790d362ef4338819908ca08b4293848509be1a8c203869b0d0617bc1bf822f22fe128c2d785b10f7a1ee43df87e90f5240a43e1881b247242aca8a947b0076172c181840914621012117c5050a2a410c4f841a588c242fa040c7a90fd217b42af837f07c6536483992390812069412385b1010206fc3b0822e9213102c36e91e30162145c8bc89c28ffb169c3fe48bfa4564c7ca97932d28a51f860cc84070b4e1a8c34186710cda22fa3ebc4df0f011e261a091c68f030dfc36e91c323cd195e2d387e087d71a0c33986710cda529ca2183ea8b6b44cc36e446588ca1f5c5e94465833208b435184070d0619c4296852b0a4e24442f685b50cae1194821850502c6478c4109029296a285232bca89147e2a54a5a904510661414ab845b5880e24442f6822d0a4e14ac29681990d461a0c2da865715122a54822850512121b2c3c48a988b6b2444116852b02c616d460c83410f0116d63eb869b0ce216d23ebc9410fae101c48885ed033208b435186830ce2410c28291e3104240a4a5a8999147e058c50ad20f165526662998347169a4304a978b4e92831f5c20389110bda0664351868308ca1f5c20389110bda066435186830c2a471c41cc345162d1f5e41c89110fae195c20385ed03321a8c34189412a2e2a224a0c839045a14d45e048bfa4b642fc1ca8835099e1f648e4483992221f5c32b84070bda1a0c33890430a0a1b2c2398bd707de47541168a5f0a662f423ebd5a312221bc40b1945d0f03101c2f681990d461a0c8e386151781195e1a38a5e88cb2d0c30b8345238d08b6203819908ca24744a08b9f0332119420385ed0d461a0c11686f7117e02c436a88270fb2195a116c4070332119441987170bda19c411686d522f202c2232c911033208b4351869b0cde19b43eb8b2310722ffc31385fd0f022f9c2329323106a2f3437b83e521ba44823c0c69b0f0208b43eb8b2310722ffc31388f911ee19bc45f90791c6208e48bd48bf8ce245e411648399222066435184070d361a0c338866d0b4e43ec41b88350fe21f6441c87fc8faf24440cc86a3080e1a6c34186710cda52d41a288350fb21f5c5ff85a724b620e635c902d072a136c2678be68faf066435194b5106a1f6434d8911045a1bc434186710cde19b430d88390d7216943eb4839a2f251aa3ebd1412aae0a1c83c47c187d205840ae85fd0d3a1a6c338866f0cda543c23694010c3e4cf45e284d90f82014450a471b8d362f32232cbff23fe2f9a230d155185d08b63c08163148a1a6c53b8bdb0682119411683ef0f02101c34e846106fe187ca838473031a556c2294461948a29d2116ca450d362ef438d8a450d362f340cc84070d461bdc41b87e920e616c42d28c2f24720dfc2f787a9148a1b142af869b059e) (ReplayFast.packedGroup 6 0xb943389179016219bc34d869d050a029c2038197121111860c989f0814f029c6578bc4874706643b0822f05ca101c341866d059e11841d1959101610e8e26f84850d4e1494284840b104e1eec3e387d9094a13d435e8143032e0e8a230c863050a1a6c55740598c221f2200ac741002a016408743a3833a491a142c16305ca19b48d181990ec208bc26f84ad080e1a7434d86830ce21874ac88707016213c4aca84610a4a215c1d191b9050a06744dd428585ca1874337866d1036168c142840487470e549a083a288c32c545ce8bcd075317b445943a38d4e137c7fc909d0f8a1f0c38b8811081640b42d2856d1e56201c5ff4285835a41e2117c2e5075218ac20381990ec2250405883a30cda0a1487484e504ee266430e80810d0619bc192831f20f2125411743a9928219b417281990ec2285405883a907d706744d643a992820b9433683a30c3a1c1c19d846087470fac188862b04ee0b9433683a306ae13921d1c69b03321d841f58407128202c4363862b045628845e6861907522ef4172866d074613921d4c55f20bd0e8e34d8a3117fe062c14282e513c61dd452283a307521a749a085fd25fe1874315869b07d628845e6861911f223dc4a086710cda134c8f584fb00ea291c32290ed07d241640b08429288e41ba523c5fd067a08ac13b866f0cda45048a681e1255207c40d6864b2566428c13782ab15b9278e172861d0c560fac19e866f207a278a522c28505ca2504338866d295a136471191d894630a14315869b0ec206645108bcd0c322504a3584070d0619c433686a50cae0e54a0b4a218ec206641f58311128251ac05882850c5609dc17284070d361a0c338862927720d5c75f87e717fe184c3f28657177a0e5450cc3e520fd0fae34d866d05ca25045d58a1514d606643b083eb137d28561a984e4933318741ab91d292830b9440982848fcf1a945ff4285850a0b9430e866d21961d8433682e50332298438dd0e90e1a10de0cb80b0850b101c5798761033219b42af82e50c5617b4ac880b10816208482a88270fb21eec4148777174208ac3de8be30a1213c4a35861d0d8609dc341833d063619a433184a320ea0df41bf856d0b4a2ecc8a0871b03c24aa45e186190fce0a1421b8f2a8c570b945c78761010210fc3b082e5033219b4058862b1632468c0cb8a608c572504172866d133218aca38921d29960cec3b08199016211840cb8a5888c3101c3b081990162102c4109055104e1eec28487bd28d61a0c33789e308c20dfc2518669237511862308bb893c7549483c499985ca101c3b081990162102c410905510521ea428487bd0bda19bc45788ad163e18746078779162a0ceca8c840528ae41e4a928b1092831a6c591876105ca02040cc869b087e02c45f39471032e29aa488c04d1725125620588270fb21eec284837f092a4fca484ca930f7a2a3a45bc5a71005218e336959105c9215e35383990c22195a3b0c2e50cda56443b0484f8e1a47423b0cbd3033a26ca172c2e50ec1206e30d91b68fc317fc91147c18d8e318a3dec6a50a12495a330d0730fd22064271850720ea19848bf45b58352090a273c5fd08f211961f4851b08490b961728199016202040ce89c085cb020434d8c070ce245e417242ef8b6a41ca172c4070bda0b940408683130e2efa172c4e7080e11942f681990b4e020434d87bd18d2329c28982e5198e51ac36a8781105232ec3d495192276322a172c465080e06642d3808109ce1ef46348ca70a260dfc34e868305de322c30f83ef08e64cf42298a23275a4d0421f95271fea389c414882701be1fa43dd82e485df119420381990b4e020427387bd18d20bbc65347bd8ec211942738461080e1694040819905de1f5c5e7922b17d11e8661a91de8ec302045ee471b8bfa19bc2369401245219440d6808904aa090a2e6cf610ada3c72273c199080e02042d38c010cda169427393e08b971a9c8da44e78d36169430d866d22820fa42fe908f050e555a232c0810d36301a177c51307c6101c1bf83f70bda02040cc869d0ce2478c3eb8829104e1fa43d487bb20e630bc20494e10b4a037c172934129060e441c98fe108c90b9620392390076066483985b10b5e020434d955106fe0b3c3418fbb05ca0bbc7c98ed50fd60c0c244816b10da45c2232c66d148e4f8465d446181022efc202c461080e29d42f68405033219b452d8b9b234622cc58944618cda188c0408199032e11945d8440583321a6c2028c510cda0204637862308c202c48658a850326278a230ca1918dd1016040840508c2188c0408461033219b45d8850908cb28640584461aa02314a202c081177e2ec43bc8353080a2ecc0cc86230102101c33691e3104e0dc452d90e90a52554a202c1991762188c040822f21c50fae0c980b0845f10fc058822d833a26ba040c081068e0fac0cc822f080e17b4116867108ca020429680b122f21a0c2028461208614143658bb888c310141f58199045a19c423280810a5a02c48bc85350a6630f43f08c40880b10141f58199045a19c423280810a5a02c48bc8535175d10161f58199045a19c423280810a5a02c48bc8533117e2eca1f5c199045e101c2f68465045a020429685350a661a8c16786830ce20dfc28986dd1052209c41087e90f521eec3ec902920e648e461785af0b6200ec23083eb09ce))) (q (q (ReplayFast.packedGroup 6 0x23ee40f86490b4a158c5fd868d0bda2d3c66288fb11fe320c6c08d6d1a6a351c8a98da3040e068c41487e90ade0f040a380e30e461da40f28277063e0d6240fcd2d0c8e2d942b18bfb1446301c69685a522a620a43f48571036a24042f285d704de4d3c2b18bfb1446301c69685a51996454c41487e90ae206d4641867d0cde207c5be8335063e30725b2c9010ac62fec5118c071a5a16948a988290fd215c40da8c830cfa19bc56f910716fa0bdc2f285dd0c8e330c6ae82ab16ca2c926aeca231a5a332c3238d4d1a4f0c7c19b4a23999634b466189010ac62fec64185dd0bca19f42b4866f038a2b7c23786471446353469381bd16fa0cac17b835916cb307c1504a239a5a07143238adf199616942b28c010ac62fec1558b2516ca301435292ed16fa0d9c5114ccb9a5a158c5fd8c830cfa15a43378d5d1996301c0e28adf08de33261798cc8999716942b18bfb2a9206d43238cca9abb175c28288fd120217742f185691ade52cc87e835a9a5b1594600856317f634b4698c5a7180934b647e89011a5a301c6bb86df26a22702696c6c91a23344429d87109a232fcc681c43f17b9332e2b18bfb1906179433e85d70cde09b41798adf199345245be4cc785ee0ce2662c5650ad2084c0fa4c578bba175c3274c1f808215a42b3808d01f600ca607c31f06692d962ee85e5053e330c6bf4a2386560d640e28c830bba17942b185690dbe1c3c5118d6b08de330c3238b649447320c6b485630aca288c62b850b181d2d965b28c1e998715942b4821703e932ee1e693789907320c6649378997332e41e583c91b3532e69388daa9963158c2b3936c9917322c6dc4caf878a0f2c6c34cad8aca15a499d4ca599be339424f8cd09907320c6528c570ac615940ce8a22994b320c652870f2aa2303a652cca5190636c42ee85d70c9e34340a98c39181f158c2b28c0f194532966d885dd0bc619ec2eb8ca1194a44a43264ca582ae17742eb85531a1a1942650c157061a01e427d4c8b9a8e16246cc4c839b6217742eb8db91906055c1868d0d00f21944644c55309f5320e6d88d771b6236346d5808b1a22127c5ee415f9b72363c2b68d3482b7056c0af90b298eb0a841af4c6f9b5e15046db4c67a74641ba631c3df18b91986349866095fb17742eb864f0ca6355c1118afc98bb08843414c578ac615946614c518ac615a45864c4599be10046c24c4185fe50b261eccdb1ae20ffc6b94c39a6fa344a61ac06b00ce0af2618c07300e21a0a615c43f1959307e6a48d290492336260ecd2d1aba0b4c6814c158aca159c26383b0982735d435b8d5a981f329c2d38caa97af17942eb826f05660ae485c4bd185a634c25c9c0c308ad2e3e6c88d8307fe33825b2d39305412d7e69a8d6d05a6344a5a7c5630ad20974586c21903b1261e2f6814101b61c9487888250e5e1d0c4c3809f001a4b7a581c101228d2c062d38db895fb0f743414a23944e28742d38a2295f3176c2f0864e95e705b40b78dd895db0f6c89284fa958f0f6c88b4ac581622fba3bac5f527191dbe3b78774957740542a1901e94eb29d471a4aaf808200fc0218e9502d6379a497c0b1125d2ab61ec93da9503559c4084a77a8d61af253ac16b25463b7a523d0131d0210cc8034a459cfa10e48024a31a02e40242198e849443018403284f8905f1ac424581b68ec30fbc3b047e58c2a55ba3a8c3d107b6114a389c3d1254a131c01783ac8957089c41744898bea0d14a9582ab044e20dc41987730e2e09340b790c8890f1a943f244378c0a0734a1841b780a6015c26c409b8d1e547a04cc10d086e20ac3a881730132026c41387bb10521fa434785f306fe261c91c91c5095608241e581b7090e12240a48712942b19148c949e3896212dc7894941815a02cc2ff808892130d947db48638a0e443242bc18b224d207624588be90370d0497b471fa71e1c7ca1d4809a12e1342403c2290692163e30b858e8f930aac7ae47c5821a3b423d0c16b1c051d86314845a8b1b42fc3f7858c8e370b64366c77d10111a761e783b08d37197484f44618d5a1182333c0810bc60fd4a754665890a1aac33543f187e2030c22d465fa14a0c6232dc6650cb6197c333881c8d0715942b185be8c571b7489992388ba70d042c7c6cd0b1e1974946458fa156196436644958abe17bc1f185d288df08740ec44618c22163a21bc5190be6482a205c329058a48644349064880f021c019422f865208ba202c1b524710e8e1a09425251e50ac84f437188de4e0a172c08100d6010c020806928cd0a1604082f326ca0be2117c081058a50bc3d041998d5e188ca568ec90b39029e880907081030e8c0cc876105ca020434d86710cda029c1b890372086141411794d70a76148a117c1990ec208bc26f8485050a0b94203869b0d0619b4202840b22fe169c38d8aba881706643b0828501021a6c542843f086d101626f86a70bda1e0436988270fb21ae42d395911502065c62e4371814e06643b0822f09be1a9c203869b0d060dc4202878118821ef443180b0880b322462285a7261a30ba1b8c1990ec208bc26f86a7050a0b94203869b0cda188c20287811526564405885070a5242ea053c1990ec208bc14282e5080e1a7434d86710cde19b48bc80a7016212541b8846115250dc631191790162102c41383710a52297224ac1990ec2) (ReplayFast.packedGroup 6 0x2e49d285411b0d02e66c580b903ca361c1cb80df1a0a265466f8425060a33d234ec075254510960288c1e872f12b425882751b050c166c585650ace0c149f88c79076a10e46c143059b1610bc0bf8397253a14da13ac5650ace1a720f2c0df274a341205cc2751b0a362c06f8d05008203ec9d28d870292050c0f287cd0e6a1d1c05c8053160642cc67a807d273102e66c580e501be341407d86750cf6346c26980b9171509d66c28d8b01be341429f93a51b0d02e649a8aa1080e307c05c8cde83fb04f40f4d2671a3507966c28d8b01be34141e381c3195e050c07c8d1a838713a4a3584ea8287362c06f8d05008217742f185650ace12b465784b11a36360c0298131076a2e4c85940e581be3414020817b02fe346c67a80531605037e0f28d5f270a039406f8c1d02d6337a072c1e51abe042c10582071a9e288c69740df83d207946af81430386346c07b80df19be09d408780e503f909d60f28d5f0ac615a416782d31a5e35c413381dc81bf070c68d80f703d236140f28d5f0286042c2ee85d701be07f408782cf05a634bc511937f0ca107f607b804b1b0a07946af8143007215942b3873d0e861d1c87883b70776360c9e383b0838707a46c281e51abe050c08580390cfa1594337805303fa09d43bf874301c6109467a80490e421d7c3b38d2f05ee0b4c08780f5002606fc0e1840719be09246a789a7060a1fd460a44078ad2159c01f84068ecf07a46c280e3007207f40f28d5f0286109467a80490e421cb413a874300a6042c2ee85630bae15a42b3804314461d9c167810f01ea0034019808719be027c122846f0ca11d9e0f2810b1446353c0248d5f028600e42b1856905f6077469e824526ed109602984251a5e010c581442584ea1d0c2128d4f03d2361407181fd00a607946af814300720b4c087800700262c0c390803f0ebe337c12481be884b014c0f28d5f0286042c5118d2f05a6043c07a8425160509d60f480e504e9119e109828d217109d601c81e91b0a07f40f28d5f028643c40268d3d03ca357c2b1827505f634bc169884484eb042c33e85650cde41b417b41fd876e0f1c1dd8b011b0d07a60f28d5f06ce363c3258d4e83cb2d9439681e504ea353c23380e10ece05043af873f06ca35ec6b8831f03d24f9c83b8245038a34bc19a82cf0fee004c08741e984ea353c6b883651af60c7c070846702822d9439f872d0bca175c66f81fd013e4a9c00682cf03d22e5613783308ecf03bc0758cdf19ea07f43acc07f013d119e0f2816b02da337c4ca8d88884b01a40c4812e84eb1d9c0f2c1e51a9e32b469e8039009a03940ff81411b0a2e541b28d7b084a09ec67a82770e4a1ecc0c6939521ee01cc037842f2502119c13a8d86884b2e542f185d7056209140fe8d8f1ae2337c967831f084a1d2e36f833683fb158c2b4824504924a1c69741e58e9633d460e8cdf00fe2d946568d3d01ca01345ca8d850e5a00e40a081e502d634bc9eb81fd0e4a1d6439c8c8302fa31146bd4c838176117c0d04c4582ea320c8d48d1a983b557c6b8474b998e00e46568d3d16ca1d7c072874b1a5e07f45ca804d02821c943ac81a30e5a178c2eb8cdf085205ac6b88c1d048a07140df927d059e31146c483350a460c7c29d8d7b1b1606040d04c1d9a5e07f4074821f057a09dc60e474b8b560b846b840e59b0a039406c80df0e96353a663c0ab1ae12e561db8b9496cb32b45b28d1b0e92331c093c0f70276049a5cac5630aca2e52663ccaf1b152d965b28cc71a9d2d960708d3d03fe34f402680390ac615940a08721076e2d949ce8d8c972b4e745ca4cc7843e498a661c0e3034132be25685650ace12d425c8d872afe360a641cc8319ea03a414793949907060c6c54c1d809a34bc67f81a3233d30562d38d8c96cb0edc65783bf160330546c14a238cfa19bc5a782f5251123fe07b91708feb191c6c747678c96363a3a5cd7119ea337c055c085015507a66d485ab1a0a0b3c0b58141021d07965a78d70817333d406a804902ea004c05c818b1a36362c07b813d1a0a0e5c39c876703d2079469e439780fe15942b39399276a3614217843927de360a0f4c03703d21fd46af41e98e9619d433e85650cde08040f4872502520edc256839706ee360a3fac08b1ae107966568cc5270a357a05cc5dd0bca02e41538cc5054502e667a8d7b11fe01fc06a817501721ce43b380130aca15a40fc8d3d1446346c07b8d0503ca08040fe8d5f0fea34ba511ccf51af623fc0298d7b0cea1774383881f115a056c1a08b1091ff15942b4827704fe23fa05cc5650ad202e49cb827711ff07e469e48fb81ae0384678481f9446207c19d85dd0bca23fc66288fb164a0a9c4808c8305662b7c6288b010ac62fec641867d0cde3322580cc510cfa19bc60f8cc6944723fc6418a230c8e35b41b1881e9447288c47f81c518a22b7c40f833b0bba179466288fb164a0a9c480856317f6320c33e866f1a6606f45be8c1f05ed288e2b28c010ac634c45fd48ff8aca30042b18bfb103e320c47f8d311ad60d846aa48ff903e0cec2ee85e519860a7c59288fb91fa240440f92d70686056c536481f9906207c6ab881f1af2207c47d8c0711fe19245118bf318ba0f7c9b94a238bae207c337918e91ff207c2b28c010ac623fc5fd48fb903e1594600856317f623ec47fcb011809)) (q (ReplayFast.packedGroup 6 0xafc46a8849068208a404e81a50cca359470988ef11ca236ca11835a8c030dfc0358069061a23040218045037a118c79045ad858a0b922d5d0350fb61f922cbc52b0fc916562fc85848a970cdca25452188c623c2274cf7b02f63bb2231c2ff11810a6614c88fc887b051c75743cd85fe3ab214cc8e10532006400b940710ea01b4034947109ee23c414c843d087e24bc1e684df00d601a4186835528e2019c00e806d23461de433c906b07620b9423188c111b60bfc2928f9c88c7031ca07943288a31ac4932443d8032005c9668168879b21d4a3888e4871b242c0fb891286a323ac0fb88f6853323f41a89181243a435c33c82e50e12452c19c41f3865a07ca149c6870cad0a462af87f90eda4592146d1ad0d8108f61d784d88413304481641f78d3218020f9c2310c124dc20f6d0a7244d07a602a80510bce177c15340e9819a220c2978878819b14cc29a8920808f011c2fe804725b217e406681ed1e12013477281e9008e17e48468ee301d2377c1ff889b122e09242b68ee90c7a3c420f6c04d1dca07a402385f9211a3b8c0748ddf25b20f3c321863b071a3ba47888f05049215b445141e98bfe011a074c0470bfe01249c98e4e819b3c14060c3cd0719011e0248e4f009a3b9496c8d23008e03a407580cd05260a6406085e927121942066c0491c9e011c07580e900e2013477292d903ee165c2ca8650808f0124727804d1dca4b646918047019a0a440d681f125b2013477281e90b2a01247278047019a114422582130ca107a696c804d1dca011c0248e4f019a348ca9d8290819b03340158029011e024484781f3075d011e0248e4f009a3b9496c8047009e348c149828d052e0a6411e82910bd20f849c483750ca2193c22e83cf22da0eb42cc81ed03de1de40f48929107e10f403d925d0f5a136c2a981550fba254c747886d02da152a0f4c8dd0092013c21e87ad106e1f94479419b868e0cfc59940fda49a020407e40ab84aa4772042c0db0156021406b8ccf08ce33542d6864919d607a467085890002158c2b28cdb169e334c2b68bf481570214071819b172602ac6b941e9889606520cdc995269906562b2856727dd050e1b6839a810b038407188fb188a354404281431a86354a0a1c0e10002050c2508cfd188a23ec028934e8287141407088fb188a050c33d819b032a07a4821929483d307a40c68d4c83d30d8c9618d491a02022c67e414383d2345a05cc3bf21e1000605c94350172158c2b393c10001034e671816b1a11000600080d30406050c6568c93195a2e1c5a78d3a81a700040a180d30b560b846bb40d3995a2e1a000c14310d200041048d93028613a405c934d1962366c0718dab1972158c2b385a91a1600e495d87210e5e1cfc1c883f70842118c672400197a202e42b18567160202e49a68cb101a64d3405c8cb11972050c10480010a421dfc4348d068eff32c44348d090862343a290d34d017232c465c8143041213a40a485630ace00e4390805d0e5a1cfc3db846326b602e46588ce319c24e846744463828602e40b580a1001a043c167894526f10006274814905fa02e465880450ac6159c9bc839100ca01dc21085ad0efe1c8402e872d0f6e118c6c88ce30a4205ac05093d7000233e425b8b031a3d1dfe01c803b006e31ec66844e9995a3072069c0d3172616b404293be841332ec05c414381724d342b185670412050c274935b19d513a605c934d0412050c65885630ace0e442108ce519c6336435b85490a362fba104c5e50ac6175c2b2856903f613a4106820f0412080c6a48d291a7207645a78c9489d307ec2b285691ad608040fa8d4482872f4405c934d196232e40a18dab1b4235ac06d80370172158c2b3839126820fdc6cb804f0efe1ecc234414381724d3465881431ac62f4406d8037182a32e465d8d6125761ecc2b1856707220fdc234414397a202e49a684e9103e050c685481f81721adc5f785630ace146c1c84521a5463422274cbd1182a02e49a68cb1197217742b185d70aca159c0b58cbb104a1adc5f783910a42287c50d8a250c9a1c3440f836309d120964128d9297a302e49a68cb118e12096107816b01b600dc05c804f25761cbc01b87210e7e158c2b4856726f20e4403c83f7014220940068245021e07645e84c7b99a636a466c4c7993ea27ec1cc89e6988b038406d8cd6983f052409e8d20983b013c0268d3e982b05240a38d669727038c6924b65993e169c64e4b0187ee0e42550c5dd0bae1942511c2232121269e6d084331b2d211609d92968feb322c49d47cd8bba178c22b47af8e62027a3bfc3bd283112a624284a889d317b434690c081cb03946cf84331b2907f69ab81fd096212d468e41fd9b2612e469041e980a60404203414381f64de403b811881cb10d421c8d908173178c33d80b90a05037e39b809e817302e406f8d050aca159c9d28d8701ca0edc1e383bd1b0a360c23983ae81cb02e4072877f1b09039606f8d05274a07f46c781e901be34142128cf51b1610d407285dd08ba178c22b8d8701f6050c05c853b0cea19ec2b185650ace048426983b5151631ec4908c7d1b06063c3e6934f27ca0cec2748cdf087e06943d747cd8f9a1d1c094477f8aa2363a0fec0df03fa34123b3c3db26b90e5e20e8522860b0f6c27c41e5883a507205cc5e30cf6140c6c580df1a0a) (ReplayFast.packedGroup 6 0x32a0e1c1552a3505c61fb836b071504b600b862d0d660eac2d1952d07e207bc861848f025a13620a2c6850d222e3207ec15501f901b613e827b1e7101ae72d8e5704f239ba034cec502d63842022c3672ab1010e0c591a88083020416482f8807f50dc94d4035827e049200ec145096a060c0e1912f0ffd006e00b80532261005e0b888ad002e006c46a40178522005c022833d003a47b417282bf20e21e2c416915311d5007600d801703ee152a00dc5ad002d006671d8e9704fe3a8200bc8c10032005c47e401980d601a4187829111e21a44035806d05fe00642b585ed22a620a441387e90efa1f6400d85a50b7e1aec88385710ade1b0433186a703760f0c16b849f109e47443238645028a00d401f816b003900fe01f80351bda37f40708549107a1c9a00ec0db130e0014003809f246e4b7a00dc01905fe010c022801b0e1a44fa00dc2ff0032454c41387d92342006c4a4819d10c10066021804500321804475401985fe01ac036828d0e1a204c00c884f0b7d00660208eb5008a3e4c0348019003a01b431584f707623e7c24f81331de224aa146c2990d220bfc2d288e128d60a34942401b8d5e05c400d806b03e24502148c8f703ef17ec0fb829129221c2414841f785221c240fb829105ca19e48744299925e2fba140c6e70c120cc20fbc29103ee1abc9a441f7850201ac034830f052207dc03685bf0bf61c2430e864f0552148414c88d50a4250b4460429980da07dc03585bf02e222d445e88b90b4e3e9a140c2910e1201ac034830f02e20cb461a828100da07dc14c85bf0a423e9c01f804305a61ecc70082491e490b4e020803f0086011474e8ded1e7a3c540b5856d10b50a668e88291802e21ac140819d12a10a0600b870b11f9093630f84732625089e1bf87c481070b0457f406786261db200bc63d11ee1dfc1a282d3002e1a8ca5a8833207a0a4431e81f700ce2334a25832b0f260e32033c77f068a185c16980170d4652d441b87770956157c2f8830b010617ec11382ab05021dcc148824502e230d40348067008201ac036824d0496035c14c8e9f289605ac42342998082010c022806b00da0c7414c8f610b9a0fe47b780a125061cca14cc3e1007e011436f842d109a0fec1fc8298863b05ac0b78f8f1d4d005e148877f05a60d1431e8017296a20cc81e895d11a2512c1958793121d005e31e88f70d5217ec0fb82910efe0d141698227048a185c0b880170036255c4ac88d10be2159430d944b0656243c121947f25250a46169824502e230d43bf82ab068a089c30b863d0d8a010c40283cd0d5225740fb85fb12ae25642f8871f037a159430d8291121e3c5c78c83e1063a17a21e6c77f05a6201431e94b5106e1dcca1d895d03ee255a169c77f0c7a0b4c1e685fb2896135423194a526e20aa411a863a88c70b4c31e877f079a512c2fd817108c6224c45486870d4630d43db44d585a61dfca2584d5112622a416086a315fd135616994a528962304154877f05a6512c290942c879b22ac4ae94a50bfe0aa49b8944b046a234c620891285a718f416988ab12ba17fc3bf863d007e010c35183cd122608d4194826f11a60d14a5a82a905fe40aa1e6c6a32b121dfa1a8c22b2a56528c41942d380d201b41a887db065a0b4c38786df09f60f3426a8843033a232226ac77f05822bfc351936910cd0f360358069061e0104022890f11860f3448242d3865a1dfc16982a909aa18ee48788c30d460bfc1a2902b2a5513563bf84d50582195c57f44d580d2010401f8843033a2bcc464851d14e90b4e0358069061e17ec0fb877f0c2e00fc021826f228608942d287dd06920c4c3f182d3119a18ec26a88c685a71dfc01f82c115fe19643518867103e01041b38aaf05a63a9a40fd3fd0ff305ac70047dd8efe18f4487838d11861a8c34382ff15021aea3edc7db11511ece3d988408fb71dfc0b88c350c7a118c1a888930d2a17ec35187b785fe52d441a87d90d7646842d288a50c36193c420870f0f67067444e477f82e222b22c7c3490b1d195e35188f08b1f08ac2c7463d8c7a2382315c5f90c5518f63478171115a0d1447886a32a5620cc38b9527109118ae02180452a65135683988c488c722ac0fb88a0853301147af86df1e9107ce2fb90f482e32384231817103e60a6447884d511aa08a49308829104240a431e862b11ad18f63f4855f0d8a1f5c1778c2f186623942d288ef2456236a315c03f008a48a446d859709ce24ba26ac46303e605c4478823b0b5a230481d81bd105218ac3f488d709aa23bc2b2862720f118062fc858088c70a640b888f103e61a148e788270fb21a8c021804511d617e42c084590b4a118c35d41f3a29622520b8c60111ee195c300817111ee18f40f988990c7623da31ec1710c7a1dfc3d9914b112d1ece14c85c911c11dfe8a588928c7b23dc0b8944b06a30cbc44a417191ee18041a8865700d601a431e82cf061e06f4021817105fe3c7a0b8c041007e010c02282ff1e4a3c847498de30dbe3c8c250817110a518f631e8657923618ee303803f008a18ea31ec63d2896230231ec8d70c7a230419588d48c7b0914114946305320b94040803f008a0afc1a0831b0f1648a48c6883b11b6165c497463b87d2147c216460191ee07dc47588f1229622542f788e106fe1a4c14c86f1007e011430085ad05ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3462475c0db01c637c2472c0db01c6035c6e148e1828e04f474348dd86aa063a46dc219043e0a3246bc30d0519235606d80d71b791ede2a38f648c47188ca0487b691a71acc83648978492225a06fc0df276d23460a793ae919f05fc0bb8e8e919b05dc6ef48c9827a052474540b9809e02e2463c18b219d23162fe954e9187054427c48c18bae178c214420b84163d041028f228417081c1058f1a917f296c1a68b12917b25d404e8a34830710e40c148bb9176294c0ce89609177065c0c889a2917336fc6dd8dc11b92250c6e248a9877610c40c146739cbe10cc7b14597946210d42188e7886370c6c912832f0e1227044de86a3109622a445582c7059219f415f811f28722bc44c5431b863619cc97c431b8b2e19e418d934913810c6e2fd88a9115619cc373867f057e25f44db89bd0452147c351831b284a26bc3c58d65107626c485f86f71376149c45f89b48b2f22a445582c705920afc38489c1109625f44db89bd04521a8c18d878b1076165c85f86f7136226ec293872b244226d216fc2df0ce617ec374870913820b7c33985fb0dde1414374870f036a22a445582c7059219f433c82bf109626f44db851f135e26cc45c85ab136220fc112831b0f0e1e2c3f4883b247242fc4dc8fa3137522d613b835691570b144d688ab0cf222d48d1833d131522e64de89b709c626ca45ac341138122b635589b4915722a419f896291530b144d6469b845217d434d831a914f08c4302c5630c0a17a2403c5f5100d005e0288016854706a40eb4093811a024c15148a580724d7a451c4212535228607783d527750b8e07b82e284d71b0c135439b85821a441cd4027805a009c12141af835e07d244ec56118010e4e06d80e31ba9085e02a821700f50306060894b07251a4e34986971731226e96a9016913338340b58ec0912f15b456b48958a86150480848938a9a550214ac29522d617a2443c46f05e521d630f933c8f431e8475b486d858e0762435c48b13b5219e1158349062d21961f9866690c34bacaa3485b8e1e4ca22e9c68914ed0f660da82fd05e50e3e34b82c10cc9005611485d28017423483685b713d500261a0934b2155001e1ec8373071d00160058009000e00140b58015261d0966077825910a702249e7484f806e037487843818a8a05241c04035827e13ac89780348b5714ac2d5484d807205040708714902f0fbc822899529f51dc61a4923e8ea7086417944a581824e2ca4a84ce8217129435e810b05fa0bd238dc61b0bf617a223ac4752705164e2c9906c8df70f9c1bd44a9810e05a2127c51902e70d048558833207a1c5c367865d102d019e0338037007a00e4432824f123250dc49e89310d1e145c0b98753095115ce2f6857323c50b661a990d0849f24c428c85f3006e00e434786d3293220aa033c93111da256c2fd870b12be183c28e871b114e0b6448c95110bee00dc01d86fb121a08a41a08067049d1bee01d803d00720cac46788650d2e1454426877085b31c2c4af860f0d52147401e8001286e0fa49f6893d05b224341958163119e222c1a385330df61c3c86e8837236622ec3b9943b12a90b6616c88cf0102463238dc70b12be1aa4385895f0a3a544495a88cf0d2e00ec01c832d121a0d04160871a807f01bc01f481ba7be1ee216cc229058200dc01d803910360d043c387850ee61df412782d90cb25092426c7bb0efa531433482d88ae744cc2b9468d8c160fa428d92550fb915ce01d803d0d1a15ca00bc017158d212600b8b0282b7005c0ad4847802e2bb2333c0170ccd210e00b905a9083005cac5483f802e485a41ec0172935209600b91f0903f005c8cb4387802e0e1a402c01720b11fbe00b88868fd7005ca2147e3802e434a3eec01729651f6e00b94568f8b005ca2847b7802e507a3d9c01722491e8e00b94048f37005c3cd477f802e44523bdc01720cd1db600b9150891f005c2474733802e43f21bcc01706f11cae00b90c28e4f005c85a471f802e4202019c017006501ee00b807a8d3f262c155897e8d2b1874a7a446188c21fbca1343f984ee05d489a83f8825b187c239812d21b2031c2f382a3054e453c15a82b7073e41ac095818e8caf005c1ed9102802b00e400a401d878e0072327c03b122118f62f794e08c7702c45e9438d8a160e32154c093055118ae344920886e30f941b843ab82760eaa17bc18105ed07de07581f682870ee40a1448d891a4662300c0d52ac117c604091f28b73020488c42f381020bca17cc08105f10bd604082f48b5b020434f40478096011a2b8c66f0ce219b4175456f8d261caa04bc693012d152e34387ea8a7f0204825452184723e6a26ac08128b112ae34493f288c71b0ca6c442d8d8a30ca1fdc08123dd0fe61a692f087e31a543bd411f8bb2047a1e6c367299d0eae07b810e84bf097ca094183830604ec07b84b900222d7200ec53f00390e8e1d18fed02fa3a121d1c18102fe39ca1cdc6ab07450e3634b9248863b14648be430f8292051c35e430b9e0e10cc78442f780a2014c172c17d02f2393a16bd179221e0f3c1e8855685a711ac8c2845528364b2a154c017047e1e6a14cc28927ed0a468759159044211b430f83e508a64fec1e98682851b020417b427d8b723b32047d16b019e032c240808f0c424ffa008c73b0f4602ec008839a84f305fc0d041f78896) (ReplayFast.packedGroup 6 0x1f643484d51a2a6427c2fa8ad68d23169c3fe84b10d7109ae348826a9a9f1b0c347848523fa551a6a6c6850ac228ca6a4c65b1465351e11d92b886ef1ad41bb4d43a9260d943d0440f881e0f32671c69719c5200631082b328bd1dc61a48771100134fe708816f1fa534f6715816b1db134d66eb86df113134ce1ac87a095e72bcc7e94d318bb2177c3264b0196023f1a48cc5d90bbe246268ecf7b06ce3d42608c5fb24d12306000837d11810ba617f8a6883bf304417481de993300e401b8dd098d719f462882f889c7138c283850d1932138463544e39a3a31242718c549a5f16f42dd807a9a5b0f54a404d298bb2177c328419b83362442692c5fb0dd9348e236861f27664daa690cf851e7e0d9c7ab4d1f8bb617843284d1d89c21374627490992123d5268dcfed02f23c4a06fc07f01bd34664678e3e919b23346e44d179ce205dc7804d0f89ba2822684cd0913f9342e2718d0989c227d2501c0ef14065072683c93127250a8e99b82a32865335e6838cd699e333c44c548a78c5a229a683c5410a7a3f8a682cbe709ba2f6a0d8c5b5048606c41794d018b5a4f0a253c4e30d12129a625c5f5189532a62f480890b6931ae6358507195133fe10a81f099fb1a149164cb9847232e267cc5db0541337e0b78fb08a8f151c66f4cf581024bea678c345068625e2675d4b51655338e160950a99b3141c27185aa92e725cc6714cd79fca15147f44cd599ae33624acc3ef12b2335200ac5f500291a6e81e87170d3533a683681a9053a090a66fccdf0a82150c80545478a7a151a23dc47b08ee01ea672c0772a61338e7e585411fa13386119803299bf404c2a4901899b3406c2a0901e92e714f44b94cd78a7a335a2a3c5450a8e403266bc545203925ce2a28fcc92e325c44ba85a712e50f3631983cc99ab17fc8624cd39dc205ac71b4ccf9d4a05ac6fa427f9ba6245c13f8cce85f70bec90d906c999f37ac0b58e9a999732ecac34cc98d460d0416094a1205d023e075808e879b18fc2f44263879a098ca714cc7998e05e40bb8e6e998f3bfc0be8e4c9987187c22d41eb853a18840f781eb233932ee1ef83db0ca932e60f582a099630bfc5b74caf8f164faa656c05100ae115215dc2b906710ade30e94ee856b0ad415b807a85730ae415d807a993b145c04d4c938e2e1b42645c5f3238d320e18f818e98fb17cc2c74c7b867a41c23b8d03f0ee1312e2f68ad68ff300a482847378ff23ad2300d3d70e6e180211ec59d04792aee55d85470a7a405a53acc7b1e1e05dc7404a3197de02c46254a1994ea3a9a4fbc5430341239e1f29584919328c4abc46a5958a27da13cc0d704f10fe621783f885271a9414941f38a2a07ca0fcd1f503f110f60a0843c800b036c00244758c3e11d216bc51b05ad21260a088c88e37159438d43e787ce239a246c61f14310fb60288848827f0fb424640998ae60262001c13f000520963598824903f020440f48fb91f63e0a63dc17b02fe39320cdc3430335311672c8f5a8c17022430549d3867e274a4c2d0c90d1e2612620c21d0365199e02b84c50ccd276e31d8bee808b01144ed8f5c986b13240c749a7934e0d62557c5471985182e305906e87ff2abc542851515390b7e16f90131c660ffc7fe440192263d0c1b28f8887fb159c2b285e30bba560216fc2df1c4a0ff471542df8802100c7f842cd85e20b7c17a41f9a55207e416382f2835706ac16681b104d90c8e191835a9407107c5014c3387fa10046fd83631c25304643681de950303ac8d74a459502400a518c17f02f639422cbc597148a28c2600c337066a099c1464af382da3b12539caf314e52f4614a881497270c7c8b74b8d92a246225aed0370cee410a599cb3302ae0bd2599c2f523560be2581c16306690a06140833496033ee41ff8e0e95e3017c3f14aed9bc205ac74848d581c22352563cdd7158e05ec49e4ac782fe05ec0b68e38955f146428b8a7a950310e473d4a77843e0c1a53ac16b1bed294e165803283e306b40f8460b8c16096c2f445898b123dba501c08920dd276e1b18f448b133cbc2c48f62936f080479a49a7a68e0b340d882a092b712841fe89d684c30984a43406d8b9a3dba035c06d00d6256c7ac49a3831a18a499e49879e9e05bc6f74961831a4cf2079c217052e03ca0d7d06d035e0a324afc223258925764ae816f02da373248bc9171c7925766f9816b1d4521b617a886d05e1256e13f8f2c92b308cc3ee49578f460bd24aad44d2761254e21f8a5e87af0f5ca40494b80f2252a4a8c07300de13da4a5c07509ed2466044891884c70d947c3425384c6094a4a4c9a719f5250e707816b1d8524f66ee816b1d1901b6036806a84e7175c2f282729263095413285e891e323c47be492f8bae1794138492b8bb247e2494c5d51405246e705816d02de374248cc3e901591b061e883b28d7f1afc32c86c0922f05ac0b68dc692270d9c1b18f5a922329641a08a6c84d309a49ea490f8bb25342486c151275d23ce027804d009239520edc1db255e23ca485c17902ee39b2482c3b12b0923ae07088ea91fb46f45f748fb82f23bba44dc04b113523de724817d1df9115e22b845507da0ec2470c14111c123ce2b4868091e30d9c7a9489b809a0124720421380aa084c03d4895912a226a42ec03910b910f60a4843c91df4dbc02048ed8e8e)) (q (ReplayFast.packedGroup 6 0x26e3518008800f026c5d589db017e0a0c00340bf800e276cad189db000e11cc4ed80070136447c1f780bf0d6a187c4a787e3275a152c2ae83fd01fa06343d0833704a6517a05fc3ef195a1594312933d08a6030c05f83a7074220140168427180e2f6c5de85151646185c115911f06b20fcc1898af517ce1ee43b844278a361a349f3842687e70cd41f9454ba23e30ac8ad915d215640fc4338b2287e74a6c42f87a08137276c003809b05071c34868818d129d026e4ed800701360a0c6168c25087e121428b8c3b2a8e20a441387e90f761f641f9947b205a305c2a585a526aa30da141c09b000e276c2398be929820a0a1f9d5511aaa40b2141c7e305061a141f9851922fa209c3ec860516a6137caa88781205a2d8c2d293548c0b17cc45943f398f62d02141ccab05062da4636868f2a69026e00389db08e60fcca60809a8183520c060409b8c0a18442398cad0fc62564483917d104e20843dd87d9205233ac3c4809b16591e2604d8b3128f61f5c17f8b2f0ff62c1a1f9c00713b611cca6084730fc60fcc403878887e70d0465686ab12b20fcc5899233130b05cc4c288208f132d3459c8b570d1e551c2f983410d4620843c48985a0aa527a3f1c473195a187c28d94450fc608cca3049598a0a145c28c8b370eda12244ac8ae68d731a1435c4945829e4b923dfc345162119763518be48c231a8c3558c288c0b1a3c3428c2284bb0d04855400793b6001c38695910c3a4b348e8866d0cee18145d58be717fe2c8c8bc8bbd04ba1e1ca5f425d979a0e6460186130ac21fc462d8803116e2b742d28bf924224f64902825d28d21efa302c70d21a20cecac8867723a24b343028ba1178645e43088b190d0a35245d9461196ae32dc62a86190ac21972302c70d2b2219dc33691d10c3a45e43028ba7173a2ea45cd85f30a3240cc41487a90fe222dc40185a5174a17e44f5864d06fa513a302d5910cee45e438690d1067619b48e892cd0c3a25144c2868515c21584308839915e2197481988290fe2316c23188b710062b0c1128b1d0b4a181490893d9204609747e04af1867645e4589822b15e22c9e28b8bb095e31a1425d4ae1963e35245dc49858e1a4b348e8959121a20cec33b9179128a2ff42b0861117762c8432ec22b1a92118c32e8b46928b45e45d785f31acd001e00389da8f7f3f047bf894507650fce30b8172800f001c5d58007180e001c5f3800707e60e6c3558bcd177a18548909427106e20d441987bb207a539462d8bdb0a2a338c5bd877108262b723b8cbdb18062fe41bf862a87e7001c5d58359000e301c5f38b2307e6448435594270a5e20dc41a87711afa1eec3ec898507c65374a5885eb17b6300c5bd8bf90a2a4c1224ac37f092a1efc3154985930a2d6465e8a478d4656224c2c3f30a5e42c441a88330f8e40f44c291790cee219c5a88b670b9647fcaa14985a16220cc81e94bf167d0fce6468c7f16921a9cac441cd8d8e0b0434b9278800f001c0e6839b07e630b46128c170d1e145c2f986d3104e1eec3ec8c3b0d4e137c81787d717061fec61b43f387362e845cd851907e62e72127c52f16950736003824f175a07345d0424f800e2eb4483851917421aac1274907981a1aac4c242d7aad242c20e6c6ab0bfa139c8bc83e90a360b5c23c86710cf612442158ce7148e145c5958c19120e12243f1859715c21a342ab862f24de07349ec4a478d562bc42978a4695e32ca404d8c18930b2c9c64e8c0a849f48cc4109029216252d45944007849e001c1cd8be9176617cc5e18be50c2a1a143518788849f001c1cd824f17ba2efc34785170be630143698827130a1f5c3dd87d9010231f45fd491da8e607bc6af424f800e093c1cdc6210bfa45e41f4851b08f2511433d9439085608e457891dc849f1aac6248615049e14bc30a86ab1aca1aac627834107361a1448e951d170a31342098ae698932ebc2f98519246620a441387e90f762f046248bcb196212142a582090c5602045e385a506fa27aa63ec5f9176931265e0868f0da653fc5e54b4b8fca28ce853923a913b1aac3c5c61502e5001e0038b1904561e2c65f833d0d0a4b8464d478b8692219c3c5883b113a1bd464b489d8d4654aa403cc7d0dea3122003c0071add1fee2fc9304800f201c3fd8d7b000e22749848c7a913b22745a540079af6186c51984e722f211e49939303000d28ce63d8ca70d0a28ca653ccab0d1e28ca63dc22b18da31ec62947fb84561fec6478c7718f71a1419e92e0969732ac6a68ca6913b1a3c44e4b478f0e31ea519c33d1a91227644e8a32900f201c5a38d711af635b45ee4b47968e3584aa88b52968f2d2c5a386ab0682183c4308b429af714bc8264d718ff635b463b47fb84561aac30b83492a560c4c41988210ff5201e2b2861b100e35be58a8d611649201e6b688071ac22f72403cbcf0b1e201c2f98acf11be1a345d74d498a3235226b6c6f5087d35a684283b29acf2c544598bca9acb0d044304d639f7e3ef425a8ef48f83415419e94e50f81168e31381ef0b4535862978782930b30145be8bdd0a2e121408684df1309357e159911328e650e49d6906d121d3576914904709190fce732923283d30fd41f981e90065355e7e78efb096a3f52671c48519c535562d290ea9aa717f476e953d09191a4635591530bda20a4413931b0fe2) (ReplayFast.packedGroup 6 0x2c442f84b30b45056e055811f0f1203b4a10929a8157047c32086470c9618d43c484ad0156082c29d870f0a9e056c02987a7031210f4472816309fe1db419a85e9193212ec2a58943050e1adc18a87fb27b9056e105854f0f12134402b870f0a7602ac08f86410c8e192c31a84ad10be23840ac815b0a96250c10784ff286e1db42f493bd0966326425d8807050e226c12384eb15ae127c3e7804d072643c20adc057066a0aec19c8c8302b60e7c1599172862b083c4db420b815607c438886df062a49342a581f10e221b7c08f864b02c62b9c58394c1041634ca18ac1f10e221b7c055811f0c8e192c42f82b71286201c5f740ab823e190431a81f101da504c94d80ab0a361c42055c1c501da02aa105c7bf28ed02ae055948c835717ec570411f84161e24203811f10be409c2f18163187e0c240f894750fba06ac24a85a31ba60cc4a3b891d0f7d06ae3c48407023e1c3c81383f5187e02b44a391eb0355082e3c4840702ba409c2ef85e702c6047c61f85fb03e20cec0c6818b06b2269c150916903c21f740f781a704162e5424a420b86121c3c42f88e107ea178c2ef944d208a4b3c0568947256e01ccab286d9075e169497384d10d42136c1058315086e14f45f78b7517e616346648ba6886f05b47594315a8ee24ac2c68615174e42ac419903d062a2fb4160850a84170c2410584370c223ac47318fa11f3220c47ca4437925624a41b38f688357151c4ed411f880e1e24813816302ba0cd424a83350bc61764a1092cf1232421c4a3811f035601cc0388d29086e16fc2d6917695e305bc0b68dba95c318cc429c0ef10a5101e57081f10f12058c27f8af10c3e197440b84070bf61b7c42f884306b2350a421c76d2ad6210a578c1f1080e147436f885f13b62bc4583c3091a6a152ca3b852b12552bc6203851d13b61b7c5708995253647ac346440783e2217c570816302ba101c19a83090a960d9ca494407866a13fc96790872536101ca1c89cf15e20d6457acf3b06ca3dc2578c35928ee1efc575c3671e8d20c62a1803910612b9e1848ac50966152a570c789286e1e240f88c3f0e211a367e185410d192b5e6f4816b1d31201e25d86b70a950ade40382b6948b178c48c495d8066123c92544b389662dc24accb0505fe2c824a6c6a30d522ff2001c04b00050d861b0895c89831314260492992522912495ccb1179524a621884351ced249635b93dc9137249444d900f078a3fba492c3c707820f247fd4907a5524264854489b87860f2c7f94867841a4f72417c04b0092390a403c5491f851fee02680491ca51f8e744816b1bb50ade15b8eba896f071425b47bf86821efa25dcebd02d6382215bc16b1c0d07c63c486b110260adc38484e5066a0c240f8818b08a2493440341f18f121c24417876d09160adc358881309ca0cec30e8309066a51c425681750a0a1f8c291818b031a41e4228822523f607c443387fb28d2051425d8b6a90cf226c4708ea91cc2152c7768f310072035c4ca842101561ffc7ba8f731e761d341e081ff21e1201e403819d11f9201e7bc816d1d511fee17f93688fc71e9c92684d286c30d842d144b7846a1824494892b0bd110567e684b71df102ae07680ab082912ce17f8bd8895f12bc25947c985fe2f923c4c19d04f51dc63ec90308da33b6c0b58e2c8d1b15247e2450f869232bc838450b8a16143c5c244b1896212e477b465d80a2015c66146119e8205b474e460582da3aaa2d1c5a31d6205ac6ff45a382da05bc6e7456fa536251c4a8855c8a974c1c6fc449590be246a213c31f1ba50ff61a287c887e752d42448833124a2b5a1d0c03107610e6e355865c872311e42fe842a85071b4491d923315d509ee0b18006844f18541cc846104f61112003c009000e276c08ec51d208619c409b4009800e276c3858009000e276c141870f184a1474a26925f026e46cc1c88c1702ba020461b8515023a089c5c142838012001c4ed828318421c3c28e944d24be04dc8d98391181a05740408c270a2a04741138b8085070a0c297870f0a3a04dc0ae8081023a407c0b68ee086a34b3c6eb428398321c3c28e944d24be04dc8d9839102ba30240408c1b023a14541138b7e8013001c4ed870b000e276c00481c781024be209bc5fb0e1e1b9a061c6ab0682030ca13400980121474a2685fb0c421c3c1cd8d2521ca1b9c8d983310bce19b4159935328be45a41ee89470fba0eb413785a3038e16fa061cce31065002600480bf8e1e497a004c51d0d8e02fc0048b5b16822d4c2fd870f090a145437391b316d202045b186a709be2c3c160856e801302fc28e870f289a46cc1c880c30c2a002409b82830a2a407c7ff852f06fe2d52141c5fb0b921b9c0408b08826f2cf45ab8b610a2a14bc59d4009a8ca17ec00486e701022c2a061cb35168646545a240bf817e08ac28e86c70e1e1bac8d9828306a21864061833d297e1e1c3c287730f760e841f194f107e604dc65a43f38a2a12542c58ad7021a0cbc5cc43a1a366319462c85fb0abe1a9c24286e7039a02045c440c38c3208ac3638c6d018633321a8cc81191e311c64394bf0a2a0dfc3c287bb0c550a0e11586c718ee314c651861901870f8c2f7855f214252fa05fc3490a3a1c3c05f86a306a102fe4338787236617ec87283e1017e35ec62a894d196502fe62194dd1909))) (q (q (ReplayFast.packedGroup 6 0x28c53b8c71112235da058c04900fa021404f8d790c96119a04fc07d013e0124042800101621b7c40380490d4a158c2b2876d032e25c46dc40b191ca0cda000c00106fa19d42ee85e30cf61594631864918ba31c446083d317de02c464f8a31099e114c5c78c91073231ca04fc07d169e19f404f828d038a0214024800106fa158c06980e50c96201c0af8b5f134903960e280490cea17742eb80e50c99027e024807d01e2192c04f880718de1a92078c1c5010a012423340d38c92119a042c07d0ac615a492880850cfa0be4184911b133601f42b1856924a20214024867d05f20c2488d80ab11750216aaf807d8bca175c03e80f101a609c4042889681a701f42ee85d701a61942078c07d01e2076c02485630aca1db408986a526c2065c4b841138ac615949b0819d112103c657e86df0bae177403e80490ca2034c2f2826f0cea1c4419b831f09c901f60788afd0c8a044c460807d0092148a089cafd0c8a01242b18565022608742df83df02b331c44ed411381e230c42f2880a81e32bf436f86450092119c07885630ad22462078c67d1b620a34024867515fa1b7c072c711181e1392069c049072d028e2eb866f0c961ba204fc0f107b61dfa042c67d0ac615a405181dc80fb07140699362809301f42a88d79013e01f407286490aa2153429d8b4f040630546ce92670c92000401e8565010a4e0413a8cc5009207f45c38cb729b649aa04fc07d0aa2175c04f854d01ca19248a293f1032a044c844800106fa159461c8c791b31044e4ca807c813f14740728b4f00fa154432485dd264e09842eb9145032a01242a6839f0b5219d43808001007a1db48c588e5066e0cd41228bd726a60b3c5c3835d0336021466e809f0e41039603e855115f901f603e854f0bba175c0728c630c9903962ee85d725b5027e089809f19a201fc677409f8e5a044c04f8cd081a719f42b1856908de0be43c840a3933a0bd203ec51d01a6499c069815901ca14ec2ee85d70ad2159c8448101006601f4051820f07da1942051c3c3048a028a069c55d01a603940ac82010cfa0ebc628827318a219f4337821f1a810ebe434936284e70bcc42f42018cf619d42698c1f010a0f0c29d8001007a17942eb85650ad2159c49782730c8e36a464a88bd04021c5439a80fb084a00cc3e6807d076a07f41d78d75124a356a069c15901ca42243b680d3041e2a841f6cc5118d610a2107c67d0ac615a423782f90851034e49780d30fc25042051c00106fa35cc66d8c3d014505669a785a901ca0f0c2f285630bae15942b4808502b20394107936282b34944a09824502b2446c64a864e82b3087c33e85630ad249443378d4081cb03949338158875f36846da939919f5056633d867509a603942b28567084a1f341da81fd0eda29840c889b481cb269c33a85650ace1db447280e507da1f3486792c1075e01dc83e40e581ca0cdc06982b32821034e33d867509a6230400085630aca159c3e683b503fa034c4a140e58cf619d426985dd0bca175c19b833504de074417080e50ca217742f185630aca159c9a285bf08a601cc8c440e582b219ec33a84d30aca159c3e683b503fa24a4069c5670aca1f341da80d31172039447049a7a69e083c33e88e51801083e28d92592535080e10f92748403080410782031a7108066b582011a89119e4608522809301242338c1c912f225c6a541db80020df433a867b0ac619bc10d82e103b5225e000856319b634ac44b8d76933b00041be85d70ad2086c9b7494393b228141bf89f4873f0e7c000442984e600041be85e30bae10a42b18c3d1a5627744ce81bd12fd193e695864f1a7524a633a867b099e4ebc0fe89b482271cfc000837d254e32940894049809e012467b43c380020f041e18d9a923b36a49b1491984ce11ba48bc21d05e5221e33e85630ad2071436f8886872f0e5c0e281e491cb15a42b381670f3523860c88a8a917300041be88b902d633ba45ec04d00963452451c269195112a608084a891232fbc0588b64911300840308118906317ec988468380ca018c34148079a2605acaaf8cec8ff7481c14647cf8c3a101a3c4c34719f91b669ce804485d30ba4525462f96422c642708b1a8c2329a43518a6c8b1b1b9486345739a8e19042f4450b90be29ca275c62f0c725432234c43d02fa374a21ecaf1122d06ae94581aa84a718d4129443789ba2f9220ec41d26b1101e32a92dd0ca50e7e1dc83c31b250e4e1f78ce4862b186c2df42bb911215cc44842af917a2a0a123c16b1d9502ae18480aa82db0c7c19840ab841605b4055925f0a3a217c2ad894714e5082e0ce89da82db058c3c480ab048e082c3d3816d066a0aba0b6cb0304161e9c12380ab050e01a457988fd132a05b2105c163048e082c19a87890156217c157d437055e01a2105c20b048e2c0c3c480ab095a05d403480ed00d22bcc7628efb0ffe4a6c45189950e9a0fdc7dd816d1f921ed41e080e308d1082e58180ab249a082c7bf42878e6e557c7bf4247848e303c0558044848f02ac8b7420b9faa3f3c2a088fc83e32654034416d9faa150c7e4415b9d4e05b47b5411fa1ce04fc119880481570c24055811f0c961e240ad849503e21c3c2ab8c0f09da13bca3a82ba83e31e240f880ab02b6082c9268dd70b4651dc47e852b208a24aa105c0ab02b6047c325854717de) (ReplayFast.packedGroup 6 0x1eec242853312ea0e5e26f858b205e531c25f4381915a0e044f0896713b20d1c91787cb0b950e0634785f315ee4852137c96b13ae27d44fe853304dd0c3e4b589d713ce2034853917c85db27a44b486ab124d0b86089855c85771a148be882120521f9487d8274850717d42f9897e808f011c29d827b0aba02ac40f81631a220a0c5de9121057647b46018bdb17fe06945fc42bba2422ef4055881f259e0cdc827849706b21a84a609479106e2ffc56e8bab179a15843078c5a8507000428281c5129a047c0f68821205252d414f82250676357a0f6d23b244e48cc627411f8002047a0e2c0010a0a0a0c41488210fd240a44a694b5044a5304310829f068251745d38ba917362b2c0e28561185e10b40f68ba4853f42fc8558615179108963df90bf163d07b611285f9255907165d38b9d217e0cec09641b98bfe0712023c19114d60644023855d0206122c2828a690d461a1491d882910421fc4814951f03da0a7c35984d303720abe35189112156185452e41b98002499c359861b091616e4000830905d2297c525810d1d5213fc0dc429f8a0a1a14351951f247620a43f48271053e2e9c3c58a8e853f48ec4109029122242fa138ca6709fe296c0f9c00114be28e461790dd0bf229920f6c0010c3e253c40e813f049a205c046839503da05a407d8a3924fe24446af83370f4107b6000881d0c3e0fbc15485e90bf2299c3fe8a6483731634a864085863e399a023c5050aba011c0428191020606e453041c5a3be1a5411741b9836e1b1407981b915262a1454e90b10a5e121426f88351b4e3fe4168837f14aa47b455b41b98bfe1a1491d951f104240a48588a8914f228f41048621056653da079cabf153607b41384085808e15740c88103000214140db84ff259e02140798a8b145e29f45548a950c2a48cc1f18489002a20a45208a710f5243740f985f9154503ce00080f3038a14bc5448a9314f2327426f87d7013a28f47048a8d0c420abc19b40f381e62d2c51b8a85075e2a72079ca2b15120ebc53c4085954e2a44297839e808f00041f7861f129e09341cb81910aba040c4a7824d0a764eb41f7850509fa0234023833702d203ec080889909761f8c25a8a71145e2a541a08ae51551011e00081b7275a187c21780470372021469383390642543427585b90c8217e444d88eb057603cc14f8a37150a2aa455b809d09be388214fc6890506209c3ec829f110229f429b8aa30fa60bbc2d8830f0e490a7e26f947b05fa3482079c395153a2a5c07983f3105228fc3f8829f0ffa166454c4085a75a021451b8a851552126454e4085836e4eb434282832a3e209c3ec82e10c8217e431c88eb05760bb41c08085145e29f455183fb036a1c621c0c4df28f60d9c7a642ed91362a5c5168a7b10f602745808e091c0e05242d8913685c3000486e93f9147628fc52086510b4a0822157c5f92a1906e600081b7085e222c55f8a3515062a9c157888d15360dd48f486410bf218e44758ab511361c643c0837f029206e489b8e1e808f00041cf83c31a4e0ce4a8684eb0c8217e444d88eb0802244c15d886926420b844248d3d008e0bb489b86850506209c3ec83810d750f0e0008899254621a403a806f0ae634721d7c09d09be38ba1cfcabf055e2a6c1418e2f1c4a20ac24f9498872f17fc3ef93f915d219449f493450b6e16446804381841a333a1bacabf15363274524435d95822a7c26f8aaa85db28dc55b8a85013a37947178e2b03724a0213ac9b1263e26ea139ce7f02fe05ec7254271954e42c4548426f8be61e22123c1811131083e19b948e84070fbca6f4201868226b20fed0b114c102165288a7d11022a540428aa283bb48ec54141db93d227c44f789e7041227520e2ca2f0a5e28aa0dbc6a30d562a9a0cac7bf1a05057e4bb817312c905661238e18822710fc5004103887e2a7a079ca9723c62a72078c7c916e5039630b850e81bf408c6b440d59a461952069c10309a902c606a80de80fb122c03e40a38a9a1d9a04fc40d1a59026614580f2810b146404c407d86ea199a024c49b070100062f1867b0a060004024868300ae014c33a867b0ac615940db8a2103fa24fc49a89391276169c936404980021a0c02b805500a619d433d8565036e01242a6855103fa1fd2024c5dd000201442f1805708b619ec33a81b70d06014c2b185650092153c0fe893f127224ec49085a712910126000867b0cea06dc030806509ee1572000c0b100fa192c0518085013e01f4000804918e22fbc69b8c131aed02c66bc80a380fa00041018085013e0124051864b1b3a31bc5f740a380fa00041018085013e012433a85dd18e22fbc6ce86df0e221c1c693807d0002080c04286750bba027c0248c7117de367436f87110e0e039415983290eda0d5a042c09f00fa0124324815880fb01f406986df038a02c40f280850145034e0428c5681630214550409f8002012433a867b09e24d741e892be810b000403e85d70cde027c37480b1110e054c04240b18f224d8a04fc07d0dbe2bf2042d2a3000101f603e809f010a028e000891d0bca175c1388896813f000402485dd010a315c33a87110e0e027c1768c0e813f19d42ee870700fa175c2f2826f1a4d021603e804915fa1914233407da69e0006024807d010a000404f9089016207146288c6b1352071463585630aca)) (q (ReplayFast.packedGroup 6 0x11cc2a880a900ce14141ad81790c160e8c0ee90a7055d05e61ad860b074629a2033c047015211cc2a8806710be2654184873719a60ba429a892a80cf011c23c81db015206e40f2848b081a1acc35082c508e6154427f860b00ce05e4933825c82f31a1428288c9247620a43f4951f04e104e62f990ae80cf11cc305848b081a1acc35082c5095a11fc29d806704de499c83e84cd23520bd403a813923ca0c840d581af2222179446a88f318be0dd470d817910ce3852137c8c914d109768d4863105e9076e023847908e6154429d850504de09ec17682d702c60a0c31b81db13b214bc4ea41db85060b5c342917d03b620841be902904b918de80e84df0f06272216bca0913c227f416b89ee85db1b0c5068a01144e279435384df090a1f5c36e8dad143a209c2fc87bb0fb20b445da8081135509be023847908e6154428280f30c6e1904176826e8c83283450089f3144e137c298901c8c6f25b44bc896b12d225d426f852f203918c618f86468c47499c46441ab9a8e0fb2079c04708e6154431880f326420bf44ca860b119218dc0d540f38a0a188c07986370c81191e19083ed00891906810864922bd18de530852f14b918c602384730aa229b4311d0cf0c16232214dd13505360a52308c4d1089623222f4c5e923ca01a21cfc7a1073e22622f4ccd30bd22bb2305c0eb231117a60c28ece8357334c4348fa4800300040d545e5800218c22f1c00110a5103e000840e84a7000412945dd80025432260c0010981175e00089448b9700046af45b9800230420efc00103bd16c6000956a8b5300043e8458d800224c22c5c00114050f3600083cc8ae7000487345698002341a2b3c001114515960008ae88ac70004305450f8002523227bc00117a113ae00094c284d3000413444d58002188a14ac0010529134e000886a84b3000412c429980020a62267c00123d1132e0008a7e811f000404740fd800203f225fc001128112f600093f889770004973428580020a1224fc0012ab9126e000883e8933000486e44898002548a237c0012811119e000907a88a70004a5c4449800241e221fc001287110b600087de88530004856442580025002206c0010b710226000808888030004224428980020a221f9c00127850bae00082ea87db000431b43d38002132a082c00102090e0600092e2861f000492142e180024aca165c00110290aee0009082839f00042f441c580021a020bcd1af1889011e28d804682bf02040e78594823f28cc8e04047823e07140238505277a05e417082cb09164b0435089bf049a26c44d789bd0c2a0aec0ca853502bd0b2e2828047038a05e417093bd06fa09341658a0b144a27fc4f8881b0c550b2e165838104ba20d441987bb0e2e1b744ec862b13c10976456830f139227a430a825c861f42c418789ef0f76209c91d430f8c5642c44f7428393ea279c44e89c682f3011c9de81c5050605e496086a10d66058c4df93bd0a0a093457b830f244e2084814829e82f3058c14181c5115a011c1be850507a6282c51289ff12ee18ac29987b920521f0c37b817909790f4e0e282830a0a0b2a141c1c505c1093e14192150dee1a3c4198c93130107ce35189bc838b047c023853b0aba4ef40e281f3015609ec40f92c109a2424c35092670256227c6158163177a4484a3c883718062ffc2b0860f17b62eac5e681a518b62fe456e920503aa16f446b41f3832229ac0e2c001008e4ef429d850503e6093c055827b103e4b0435083d303da20840e29029296a13fca1c822487a734442ae424f83e6011c9de855d03221414081824d03ba208481482af14d107ce0b18047277a15740c885050c22040c12792c10d66077441487e914d2296c52f8a67193a13fc0f9424f8a0a011c0c8855d02064ef412680f314ba093c53041dda46607721e1c0ab06120ba4967854a875f1a14348439f830a1f8a123c2470f410e5e1f794b6808f011c08fc70d0ab9011e2828047072e1574089839f137e044c08f8195937a1a8c4d8861502e6058c4d6411f8c3e253ca608817023e058c93f8337135e0654827439f8a0a26fc13ac30f04ea0e7c4f0896713aa14d45a5439f8dba2084814839f0d460ebc4b4861515ee42aa1d7cf0b13610e7e4ba8f0b13dd09d6000830f0d1e0fbc30f881d04ea27844b389df0d460d1c30786cb02e617ac1419083138509d6217848b15ee17cc34786cb04e90c3e4b589d713fa0d1c2f986a30d0a1b2c187881d13f50e5e023850505c226fc1658381072e076c4f089d9049e27520edc8ad03b627a430a817302c627220edc6dd104240a441387d9115a42c44f781db09be1f5c81785a513da48344cf439780021a3c45694c1049a0e541cb898d0c2e0d14a8e817312fe1f7c4e14397915a1b744109029073e0e5ca5a8990872f1b7441387d90f8e1eec0ba8485072d0e7ea5a8996870322b44eb89f513fa17cc34286d3104240a485894b513ce53044c742cb84de0b2c176c2ed070220cc38b86dd12ce14d44ea4381870225b478589e8870314cc858896885db22b417689e116962752176c68f0be61b7499582ec8597253c126839507020b2c4b3853313b10b2e1ca83ef0d1e22b42f986dd1052209c41087e920520e7c4b68347296a1b2c4c88a07074e0004a1c8983011a285c4e490dd0f3617e416594a9080a28121cfc7d90f8e) (ReplayFast.packedGroup 6 0x1c403c80750e3e3cbc02681fb01be1c843af839b277a3dbc78e8f6103820914059439b82ea3d140248f6501be086c78e803b03f6088c04580d500e201e403a871f1e5e013407190f10eb60e8c7b7839b084217321d1cf6b02b62aba1cdcf450446022c06a821b1e3a00ec038807900ea1c7c797804d00923d9407181fb01be1c843af817526ea0b3c05593c905d7150c7b640df827a05240a08eeb1ece4ea475340499e8a088c04580d504363c7401d807100f201d438f8f2f009a07ec00882eb1ec201b41cd9359083a0fdc20f95451ed609f43108ce71cbe035c1d193ef01be0dac256838300921e647b38721098e04f477543a39ede3d8c2c4836d0b661fcc1c1439b9e8a022c03891590c3e4d9c05942eb8022228430f83a281ab3dbc00883c9078a0efc7b28f611ec622841b780d481173d1404582eb1ed9022e50c808b1ea90bae7a28df701b6086c78e803b00e201e403a871f1e5e01341118f6f03f605d417582171ecd0bae0a483cb0a824f2210bc07900ea004427d41ed8992130c1754011802204a20b8c3dd042d00460f68eeb0a760e6c7b3854d1eda3d941ef845502e20f6472f8435082a131c7b183bb00221f5429b43d983120f620b8c45507363d9c0f68eeb24ce3a9c0a0854d1eca038c1ef8f6d0a7606843aa875b0f3e1ed420c84ed098e3d8c21893d327a24e840b88f6088ab12b420cc39b1ece10560f683a5921a3baa1cdc1ed1dd6014c26d804683db14ec090812907be07b47b2854d1eda3d9c25a839b008e014413a8883000e320c7aa439b825207b47b2854d1ece3db425a804704ea21620f6c1ed08ba4e942ae41ed81c604f41ef853b1d4e07b450c82a5834223b43aa41ed9d4e0e6c7b38f6d074a12b425c8f6303da0e040c68f5d06c63d140ab933e83db3db4071813d07be14ec72f843503da0684152875483db04a47b683a509723d8c256845d0a763d540f6831f1eba0d8c28d929b259e0ca44e78f4483db001c9f481ed27610e967b6845d07be14ec3ff874f0f1a0e9472f84350a6d0e968eb93ac8737117426d855c84f30dbc9e641299ed60e6c094845504f2050420a812902ae0e940ad83df08ae234477583ab0e7e1d5c0d0894b0831115e04084ad108a3bac02184c309923d7445581c488ab21a475344159ed63d9c2a284148833038c06b8f65002e397a20ac55913b50e961678279861204a60ad83df12c601147a2814702b63dac1ef818d0316397c7758f6d01ae09e43aa87471eda0a94094842f087212b425a8f6312aa3d9a0b7d3ab0749056e7b5815b02de3d546fb808b01f610543f68044882b056c7b58f55011605bc6fb8045063e3db429e8007204e50842ec85df128e194a1efc3df1dd605ec7b643df82ea3db40bf81811cbe3d7408091a7011a2e4c0b443d9a40e0e0450c43c3827a050477592071d4d0e9626181c4874703bc20c84be84f314f413c439b8a7a3db2185c30b1c9d0dd687182ed89e2225216cc5fb09310b5e23f937a85770d7c34a82a0855f0d1c43040898bfa0f9430f91590112163499a42a3808e156214fc53328f6494c8e0428387b6322213ac05322c509c6a14883084df0a8c99b82190f55034602385568123478404880d0849720b438e88290ee6092c1ec836884bb1a8c3d8925320e908de96b8236849f11ac1f292730c3e17f43868569213508de3df8b2481b308dc670401181b210cc00842258d0a4c92107c3df1a621d420f6d33d08aa1894abf40a9808e02a40f691d112964b144a8854d0d92564412e86790a364e944b1861d21a2083c1ab8801066e0bd41e141eda3a2252c4a8854d23ee1b2430e90d104ba07b4107d0ef057a17fc27f82ba83db0d5c400828f041d02a605489630152011c4a592c50a364e940f6856f0e6e01a418f83631d9d07b61ad856f12223b3a054c04712a2153426d91f70a0a146c9d280a90ade13fc40085e903da12642fc826f07362bdc1278533044909be50089e5141a1e0450e41ed86b607b44e0425d99761f3a112d1f7136a298446493ad274a17a20f6c34703cb3fb40bd8f0283bb187c22b41db96822e24632943b15dd06be0409448835717fc15d41958e560e94019417994d20d2c5d440f38f822082048c091039d019e18685f0808f147429d8505008e154403380f3259a05e4409847308f24344003833b131626fc4de89ad045648ec4d789b10cb620a430c846282f3154416c40f381e6019c0238551102611cc868860b118e04e6464896281e704e4023855100ce47444ca84ff0c1603cc9f493ef299a43444638357087e0cdc1078a611ac612c420a40f38c3a4344399831f0c8645bc434806880cf03cc03389be81e7146c0798067008e154409c8c07132a13fc0b18161177a44840bc843f066e384404e8adc82f3502c1ac818f24ce3b3a09cc473008d03ce03389bf00ce29ac07980470aa2019c09c8195132a182c3118178832b15444ca8a6b0c22499c0bcc069068e4794767413980ce301a054d1af1191019e023850508e6019c0548195138102a603381db008e11e4239845d0a0a02ac054881f129a058c27f81ed105220843d49029296a089414f843f06822b2c5ce8139173502a60238067015611e4239845d0a0a2f745df8bcf0be642f441487a9215e4fd431e8adf06fa53a2033c1db008e11e4033850504ea2702033c04708f2)))) (q (q (q (ReplayFast.packedGroup 6 0x6f404085f32066143441382250f7616940cc8b17204a2c720a1c6c9011207b40b181bd03ba18a458f8183028614ec003898a82872c8458c862f0285060e0f686c901122c7c59081dd16321a9c0de808102c618a41f285fd091a35748238567049e1614462862f0305083e364808903da2c840ee8b190d4e058c0de80810c524e9c3bc870d163e18bc0a183e50bfa12346ae90470ace16144628183963a14140c1414396361a9c0408b130be6143411285a50b4e0fbc58e8161028507b6966870d03da27345f741eda59a1c344ed86850d920d540639113259a52ec35786a10cf2436c0de808103ba058c314826d17422ecc569820f0bee08a441488270ee61f640f682170d7507b68898ad317c616942d381ed17c109b62708685018e444c364820f104e1f6435e821785fa024a0f6d3d9209241b4325829c8127031c88983ef2982192c1e68337012633a417941bd83ba1b240b180ab061207b4a5d8355259a031c86d866d0d421c34889833304de26f410781bd104e2e845b58771174506f63618685041e209c3ec8217037a46f45ef8b75205e35647bd82c1095d06f641387d90efa06f4134c0ab133506f6963868b037a40c42d293d917c1085e5648ad52aea2b4a107c685239e40cc56641ed81561b24044898a83bb1b240b18089277251c4409833b16222c8458d8b17250a51ac41388210f761df43ec905503ba2c1497b82ff258e2b0c25586bf036a15b42ff837d0b4a160458e41dd8d920224a3888af0d624ee40408497097605740b08857058e25720a1d3d90bf248142da81ce811302240b18b9f17b2050c1d48bd4828702240b181dd0a7618a40a185f917b22e7c47183ef039e09a456885f51165050e29d814283bb022413b81ed23a2434489589db03ba083a0f6c70d17a5022613b82170ad602243868ac503da4ee43588277042e15ac044870d0bda1b5441387bb05d61914236922b05c609b2175c1ed13464ee2171c4db092d07b613b82170ad602242d6862903da1de44b086af0c8a18fc8a094ad074e111c1e681ad07e613520f6c277042e15ac04485ed0e1a07b436a88270f760b8c175846d04d90bae13b82170ad602242f6870d03da1b5441387bb05c613c4314826d07ca0dc46ae85fd0ac61a32136c5090d1e264c24184a306fe2eec3de8bb881130224107d12b23a218a4239855d08e625444a58ccb041e16fc15e85ff2289022689591d10111085e10b91d1225609b4044c4f105c607b4284901b0a4602246ae42e3a8d610dc5f7426da25643448e8853b04f626e40eec47326aa16ec0c681dc842f1c3410b816307d62e8a134c233031a2ac43ee42178e1a53540e141ed84f61a920e1d547250a1a920a1c3ef0c524e443bc93b9221619b433b89931aba354c0a182690b29070604087a30389068e05589ac830717b42d3822482b702ac4de414ba8d6343a0a1d047082e239a094c61d0891048611987e10c424a542ff82b3282a069c136410587de253c30f84bd2135037e3c388370df103561a3833f182d02ee48588f68173065c4ed40b18bba1592053c5fb0935022e358810480ff029c84f406d86821e4a00ec0f903da04ca00bc3ab0e8a1fda008c0d51eaa00747b383db002213ec094806d01be005c1ef8967083600747b383db024237dc008806f02ae011418f814b1cbe0234047844d052a0322036c01d1ece4e9475383db024237dc06d803701be005c1e183df07ee01b472f8051011a03ac06481f722d610fc7b68f6301723bac07b84b9171621143a682cf011601ec0ab916f0c620cc2036c1211bee00747b3801707be004403f8eeb23ee04040a884231eda12b47b18439276e1ce43ca814300d901fe0908df700fe0fdc00e8f6702524e9475380db01be005c1e183df002203dc05884ad024a1d3439d80bb085e47ac44940b187b613cc8d28ce5085e45bc022831f0161052e45a8600824304a406f83df002e00444ca8f6505d625ba05cc01d1ece054400889db09f60f6c95e401d802201247b64017829602e495e81211cbe007400b8157008a04840c68e5e824304840ad8eeb031624220adcf6d0242052c9d28ea701ae00448b7815709f60edc1e881831ec5048609084ad029604a49d28ea70282037c06b80b502ea3db40ad8eeb031e1ffc42287490e8e0b3c39687550342150c0b68f65048a26543ac8df682b7052c00e818b258a0112090c14b074a3db4090801113b6052c09493a51d4e037c05a81750a86320c7b289951bee02c421784390a4a14ac7b18a0d23a21b02058d3b701621ce4122874106620b3c1d5414b9eda3d9c2a080b881bf004410540498a822fbca358bd28077069c9e2401d80921a74753803b042e3d9c0a581750022062c0c68eeb1eda04a472f84b50a82035c00e82e31eca1d1c4ca87551432068206ad2bd017300444ed408b809e07ec05c90f11ede0ef41dc8f671ec216f4a4a406daa363d82024c03b05fa011201dc1fb00ea01c403c81751e8a1c7c10d82231e5e3c747b781a3011603540248f6501be3d8c0e083f7007610847b0806d06da0e0c3ce87970ed21e7c0f3839d04ee10bc6738672807716247b280e31e3a00ec797804d00223dac0ad87b7279204f40a481411dd63d9c75380f9038615c403694850b06167c66041c180e24a6a06fcf4500923d9407182230116035410d8f1d0076) (ReplayFast.packedGroup 6 0xbca10ec21d0aee500c95042eb87b6230a171c04713b50b5607189f685730f6c95542b794263ea2029c05313b50ad630a852b0881026e04d899a85632fbc29589ee85531d0c00787ae854f124c01942a3868240e20c1c42903050a76159823113950a4e4de82ff133509de09f954a84eb411436b86db09d509be2fd85b90292194a0a5c9db029634220ddc6a30f62494c2e9414981d613da073c0b70c2614cc1cc8803088611142d2845d0ba2480432a40838d0e1a8c1a082c105fe3324a1e8083110a09bc0a4878f102206ec1b4868b01c216bc15840658c42516c1628081047617fc0d582b30fc250fc8ed806300ca039c0e288d3054103ce2f980f3206509be16083410d9a0b52136c5e10bb603ac165424f85820392057c5510a9e0342004c009015d070600481c0848f002415140d18012034206cc00901b106560048194837300240dc40a9801202a2023c009008d090e0048842845f00246974229801211ea112c0090569088600482b8842f00244ab412d801204b2107c009055107c6004865683af002451141cd8012211a0dec00910c9066600487dc830700241174177801221020b5c009103d05a6004838682870024402413780121fba08dc0090f8903a600487b2819b00243d1408580121dfa03dc0090ef5019e004848e80cb00241bc406380121caa030c0090e4d00ce004803280bf002403d405580aa18743838057864a112202ac61d0892002402a86b10dfa477c3578677047e354c19082a90a7e46c41d983e680ab0024868861d0fb5014e0ce896280a3145c52f40218a7609ea00fc3e9039d00660f88af280130064425801f0012141428885170a3200845e98915026e0e42010c84b0032007c00485190a2e0fa448a401f80ae014430f83ef08b50026425805f00ae0144029806100aa007c004943709a222246eb88df11263b5c69e816b1c5210cc6e44009803e015429d808500120064425827b00ce21e200fc0550a760024425801f04f603a200fc8f50012021402a80570916014c26c88df0c2a1a84a1b8019003e058c43b401f8d0a008400f816928ea0cec64588d880c30214004801900c2017c031806518ce073409b80cd023614ac4ed413780be2914843806100ca146c813847928dd046e02f806500c2018c63381cd010a002400c80cd001200645a58bef033a212a066c84b10f2247c45881630dea240a042c009109601440298a7509fe1974066813702362654042819312450216010801f02ea05a402b805100a60c2c0de81770109046e01080610232046a09bc52d0a6a248a066c05f00ae007c02880530a3602b4444811b019a13442a788c88237212c0288053119a05ac68c40679696223a004c9011096015c028805300aa14ec409870d229e434400488c910ed00261a9800880ab082c4254019803223e2012c70d21a100660108019003e05a4012851d0306288442589db00ca147c444801f00be02b427f865d0902225436f82b6804b212c055808100c2015c0298065026e009427d84d0804b212c0558081026e17ec02f801f256a41bc373806100ca13e44ed8889028634d429e86d0804718740e7401982c60064195806100c62224033401980c2017c0318065041e00648438c670a3e0cb44114019841e0184010811b003221dc425805108d21b7c12340199096083c03080210236017c011802500a2018c03290ff03ae066400c846909fe147428f865d0716091c240946d0642195438d85be8033014402a829d00c20084425811b10e621bc43e8871021a0aac00c420f8d2a17ec425805f003e0c9418f8449039e02b427f849483db40744f1900883bb414c37941cd84620acc3109168837b014402982f71a2d066602f80631a8e0af402a80510c420a9a0c1c06100ca13ec13a4143828624cc270892c828751ac26e893e802b185400a40c78bea163c4c540af820e294c0b440a782fe05ec723402f9ef6150c7ba402b804a00ac01780310486029a049c0ef015d02260a192cd01121c240a192cd29761abc33c80c706aa51c431481630126234446e4089811202ac4df8b9102870224314814303323b740de87090e1a058c5f88183031a4ee20c1cb2317fe184c2b08c030fce2eac24683950bfa0f946ae904717ce159c270829317f211640c18bda837b3b741f2862921d61c148ac912b0442493c2c68d5c8333066433681bd270e14744ed81990d6206f438482710c521c141a985fb028607341f780ab039e113c0b0832f06ea090c23883a0839b066435086b1037a19b49c387090c521c1419d835309e214142fd814302ea26d44d989ad137626bc4de898b09c212142b0822b039a062c24383171e1a26e43c294c7172d06f6044816303321ac40de853b000e26fa0dec08917e206744df41998286022431490cb2b224d245f88c030fce2ffc5de819917f2121c5ed4199964615845d585f90d8e2ef46018bf117b6141c0c18081037a066439441bd8906264a0ccc081177a2f6c283866929f21e14a5f41838d8e300c5bd9469224652bc9c741438c521abc0a181830bf216dc2cd85a10b39060e8e887090112050c386862918062fe45de8bf101822f6ca3586610a0e0dfc2d2922b09e2148c7fb41438ef218a4236896081131b2404481ed041e050cac98b1282870774364808903da050c8e8870d0c5e2c6c5908b190d4e)) (q (ReplayFast.packedGroup 6 0x31d2071c63f079a0204866871080f3058c2f3806301460b1408a80790082011c03880e2808f011c81340e3848208fc019806301c6080208ac0e9017302e402940e381024c6407183fa808303ec020821b05e9038e02f848103a6038c09f406380c6001a034c08d03ee1342033d09501020a2c0d3906d14861acc0ec83f300c9018e03780a3058a0204319864b0c8a18fc0348153029e0be40318115079a11bc08d834f01960a840d3906d00ce484a08dd2a92406081a08ac14f00ea08d411f823b19fe4dbc901880880c701a4162815305f2053c236863f0c66028c08d8165064e018a034c63f0c8a18cc03a80a3058a02042f882f3029a045403481cd03e248ac03181a9079a081e8b684d080c718fc322863300ea018c0d588e926dd073631f863300d2191432580812aaa1bbc25b81cc83e318fc322864b0c6601d410384d1277a4dbc005803124064fba0e6c40f082e08fc9b74155a81a3b9a051c2c5166605540e682c502aa07c4051828315f2088c48b40a3842a0554051816307b6425442b8a8104b2015411c894709f2154c69f813884b3058c10a954c8473204c27d4215858a08440aa81f102c60f6c310823b0542182c23984fa8423085410882f283e307c410fc21f0ea50806388800683d30cdc00341e38402270201cc04b007223fa0b4c22128bd042620693e90381021e1f7851b0c0645e487982d308d610aca26808702120e241878169211608e40f1410785ea17c443681070bf21592058c0b108a607a40d390f8830f061c1744255a8d2145c25942278baa33e2103c2350ae901ce8d790f7150201cc48241fb919e38e40bd8d1883434b14178402d93d600b20a8c4ff0161051e5d98531188d04d638780ed16d9049e1ff8962824b3e341c583d50aa9046628c8b26822302a42ad40ff8e1244aa07ec0f724be2ec207bc0f701fa2aec4ed40fd8ab603de07b83f7128d03de53980ed10bd02ce8d985fb283a521c05985390caa01cc038831481db0204ab640e388da539a067c0cf0c3e0b2a06dc49106f5035e213891a811f0624ac1408b8a9a011a042c52f044d01a612c858a80bb331c4b1827f1471016e834922510d901460288a6a805b21b408c802d161a0bda024c12f011604d201dc5f9097a53b201ac6a3069228cca95401d889a0a54136840080331c4427286b10265001e0038fcf003215047ea4019800e00746ab803b000e3f3c00e8efb00923b1407b8019006a01744654035807600640038fcf003a3bec0248ec501ee12747e9806900b600d2034c01d00bb05d406d95028033001c7e78049078e00647e4405b808e51aa01dc03b0092001c02d8fcf1d8a1274132405b803a3bec0248ec501ee04ec088873d0e8e049a01dc007003a355a003c01d1df60124762813b011e14ec06b805d054a001c01d8fc0800f023c0248fd500323f24034800700b6017406b853b003a3bec76280f7027610c425c88a9024a39a43a693ad0f6a4f2a01dc04900d2001c1e8803b04be03b404282071e5100ee003801103fe08341028f371fae00ec7944007811e035c29d801d1df60124762813b0072012c0038e6901fa00647e480e31faa10d489b40fd80ba023c06b853b003a3bec0248ec501ee04ec01c804b03424f243aa80e30e8e3f243ff854d095a3f547e984b901fe3f047dd93bd08d646fa003c05d011e035c29d801d1df6012476280f70276001c0718fc90a9a00647ea8fd3034203fc3aa8fbb0e8e1ffc25684b904f23f02071c05d011e035c29d801d1df60124762813b07760f047e08fbb06de0a940248069273e2bca003c05d011e035c29d801d1df60124762813b0072012c9e4871500d2036c3a39393015606343ff91df095a001a06dc049070201a2047c08f1f92276c2a18fd4811f012400c84f1095a0f6c0248ec5003a3bec27d81571efe0174407884480bb007477d817b1fa901267ea80490a76150c2a08fc90ece3f3a024d3a50091007600e8fd500ba150c29e85411f923f4c7e781510571017602e808f1f9d035e07180d71f91023e00e890c80bb136c024c24713b500767ea801d1f9e1504024401d82a200747ea80490a8633cc7e4404993b6007625680490a7600747e4855d01c6131c7e0804f0776023c7628039028203f4a3e805d07ee1e9406d40fd803a1574276815103f6017c07e801d224e157207ec08f1d8a050400e855d098e3f047e4853b095a05d407e8069031603b448440fd877601247ea82d50eba1d541fb879f01b74f4c9228fbb06d63e32047c01d0aba132407e401d848e035c29d912702a2036c256801d011d036e9518018803b05440a381411efe007476240d781c2036c06b82891eaa3844734846b04a9023e0ba80491faa06843aa876b0a6d012602482fd011d01261238048811f023c171842f1faa131c7e084390c1639a2171c049048e47dc024842f1faa0624734843508723f247e083cf075a091c2a6944c811f01242178fd51f92157421882e28093276c0248fd50a8615047e482eb1f9d01267ea808f00923f3a047c30b085e3f542638fc1086210e47e48e6907b6023a185cfd50256276c2a185411f9233cc7e742fd85fa0624734428981c2036c06b8f551c2239a49d68ce70822107c14442fd9faa10bc21c82e38e263f02132c2e31fa5081e1038f7e84ab490412a826508020acc67342f78592) (ReplayFast.packedGroup 6 0x11c01f867904fa4fbc26c405d8022022c0168011286e409c37f916b021a251c08d93a500ba0cec1ad80d702710176016810d02364e9400884ef09da5134813809500124114245847f01d2011c030805d0442236c035c331000d01762ec93e304fa08bc36c40478bbe179c01f93e302e2310201fc6490426086411e8679036500b600885510aa64114a26811500ba192c3878047286e027c8d4920722d6040404a85df0bce176438689470aca01f40dc802d01d60c7c48380b1013200fc4b18113131603bc1fc806b0d3e27c428989e681330d84678407da352481c03e843d1bae168c0c3803e80fb0a4c75689b280bb0174a1b80110aa2251c2a99045289a04540c5818902c6122c0808137008e0254387864b107a07ac03e830901f20cd47b8407d8bce03340b581c9121e06cc19b81f880bb00442a98551208a513408a818b031204ac0b1848b020204dc02385df0e1a08dc26b80e8802350dc245805d00221c340579027208a058c0cc815d0e1e034427684ef07ae4e94688807d015606f40af86b3275602649d6818d1236374c19b85cb0f7d02662ef818f06b2089465c85bf1a5101f64d989bf135e078c0f989b11b4a1b72008c8130ab6147402e816300fa50dc02e93010ab60344276851d02c64e9404c816106b208dc053833702d2183405d8ecf002202b41b392591f1502ee4d989c1137e26bc0f9868f1915029e11b9536813308840f4407d900207a202ec05d224e034202ec48b00ba01f48b0904307de02bc895835b06be0c8c192816502ce18b41018397099e065414b81b301a213042bc85ac80fb017419d943710260d6c1af80d109da13bc112807d0a9e409c0308d29274a479497a85f102424b3c06b8963052613a203ec81306be034427684ef044a0d6c1928695286e156c40086530caa147496785f901320c8c0b385ad0576032c8bb8071080d017606884ef00ba4b1468682230caa153c694902680bb0344a1b805d0a9e01f44b18045014e001c13093a51d9d029e02293a506c60a1a03ec0d100ba153c03e80918302346a03ec54f03c90176571855b01a21c3ca1b902707ae025427784ed274a017403e80a70232024461540a7814e0ba413185a304424cd2053ca750702038c6e98185127902460938255068e181203ec96302260a4c57b8f811f0e3aac4ad88fa80bb03449d29027012a5134004855b0e1e50dc1eb85df0bce176457190450102085c146917720da43e4048813100ba049c05d807d158e30cc4f2407da04e17642ef90450bce0254a268009010245dc06893a5051a41b487c80910ab61c3ca1b82170262017409381fb00fa0f5c571811f025a374c4d984a1014d04c613392ce825b066c57b8839117e0ca428a92cf00b9047e08f819b15ee0ca41a8411f9a2e3f7c52e411ba89a4114245929909a24fbc2aa411589164a6426893ef01a10436893824681f302ac14940ef988a06040be8e5c81d70b143fd403fa19e481c83e803f01ad039e170894681c7217c6eb40d381f205bc99c40cf8a8e225436f868c816f159419284ff039d028e2d89577074e050a03dd0450db6090a033c10d07e10196031806714c9018e4dc803517f202ac04092f900f62faa02fc03517f201e49978be0806b019403c8be1006a2fec30e91d328e22fdc02f8b1c806b01e45f0807b17d650dc5db89b90a32028c5d2807917c22fdc01a8b1d0d461bc4032806302e604b430a8bc68147058c032ca6500ca065c5f5406580f22f84409806517f501ee0ce89b880f326e40ce806714ca12b413d89b880cf06444dc406597ee019c0328bb71372146408f40678a6a14cc5e38be1103a2f545fa894d1372183c157406580ca14cca1b8be080cb2fdc34281750de25424a1b84e707022f844a78bc7237e1f9441b88330eee1eb43f8903d0e2e35442448b1d069a02dca5f8ba5085208d430d8bf508c20e6407381e11cd618d415d406397f61a8c19d86851372058c5d28063130a1b3a031c51717a9017e19d868506a62e9411589b925c22f5201cc05f03ae245a005c13b0071000e003863f0c8a192c01680a3001617c40b1813100aa3474a47806300ca0384478820d105e05547bb83cb0a8212d44ed800310fe2a9c42d84790aa22bec1ff8f7880cb028c016864b0c8a002c0b185f1026218fc02a8d1d291e3cec031c3671dce3d347a986b725a501568b580eb0932033a005c16300c611f402a84730c16154423c863f0c9618cc0408183289a083c1c583fb212a002c63a406382c601540168711264201948b582d91501015603180670dfa0152033c163058a466c016909504da434438680d300cb523c029405580aa020441880a3048e276c2918cd480c70b1404081c5092243a4107863f0a02008a016c2c50102134c016807900c601941f694410aea0744077822925350196071802d08160b1403c909500c6028c2ef809500ce17c417980fb03a201941af818b0236072c95488251565019e9b3830c805b018c16280e302c6019c01682f3035e343411193e2805b038c0b18067014601e4031907d00d242541af8695058a020404f800b054201ec10f8d0d0059019e03c83ed058a425403180a30d2a0d7c83e81cf00d2089c1088067035d038e03c9095014618cc32283cd01c60d3c0c5811b07f5038e03c863f0c9618cc162909500c6052407180e90422))) (q (q (ReplayFast.packedGroup 6 0x16c02c826880b70d045bc838f136900a6020802700aa000400f8c3f0052016c055899b00b22eec15889ef049e0a8c4c5897d05660c2468e405b800201745e080410002009c02e802d187e08b402d80690d4601ac2099589162901ae01386f1008200a4000802d187e33d4282822d00b60174188806906822f1c0d2837f012e2f241ac86b3094a3ea2034c001179501760008027005a010461f802919ea1414116805b068214ac30a845f21aa067441b831b136607cc3d487ad19b20774431931d09b6286c1ca84d124ce4862014cc3f008200b4013800100520cbc116805b80b606744d8405b854601160ce897c8053015461f8041004e0d0401683110bf6000400f80ab13360cc402c82c1177627f415889ef01ca141c06f861508be0f8c4c587a90f5a0ad421d863d0c4210fc1598231016a0e5450d82a10d320bec014404180ba26b4015c19d0059009e016819d004e2702014c57f0b0a16eca404027804e000400f870924be33949978305136a052c96489b0804f007c384932f05d90006041801f00021b8c36f86e5004e022c1f7802909e2187c3a8815109f60fcc0ab84c523ca116c14c80448053187c041800107de009c37285dd003e276c36f808b06b600a40cb89108003020c01383ef0002217c95180fb010201bc01586db0c3e15942678003235e49ca015c5fb0dd100060158001003e020c013808b0a3e01ac4ed91eb253622640208ec70a962df429682e88083000400f91fb09e2009c96285f105ea016c33c861f04e900ae000806b003e266c65082cc8003007c013802b00d2000403588ba80030fbc30f85fb0106009c045851f0102000c37493e90c8a4a7c0208001243e0d7c0cd87a0808315943fc82c9008223ba034c01f010600ac035899b059a01a40a589db004e258c1f784fd264209cc540844b011a487c084867905f2086c16c8083004e258c9f489b50ff24a7c29481ed142a0762034c02712c646a4034948e8057007c06789da80533f9c2a08fec804f020c01386e5003e276c03582690102022c014824301461ad40ce831b093d00a61f7847500d6020c1348027065e1b7c0b1801f13b6022c11b8359033a3fb44c5897d138215041fe8fe723f60af2013c01f13b60674003806b010609a4040808b07de1b6c30f831b039e026401394c12aee090c051847106ed009e0b1806b04d2009c0158029035206c497782f88057058c015814281330fbc04186db0116187c03582690636020428f94ab0132050c24f80c104ee036a04cd1ed240a1914556408b8112007c03588bb01160cac138408b803e03fc27889db0c524fa438490d104de22548e8876108e20ec2041c08301160fbc2fd861f0a06124c2b240838116020c822806b07de007c13490430332276ca2680ed0cee17ec30f84750b62073c27881ad0a8e11c43228117281e4e5411b8cd681170fbc2fd861f039e513410740838e122d72035c06b00a901ee1f980d880d70b3c055806b13160164044816300f627441608aff0d5222b440e8a1e80f70164513406b859e0fbc90f801f02c60cc404480ab13b60164035807b136a052c2788a270a4e3f32033c48906aa1de42e5405981060bfc00f82cf00b2276c27080668107015402c870925fe0b3c05589b480cf007c38492ff061254a202cc05900bb058c02a4059805a0b3c02a80ab00b201746858cc91359017602c86a3005a0bfc16780550156007c61f805d138e270c2e98cd91022271481494b5162217ec121405d859e02ac02e4059859e022c02ac01f017100b64ed801f8e1600b400f870f0a3a156c02c9513017e51340928067002202cc076805517622ecc285896313c20bfc14f4055816617ec07680f712c60cc402a80830132100c741817d02da3faa04ccdcb02fa0c7c70e40839cea05f418f8fdc80fb00445d94067817e1c3c28e80ed13361c3c28e80ed01ee06445264059817e1c3c28e80ed00b2266c07b813480b31c3c03e851d017e016428e870f0c121b9c33890430dda0cb40338083135a27bc0618095802226d2041c70f0a3a1824376832d00ce03dc0c88a8280cf17244d680f7032229ba02cc6090dda0cb407680fd134227e4428885513fa020c4d6401f8e1e1474076802d00fa270407b80fd0d26007c30486ed065a497c5c48a8701aa305c91e8c6c803f147438789c100fa03f407b80ed017e2e245778c65003e019c60b401f80fa147438789c101ee02fc63280fd00221474387802d138203dc05f811d1766147438780f7150e051c62384850a3a1c3c07b8a8701da01f404a801f18d231b426f8058812b2bbc5a081db0ede48c200fc23b0c4e2efc303801e805b1c3c016851d01da022e05589c0805b058c387802d0c2e18540e380ab0a3a1bac4cd81a313160a040cc86e10b6227bc2e489e6805b1c3c016808b068201f404a85fb01561c3c92f851d0dd62de44f0833113fa286c87282c10bde157c1f085df246a283c16b87870456143c3f4898b080a0a7204ac0ab0135022e0e381a280fb1c3c8c840618a76004413d405d8b9226ca023d31724f607bc3f5403f854e410a016c51d01d90046008805d0116409c2ef819902c600b437f9437091600fc047818b107a091c61a84d707ae4e940de823701560c2407c89b31d563e042508f86807f11f423f90270bbe179c2ec944d208a122c08d84ef01d2) (ReplayFast.packedGroup 6 0x652f800100fa2974008807b008a29a453086dd104e1f643dd85130bf21a1436186a709be12147cb8bb50cda020402d82d12b22295a02dc0a91b650006000807d14ba004453480450d0a01ec04c8aa3152e144c7cb805b1571000603d807d14ba0f8c00880450be629a400085130dba1f5c177837f105216942d387a9154a18f4204861b08ba19342ff8a2f013a258a000c07d14ba004403d804514d22a5434283f712c6000418e8f9710522a7c3f891d1116e299a03ec011008a11cc088407b808a29a403d8a5b0bfa55cc23c94372562041452e80072abe2aac35384792a7e195430d85a5157a200c3f8881906ba1ae203dc07b020a17f452d407b80f6297403f8821205201f203fc07b000248ea03dca5d0bfa11e4a1b92b108ca4a5406e40538022014a032c09103c900ee03281b700f600ec530407b8c2a2d2c9488517023217d454c83e9012e00b201dc19d007501960db8a610a4e14bc01dc03b10661c5c3ba9547005a10b4544403b93b652d4858807b1472297411d8621084a297c52e8a6714b60fbc4a784730fae00ec032407ba162183c1d78a3914ba019411d85f908a501e60558014807b00f400340678bfe18fc06140638bfe01ec0114015802a027a02cc61701b605cc41086590d9d00564d689bd00b21a8c1a080670d0a018c00a89b10c2a471c2f98489135d016602c89db2a0a2704033806323064b344da8963136214c49f491d1076a43844dd406b88e62002033c01500c608c42b94063937a01644ed80630e1a4744033898b002a26b4003808b23da0044823824d2ae626c407989ae80cf01644ed8095131626b449b807880c727044d6898b148e26f202cc05900c626f202cc53b01720054033805880c714ec00a89ad0182029c04589c10d46018c05c806b1316185cacd89b280d717fc11885a9019e200422980bc80c7029c1ac835b0462035c2d480cf036a075403585a52a92018a02cc53b135a262c19e822b136644e40e14015802a00a438689db00b2187406f8088802b25f403f8029135a038c06a8015018e568c4d840e38146030203fc96301c626244e980b9002226d429980a300fe3eca071c963017200a44d689d30d3620cc06a90df012901fe4d6802900b2276c06a8963002226d4299878280b3028c29d80c10a760cec05189ad01be262c02c89bd00fe0aac89e899a8113276c05c89ad13160cf4051808923a6038c4da40df81be0d5405c40df8172532c04480de81c73ecc29289b081bf276c4da80a3137a26c4270852509e23f3203fc98b067a25ec04f8059137a17d4155938d0d0a01fc15f824a81bb46fc2cb40db84560d2430b8312819311cc43a855712a2032206cc02500a5015606d831f00aa036206dc02501b3058c05c40d78c4217fc11888010bc60a7206ac113014d033e9a9802880fb42c403e40cd8e1a1c02065c17502b2481c68b40c381461a32000c001024d030600082008033000400c40bf800251a205dc0011a0902d600084e28167000469340b1800205da056c0012aa1029e00087108147000419b409f800226fa04dc0010a45026600085ac812f186c0d5409381ba44b2045c00106690146000805081074904049933c80d700044ed89bf0a1a26ba034c05d0582121434b80690d4e01ac2e385cf04d501ae361865f0632170c831406980d2276c02e806b0e1a47441608bfd0ac21ab46a789bc80d7017416084850d2e3014355866b02b605e2034c05d00d24a1441387bb071a26f2034c05d250a1dc4413405d80ba2de431d899b04d2064c525405d800201a45bc8b7116e62dec02e8b7d0e1a09a4525806b206e0a44336805b16d901ae5b7806916e614c45b7805d16fa1c340348b7300d656443578b770d824382035cb7900ba2df43868b7100d245d45b9406984d222ec134805d16fa017e358870d0e0501765b88b6b00022dec02e8269149600445ba904113350176378800116f22df45b9805d16f61a8c1348a4b0a661bdc41987172a8e266a02ec34b04d2292a02dc6dd104e1eec28982090fae18ac2d2837d13d6017a022c00114d500f60008338805b000456e802d12fa145c568402d800200f456f804515aa2b7402d802d00ba1704307861515b22b3c23986d3104240a440e8ad321be5304514405d800200f456f805d15a61aac02d8add00d22b341f484cb02e62b2a034c00100ba2b4c016805b007a2b7c56e80691f2e2b3a016c001005a2b72034c00115ba1aac0228ad508e653045688a290dba14cc8e6405d808a004456a405b807a2b7c5618617068a000401e8adf008a2b5456e801115a62b44355886112f901660228ad500ab1c34003403d807a011456a80418e1a434418f8006807b011456a870d005100b63428ada80573c9c7a382491c0500a600081e8804f0d947a6401d803a0a6a00fcaf506c62baa000c041004e0d04016805502ea007c0148059059e000402d86a30d1251ac01589b50a4e12143d881bb04ba20d418183010f761f1c27a905d2a2a531c1df84a7007a199416181230e9a067c878405b805626f2000c02d000206744fe4001805a007c0148001033a052a000c0590056000495a805b13010006000802d004e141428f85ab1761016e0208027068200b4000852b21aa52744194001805a00040ce89e680b3015405580290082009c02d80550156266c02c89fc80b7)) (q (ReplayFast.packedGroup 6 0x13f408285f912960264003828f00024d0c03240078caa332c2c883a700120712002c1630029000e30e80030e1a0334409804123a219e4123894b12a24b14003800b274a1fe49f4800d03ea55fc17a824d014646240024007800601044098020800b0acca0a4003800e187400d877921a20154001910b221217642f383e9000a003c4b989da801f003c0cc80a30002172c87b8012801f276c2a3864b001d004e00b8012801f003407394f30145001600d861d000644242f385d9001e276c0038101026600742a340038c3a006c38380550cf24344007800302024ce4099814f013604a40068019003e0bd2001c61d0036434438380550cee1de400789db000e026c006801500ce04a40118025000606a40618d53000a105c23b814307661bea001c61d0e0e015400690d100ce008c012812909fe119c2b382510005009633c92f310d20be2011c61d08de04a427f870700aa19b486887790e96096c129825708ce08cc6ae80270286063ca9083852662502c03885bf0ca1007e12b874a803718744ed801b016200a200ec4490726073a00dd44d0036003c4ed80070c3a33542a386fd0c7e11bc00e8353033200341638081038214041e68063035202cc142401d99aa151c31f8001003a09cc53a80bb016a144402b80148037231c007c0070c3a474c228818b001e01bc00d801e801f18748e9800708a2062c24591d913b6003c011850301622662011c4ff07d20fbc8ab8546801f003c0038451020218748e9818b09164764097807700460fd41f7804720ad008e0038451020218748e9818b025e01d402a90e30086122c9038503087e007c3a58106801f18748e9800708a2062c871810113b618e432280b70a8d001e278848b0d62001c0de801e800f009427886b10c3a474c0158449001e122c8fd89db079a008c9d285f90bfe077c0d08307000e00ba007c4f10916003c04d8502801f0c7c00784f08057187427891d3064a276c014c19d0029009630e90e309e1008601080148033009400c9339029e0a32013c0550d6200543578001230e4fa4039801705ca032a00fc0550019006e0408048802f06040bd817f1c89004e1728d16801f122c0de800c800b0004002957d011e0e0407d839e801b022c03c8001001a12a41c0948e801b0c2400a808b001a001c2a5400d80f203ecabe87a70116523c000c00114b202e401a8a68800302e4000800f005a29b40298a610d5617fc006805112c50036022805902e628e430a82310019003e009800f14d9004e52f82450622028c53480450026276c00d868f0a124a1441387bb0fb251ac00f801718c1007e33482bf0cc6042a00dca4b008a40ec410905525ee005e19d80d880270914188800f12a600a2007c04514d21dd4410905500d900362298a5c800f03e4003805505d2001c25980bf00ba0bfc5d4806901e2017c0cb88fc800f12cc05f814528ee001c35182ff01f20ba400685c10c2a183c84f892b16ee208440e902921be03c2006c0bf055e0a4a003c0f928ee12cc05f82e9068e001c495800d0a6a4354acb8bee800f001c1058292801b2de405f801101e242c4419871714220a4a005c02500820d5a003c01101e251dc07c82e9000e14cc4ac835f06863fb405780c9011a253a003c2e9000e002c035803c8017004407885330c5a0fbc05f8145015e140ca268473049a253c21f867f0cee124c9a080c5178a312c01980830a420b7c1a390c11771001e1f78011010e229c01e80af0a0651342fc86710b624cca002c0051cce05f47d940058302298a001c00b000a00340038365003e0054a2d8003212a262c7a58d1f068a54144ed895f0a92009a006c00506ca0674003800d130d0016002819d1c06337c003800d815e276a002c00500170c2400f40059e8e0b3c00f80e11c06001c0028ef3001600340158f27001e0b7475b801705520eaa007d25905f2054c1db808100723ed41df83c527b23eac9a08fa8801b086c00692c50c8a00ea006c21b1f5a0f1c9628fae801704f402580071c06038404082cf001a0b9c16d800b1d6e083415681ff07563ed479987430b261cc40e280a50c8a0fdc827837327350036701802b1e4e081400740059c06007c009800d0056006c00292671d6d001607082cf02820014007401b80360b1400a401b876e053c04082f924b200e47da80d3006d003600f801301020b6c006801b00170b9c75b81411c0603840058245001d004e0a7820d0025006e10d83b724b2006a01dcfb5006f0f2c7d74013a5ea3ed2005c2e71d6e050470180e1001e0aac005400d809e01347d58f3307a6069c99d85990bad002e07082cf05ce3adc0058ef30282086c701803701022174426884f0e4a1d943a1872f021e03d4006801301420fdc9628faf056e08749de8fb51f56079c799908d034e4cec70b857b0af9003e01b82cf01261c8c452800f0ec63adc0df82e71e4d00063868000806b00043868035015a2a7a01ac04512c600d452e861500221a8c000805b007617142fa85f30bda161c016807b09122ec42e5833b10c100d600880010c3e0fbc2168963015e5134a30820f25fa17ac2fc8045271a00ec41487e914be296c617803480f71a8c03d88330e2e551c41d871d106e1eb401d8a95152e28fc2058345149e0214abd407ba16252d4520405b94ba1a14386909f104240a4081805303f9) (q (ReplayFast.packedGroup 2 0x2400080130016523c0ba800323c9002e00490ce800f00240088007129e002c03791af001a16c431c8077006209341d881ef022e19dc0579042801b001c4a7808d015e513401f400b800e093423980af208a4cfc2ab400788e603440048473000e156a004c0610009001e4a7801112a246bc239824d011a) (ReplayFast.packedGroup 1 0x6000410540038002001405c40018022002400380010c162e3406840018016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29971 : (runProg 6 (evenMask 217) (s29971,get4 s29971 0) p29971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h106 h109 h111 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u80 := (R u16 Z758 16)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s29971 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R (R Z7816 u64 64) u111 111),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R (R Z4867 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,(R (R Z5502 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u117 Z2784 117),(R Z6838 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4087,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1151,Z4997,Z1151,Z1151⟩,⟨Z2078,Z5724,Z2078,Z2078⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7031 u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4368 u27 27) u91 91),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u32 Z1412 32),Z5177,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u109 (R u77 Z2339 77) 109),(R Z6130 u30 30),(R u109 (R u77 Z2339 77) 109),(R u109 (R u77 Z2339 77) 109)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7262 u111 111),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u16 Z715 16),(R (R Z4758 u78 78) u106 106),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1734,Z5331,Z1734,Z1734⟩,⟨Z2609,(R Z6598 u64 64),Z2609,Z2609⟩,⟨Z3589,Z7697,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R (R Z7852 u64 64) u111 111),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z4896 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,(R Z5542 u106 106),Z1968,Z1968⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6858,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z250,Z4166,Z250,Z250⟩,⟨Z1178,Z5022,Z1178,Z1178⟩,⟨Z2154,(R (R Z5771 u106 106) u124 124),Z2154,Z2154⟩,⟨Z2999,Z7109,Z2999,Z2999⟩⟩,⟨⟨Z493,Z4520,Z493,Z493⟩,⟨(R u77 Z1481 77),(R (R (R Z5219 u27 27) u91 91) u124 124),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2388,Z6214,Z2388,Z2388⟩,⟨Z3351,Z7514,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4789 u78 78) u106 106),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1797,(R (R Z5422 u27 27) u91 91),Z1797,Z1797⟩,⟨Z2663,Z6666,Z2663,Z2663⟩,⟨Z3645,(R Z7727 u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3978 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z4928,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2001,Z5658,Z2001,Z2001⟩,⟨(R u120 Z2900 120),Z6904,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z317,(R (R Z4254 u27 27) u91 91),Z317,Z317⟩,⟨(R u57 Z1242 57),(R Z5055 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,Z5838,Z2217,Z2217⟩,⟨(R Z3078 u64 64),(R (R Z7134 u30 30) u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4615,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u32 Z1557 32),Z5257,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u16 Z2461 16),Z6426,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3415,Z7639,Z3415,Z3415⟩⟩,⟨⟨Z887,(R (R (R Z4812 u27 27) u78 78) u91 91),Z887,Z887⟩,⟨(R u4 Z1831 4),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6724,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3715,(R (R Z7753 u30 30) u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4030 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1116,(R (R Z4957 u27 27) u91 91),Z1116,Z1116⟩,⟨Z2034,Z5691,Z2034,Z2034⟩,⟨(R u57 Z2921 57),(R Z6982 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1325,(R Z5105 u106 106),Z1325,Z1325⟩,⟨Z2248,Z6002,Z2248,Z2248⟩,⟨Z3202,(R (R Z7171 u64 64) u111 111),Z3202,Z3202⟩⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z4735 u78 78),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨(R u32 Z1611 32),(R Z5300 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6506,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,(R Z7666 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z917,(R (R Z4846 u78 78) u124 124),Z917,Z917⟩,⟨Z1871,(R (R Z5475 u27 27) u91 91),Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R Z6763 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3763,(R Z7784 u111 111),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3837,(R (R Z7831 u64 64) u111 111),(R u1 Z10 1)⟩,⟨(R u4 Z986 4),(R (R Z4873 u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1949,Z5521,Z1949,Z1949⟩,⟨(R u117 Z2788 117),(R Z6843 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4097,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1158,(R Z5002 u106 106),Z1158,Z1158⟩,⟨(R u57 Z2093 57),Z5745,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2949 57),(R Z7043 u30 30),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4396,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5196,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2360,Z6146,Z2360,Z2360⟩,⟨(R u120 Z3292 120),(R Z7280 u111 111),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u77 Z742 77),(R Z4767 u78 78),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1750,Z5362,Z1750,Z1750⟩,⟨Z2623,Z6614,Z2623,Z2623⟩,⟨Z3595,(R Z7702 u111 111),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R (R Z4906 u27 27) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1973,(R Z5556 u124 124),Z1973,Z1973⟩,⟨(R u117 Z2846 117),(R Z6866 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z270,(R Z4178 u124 124),Z270,Z270⟩,⟨Z1182,Z5027,Z1182,Z1182⟩,⟨Z2161,(R (R Z5786 u106 106) u124 124),Z2161,Z2161⟩,⟨(R u57 Z3010 57),(R Z7118 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z518 u27 27),Z4551,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1531,Z5224,Z1531,Z1531⟩,⟨Z2408,Z6358,Z2408,Z2408⟩,⟨Z3357,(R (R Z7530 u30 30) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4796 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1805,Z1805⟩,⟨Z2670,(R Z6678 u111 111),Z2670,Z2670⟩,⟨Z3675,(R Z7733 u30 30),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R Z4934 u124 124),Z1088,Z1088⟩,⟨Z2007,(R Z5663 u106 106),Z2007,Z2007⟩,⟨(R u120 Z2904 120),Z6911,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z328,Z4286,Z328,Z328⟩,⟨(R u121 Z1271 121),(R (R Z5073 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,(R Z5851 u124 124),Z2225,Z2225⟩,⟨Z3158,Z7141,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4654,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1568,Z5266,Z1568,Z1568⟩,⟨(R u16 Z2472 16),Z6450,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3424,(R Z7644 u30 30),Z3424,Z3424⟩⟩,⟨⟨Z892,(R Z4817 u78 78),Z892,Z892⟩,⟨(R u4 Z1837 4),(R (R Z5459 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),(R Z6728 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3721,(R (R Z7758 u30 30) u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4039 u78 78) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1121,(R (R (R Z4963 u27 27) u91 91) u124 124),Z1121,Z1121⟩,⟨(R Z2056 u56 56),Z5701,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2928 57),(R (R Z7000 u30 30) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4344 u27 27) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,Z5131,Z1329,Z1329⟩,⟨Z2264,(R Z6018 u111 111),Z2264,Z2264⟩,⟨(R Z3206 u125 125),(R Z7235 u111 111),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R Z4740 u78 78),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5311 u124 124),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6518,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R Z7682 u111 111),Z3505,Z3505⟩⟩,⟨⟨(R Z941 u27 27),(R Z4850 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5480 u27 27) u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6808 u30 30),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3780,(R Z7791 u111 111),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R Z7836 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z4884 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1954,Z5526,Z1954,Z1954⟩,⟨(R u53 Z2818 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4113,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1165,(R Z5009 u124 124),Z1165,Z1165⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5754 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2953 57),(R Z7052 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z462,(R Z4411 u124 124),Z462,Z462⟩,⟨Z1447,(R (R Z5208 u27 27) u91 91),Z1447,Z1447⟩,⟨Z2364,Z6162,Z2364,Z2364⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7290 u111 111),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z4775 u78 78),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R Z1763 u106 106),Z5397,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,Z6630,Z2647,Z2647⟩,⟨Z3615,(R Z7709 u111 111),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z4914,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1982,(R Z5569 u124 124),Z1982,Z1982⟩,⟨(R u120 Z2891 120),(R Z6877 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z279 u78 78),Z4212,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1205 u56 56),Z5041,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2194,(R Z5799 u124 124),Z2194,Z2194⟩,⟨(R u121 Z3037 121),Z7124,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z541,(R (R Z4577 u106 106) u124 124),Z541,Z541⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5232 u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2419,Z6382,Z2419,Z2419⟩,⟨Z3376,(R Z7578 u30 30),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1815,Z1815⟩,⟨Z2681,Z6694,Z2681,Z2681⟩,⟨Z3690,(R Z7737 u30 30),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4009 u78 78) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,Z4943,Z1103,Z1103⟩,⟨Z2022,(R Z5670 u106 106),Z2022,Z2022⟩,⟨(R u120 Z2908 120),(R Z6916 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z333,(R Z4302 u124 124),Z333,Z333⟩,⟨Z1291,(R (R (R Z5092 u27 27) u91 91) u106 106),Z1291,Z1291⟩,⟨(R Z2237 u111 111),Z5958,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7148,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4670,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1594,(R Z5275 u106 106),Z1594,Z1594⟩,⟨Z2494,Z6470,Z2494,Z2494⟩,⟨Z3456,(R (R Z7649 u30 30) u111 111),Z3456,Z3456⟩⟩,⟨⟨Z901,(R (R Z4823 u78 78) u124 124),Z901,Z901⟩,⟨(R u68 Z1853 68),(R (R (R Z5464 u27 27) u91 91) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),(R Z6738 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3750,(R (R Z7763 u30 30) u111 111),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4056,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1126,Z4970,Z1126,Z1126⟩,⟨(R u120 Z2062 120),(R Z5708 u106 106),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2933 121),(R Z7006 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4358 u27 27) u91 91) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1335,Z5141,Z1335,Z1335⟩,⟨(R (R Z2289 u106 106) u124 124),Z6054,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3211,(R Z7247 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z670,(R Z4745 u78 78),Z670,Z670⟩,⟨(R u65 Z1692 65),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R Z6538 u30 30),Z2582,Z2582⟩,⟨Z3530,(R Z7688 u30 30),Z3530,Z3530⟩⟩,⟨⟨(R Z964 u91 91),(R Z4857 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1913 117),(R (R Z5492 u27 27) u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),Z6823,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3789,(R Z7805 u111 111),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R Z7843 u111 111),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R Z4889 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,(R Z5532 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2822 53),(R Z6853 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z237,Z4142,Z237,Z237⟩,⟨Z1174,(R Z5016 u106 106),Z1174,Z1174⟩,⟨Z2145,(R Z5759 u106 106),Z2145,Z2145⟩,⟨(R u121 Z2977 121),(R Z7097 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4501 u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1472 u13 13) u30 30),(R (R Z5213 u27 27) u91 91),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨Z2368,(R Z6194 u30 30),Z2368,Z2368⟩,⟨Z3333,Z7503,Z3333,Z3333⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R Z4782 u78 78),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1782,Z5407,Z1782,Z1782⟩,⟨Z2659,(R Z6650 u64 64),Z2659,Z2659⟩,⟨Z3633,Z7719,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4922 u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1995,Z5579,Z1995,Z1995⟩,⟨(R u120 Z2896 120),Z6884,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z302,Z4234,Z302,Z302⟩,⟨(R u120 Z1221 120),Z5046,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2207,Z5809,Z2207,Z2207⟩,⟨(R Z3073 u64 64),(R Z7129 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z546,Z4600,Z546,Z546⟩,⟨(R (R Z1552 u78 78) u96 96),Z5249,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2424 u45 45),Z6406,(R Z2424 u45 45),(R Z2424 u45 45)⟩,⟨Z3385,Z7601,Z3385,Z3385⟩⟩,⟨⟨Z877,(R (R (R Z4807 u27 27) u78 78) u91 91),Z877,Z877⟩,⟨(R u4 Z1822 4),(R (R Z5449 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2699 120),(R Z6710 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3707,(R Z7746 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4016 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1108,(R (R Z4952 u27 27) u91 91),Z1108,Z1108⟩,⟨(R Z2028 u111 111),Z5679,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2914 57),Z6973,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4324 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1313 u30 30),(R (R Z5097 u27 27) u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2241 u111 111),Z5986,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3197,(R Z7160 u111 111),Z3197,Z3197⟩⟩,⟨⟨(R Z595 u80 80),(R Z4698 u124 124),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5283,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2503 u80 80) u111 111),(R Z6493 u30 30),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,⟨Z3471,Z7656,Z3471,Z3471⟩⟩,⟨⟨Z913,(R Z4840 u78 78),Z913,Z913⟩,⟨(R u68 Z1860 68),(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z6747 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3757,Z7771,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4080,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,Z4991,Z1134,Z1134⟩,⟨(R u120 Z2070 120),Z5718,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2938 121),(R Z7021 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4364 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,Z5163,Z1339,Z1339⟩,⟨(R Z2293 u124 124),Z6078,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3235 u64 64),(R (R Z7254 u30 30) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4750 u78 78),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u65 Z1703 65),(R (R (R Z5324 u27 27) u91 91) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2604,(R (R Z6566 u30 30) u64 64),Z2604,Z2604⟩,⟨Z3550,(R Z7693 u30 30),Z3550,Z3550⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4862 u78 78) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,(R (R Z5497 u27 27) u91 91),Z1931,Z1931⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6829 u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3801,(R Z7809 u111 111),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,Z7819,(R u1 Z5 1)⟩,⟨(R u4 Z980 4),(R Z4869 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,(R (R (R Z5506 u27 27) u91 91) u124 124),Z1942,Z1942⟩,⟨(R u117 Z2785 117),(R Z6839 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z188 1),Z4088,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1153,(R Z4999 u124 124),Z1153,Z1153⟩,⟨Z2083,(R Z5735 u124 124),Z2083,Z2083⟩,⟨Z2946,(R Z7033 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),Z4380,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1413 32),(R Z5184 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6134,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7264 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z723,(R Z4759 u78 78),Z723,Z723⟩,⟨Z1735,Z5339,Z1735,Z1735⟩,⟨Z2610,Z6602,Z2610,Z2610⟩,⟨Z3591,Z7699,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z4897 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,(R (R Z5548 u106 106) u124 124),Z1970,Z1970⟩,⟨(R u117 Z2843 117),Z6859,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z251,Z4167,Z251,Z251⟩,⟨Z1179,Z5023,Z1179,Z1179⟩,⟨Z2157,(R Z5778 u106 106),Z2157,Z2157⟩,⟨(R u57 Z3000 57),Z7114,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4528,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u77 Z1485 77),(R (R Z5220 u27 27) u91 91),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6222 u111 111),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3352,Z7518,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R Z4792 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1799,(R (R Z5424 u27 27) u91 91),Z1799,Z1799⟩,⟨Z2665,(R Z6670 u64 64),Z2665,Z2665⟩,⟨Z3647,(R Z7729 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,Z4930,Z1070,Z1070⟩,⟨Z2002,(R Z5660 u124 124),Z2002,Z2002⟩,⟨(R u120 Z2901 120),(R Z6907 u30 30),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z322,Z4258,Z322,Z322⟩,⟨(R u57 Z1254 57),(R (R Z5058 u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2219,Z5842,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7135 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4649,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1561 32),(R Z5258 u106 106),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u16 Z2463 16),Z6430,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3417,(R Z7640 u111 111),Z3417,Z3417⟩⟩,⟨⟨Z888,(R Z4814 u78 78),Z888,Z888⟩,⟨(R u4 Z1833 4),(R (R Z5455 u27 27) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),Z6725,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3716,(R Z7754 u30 30),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4031 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1117,(R (R Z4959 u27 27) u91 91),Z1117,Z1117⟩,⟨Z2052,Z5692,Z2052,Z2052⟩,⟨(R u57 Z2922 57),Z6988,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R Z4332 u27 27) u91 91) u106 106),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1326,Z5108,Z1326,Z1326⟩,⟨Z2254,Z6006,Z2254,Z2254⟩,⟨Z3203,(R Z7212 u111 111),Z3203,Z3203⟩⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R (R (R Z4736 u27 27) u78 78) u91 91),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5302,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6510,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,(R Z7672 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z930,(R Z4847 u78 78),Z930,Z930⟩,⟨(R u53 Z1874 53),(R (R Z5476 u27 27) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),Z6795,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3775,Z7787,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3840,Z7833,(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R Z4874 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1950,(R Z5522 u106 106),Z1950,Z1950⟩,⟨(R u117 Z2789 117),(R Z6844 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4109 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1160,Z5003,Z1160,Z1160⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5746,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2950 57),Z7048,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z440,Z4398,Z440,Z440⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5198 u106 106),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2361,Z6150,Z2361,Z2361⟩,⟨Z3293,(R Z7284 u111 111),Z3293,Z3293⟩⟩,⟨⟨(R u77 Z743 77),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R Z1760 u106 106),(R Z5376 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2634,(R Z6618 u111 111),Z2634,Z2634⟩,⟨Z3596,(R Z7704 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z4910,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,Z5557,Z1974,Z1974⟩,⟨(R u117 Z2847 117),(R Z6871 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4182,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1184 32),Z5028,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2162,(R (R Z5787 u106 106) u124 124),Z2162,Z2162⟩,⟨(R u57 Z3011 57),Z7119,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z526,(R Z4554 u106 106),Z526,Z526⟩,⟨Z1533,(R Z5225 u106 106),Z1533,Z1533⟩,⟨Z2409,(R Z6362 u30 30),Z2409,Z2409⟩,⟨Z3359,(R Z7558 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),(R Z4798 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,(R (R Z5429 u27 27) u91 91),Z1808,Z1808⟩,⟨Z2674,Z6682,Z2674,Z2674⟩,⟨Z3677,(R Z7734 u30 30),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z3992 u27 27) u78 78) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1098 u30 30),(R (R Z4937 u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2010,(R Z5665 u106 106),Z2010,Z2010⟩,⟨(R u120 Z2905 120),Z6912,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z329,Z4288,Z329,Z329⟩,⟨(R u121 Z1279 121),(R (R Z5088 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z5856,Z2230,Z2230⟩,⟨(R Z3179 u64 64),(R Z7142 u111 111),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4656,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1569,Z5267,Z1569,Z1569⟩,⟨(R Z2475 u64 64),(R Z6454 u30 30),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3425,(R Z7646 u30 30),Z3425,Z3425⟩⟩,⟨⟨Z895,(R Z4819 u78 78),Z895,Z895⟩,⟨(R u4 Z1838 4),(R (R (R Z5461 u27 27) u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),(R Z6730 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3722,(R Z7759 u30 30),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4046 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1123,(R (R Z4964 u27 27) u91 91),Z1123,Z1123⟩,⟨Z2058,(R Z5705 u124 124),Z2058,Z2058⟩,⟨(R u57 Z2929 57),Z7002,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4346 u27 27) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R Z5135 u124 124),Z1330,Z1330⟩,⟨Z2267,Z6022,Z2267,Z2267⟩,⟨(R Z3207 u125 125),(R Z7237 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4741 u78 78) u106 106),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1659,(R (R Z5313 u27 27) u91 91),Z1659,Z1659⟩,⟨Z2560,Z6526,Z2560,Z2560⟩,⟨Z3521,(R Z7684 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z944,(R Z4852 u78 78),Z944,Z944⟩,⟨(R u117 Z1907 117),(R (R Z5488 u27 27) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,Z6814,Z2753,Z2753⟩,⟨Z3782,(R Z7793 u64 64),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R Z7837 u111 111),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z4886 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1957,(R Z5529 u124 124),Z1957,Z1957⟩,⟨(R u53 Z2819 53),Z6848,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z4126,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1167,Z5010,Z1167,Z1167⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5755 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2954 57),Z7084,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z466,Z4414,Z466,Z466⟩,⟨(R Z1469 u30 30),(R (R Z5210 u27 27) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2365,(R Z6166 u64 64),Z2365,Z2365⟩,⟨Z3317,(R (R Z7291 u64 64) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z762 16),(R Z4778 u78 78),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R Z1764 u106 106),Z5398,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2648,Z6634,Z2648,Z2648⟩,⟨Z3619,(R Z7711 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z4915,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1984,Z5570,Z1984,Z1984⟩,⟨(R u120 Z2893 120),(R Z6878 u111 111),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4229,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u120 Z1212 120),Z5042,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2195,(R Z5804 u124 124),Z2195,Z2195⟩,⟨(R u121 Z3039 121),(R Z7125 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4580 u106 106) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1548 u96 96),Z5234,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2420,Z6394,Z2420,Z2420⟩,⟨Z3378,(R Z7588 u30 30),Z3378,Z3378⟩⟩,⟨⟨Z859,(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),Z859,Z859⟩,⟨Z1816,(R (R Z5445 u27 27) u91 91),Z1816,Z1816⟩,⟨(R Z2689 u56 56),(R Z6697 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3691,(R (R Z7738 u30 30) u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4010 u78 78) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1104,Z4945,Z1104,Z1104⟩,⟨(R Z2024 u111 111),(R Z5671 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u120 Z2909 120),(R Z6961 u30 30),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z334,Z4306,Z334,Z334⟩,⟨Z1302,(R (R Z5093 u27 27) u91 91),Z1302,Z1302⟩,⟨(R Z2238 u111 111),Z5974,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3183 u30 30),(R Z7149 u111 111),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u68 Z586 68),Z4671,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1595,(R Z5276 u106 106),Z1595,Z1595⟩,⟨Z2497,Z6478,Z2497,Z2497⟩,⟨Z3458,(R Z7650 u30 30),Z3458,Z3458⟩⟩,⟨⟨Z905,(R Z4825 u78 78),Z905,Z905⟩,⟨(R u68 Z1854 68),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z6739,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3753,(R (R Z7765 u30 30) u64 64),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4060,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1127,Z4972,Z1127,Z1127⟩,⟨(R u120 Z2064 120),(R Z5710 u106 106),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2934 121),(R Z7008 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z384 u80 80),(R (R (R Z4359 u27 27) u91 91) u124 124),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1336,(R Z5145 u124 124),Z1336,Z1336⟩,⟨(R Z2290 u106 106),(R Z6062 u30 30),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3232 u64 64),(R Z7248 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z677 u13 13) u30 30),(R Z4746 u78 78),(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨(R u65 Z1694 65),(R (R Z5318 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,(R Z6546 u30 30),Z2585,Z2585⟩,⟨Z3531,(R Z7689 u30 30),Z3531,Z3531⟩⟩,⟨⟨Z966,(R Z4858 u78 78),Z966,Z966⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z5493 u27 27) u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2761 53),Z6825,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3794,Z7806,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R Z7845 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R Z4891 u78 78) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1964,Z5536,Z1964,Z1964⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6854,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z243,Z4143,Z243,Z243⟩,⟨Z1175,(R (R Z5018 u106 106) u124 124),Z1175,Z1175⟩,⟨Z2147,(R Z5760 u106 106),Z2147,Z2147⟩,⟨(R u121 Z2979 121),Z7103,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4502 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1473 u13 13),(R (R Z5215 u27 27) u91 91),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u109 Z2376 109),Z6202,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3337,Z7508,Z3337,Z3337⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1787,(R (R Z5419 u27 27) u91 91),Z1787,Z1787⟩,⟨Z2660,Z6654,Z2660,Z2660⟩,⟨Z3637,Z7723,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3886,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),Z4925,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1998,(R Z5585 u124 124),Z1998,Z1998⟩,⟨(R u120 Z2897 120),Z6889,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z303,(R Z4241 u124 124),Z303,Z303⟩,⟨(R u120 Z1224 120),Z5049,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2210,Z5810,Z2210,Z2210⟩,⟨(R Z3074 u64 64),(R Z7131 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4604,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,Z5252,Z1553,Z1553⟩,⟨Z2454,(R Z6410 u30 30),Z2454,Z2454⟩,⟨Z3386,(R Z7633 u30 30),Z3386,Z3386⟩⟩,⟨⟨Z879,(R (R (R Z4808 u27 27) u78 78) u91 91),Z879,Z879⟩,⟨(R u4 Z1825 4),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2704 120),Z6713,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3710,(R (R Z7747 u30 30) u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4026 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1110,(R (R Z4954 u27 27) u91 91),Z1110,Z1110⟩,⟨(R Z2029 u111 111),Z5687,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2916 57),Z6978,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4326 u27 27) u91 91),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1316,(R (R (R Z5099 u27 27) u91 91) u124 124),Z1316,Z1316⟩,⟨Z2242,(R Z5990 u30 30),Z2242,Z2242⟩,⟨Z3198,Z7163,Z3198,Z3198⟩⟩,⟨⟨(R u77 Z637 77),(R Z4721 u124 124),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5284,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z6494 u30 30),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,⟨Z3472,(R Z7657 u111 111),Z3472,Z3472⟩⟩,⟨⟨Z914,(R Z4842 u78 78),Z914,Z914⟩,⟨(R u68 Z1862 68),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R Z6754 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3758,(R Z7773 u111 111),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4083 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R Z4992 u106 106),Z1135,Z1135⟩,⟨(R u120 Z2072 120),Z5719,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2942 121),Z7023,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4365 u27 27) u91 91),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1340,Z5164,Z1340,Z1340⟩,⟨(R (R Z2294 u106 106) u124 124),Z6094,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3237,(R (R Z7256 u30 30) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z712 16),(R Z4751 u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1706,(R (R Z5325 u27 27) u91 91),Z1706,Z1706⟩,⟨Z2605,Z6570,Z2605,Z2605⟩,⟨Z3563,(R (R Z7694 u30 30) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z970,(R (R Z4863 u78 78) u106 106),Z970,Z970⟩,⟨Z1933,(R (R Z5498 u27 27) u91 91),Z1933,Z1933⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6831,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3803,Z7810,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3833,(R Z7822 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z4870 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1945,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1945,Z1945⟩,⟨(R u117 Z2786 117),(R Z6840 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4094,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,Z5000,Z1155,Z1155⟩,⟨(R u57 Z2086 57),(R Z5740 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R (R Z7035 u64 64) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4382 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1418 u27 27),(R (R Z5193 u27 27) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2348,Z6138,Z2348,Z2348⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7269 u111 111),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z724,(R Z4761 u78 78),Z724,Z724⟩,⟨Z1739,(R Z5353 u106 106),Z1739,Z1739⟩,⟨Z2611,Z6606,Z2611,Z2611⟩,⟨Z3593,Z7700,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z4901 u78 78) u124 124),Z1023,Z1023⟩,⟨Z1971,(R Z5550 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2844 117),(R Z6860 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z254,Z4170,Z254,Z254⟩,⟨Z1180,Z5024,Z1180,Z1180⟩,⟨Z2159,(R (R Z5780 u106 106) u124 124),Z2159,Z2159⟩,⟨(R u57 Z3001 57),(R Z7115 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z515,Z4531,Z515,Z515⟩,⟨(R u77 Z1487 77),(R (R Z5221 u27 27) u91 91),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2406,Z6350,Z2406,Z2406⟩,⟨Z3353,(R Z7521 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),(R Z4793 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1802,(R (R Z5425 u27 27) u91 91),Z1802,Z1802⟩,⟨Z2666,Z6674,Z2666,Z2666⟩,⟨Z3651,(R (R Z7731 u64 64) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3987 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z4931,Z1076,Z1076⟩,⟨Z2003,Z5661,Z2003,Z2003⟩,⟨(R u120 Z2902 120),Z6908,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z323,Z4266,Z323,Z323⟩,⟨(R u121 Z1268 121),Z5067,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,(R Z5844 u124 124),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7136 u30 30) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4651,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1562 32),Z5262,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u16 Z2467 16),Z6442,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3418,(R Z7642 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z890,(R Z4815 u78 78),Z890,Z890⟩,⟨(R u4 Z1834 4),(R (R Z5457 u27 27) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),Z6726,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3718,(R (R Z7756 u30 30) u111 111),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4037 u78 78) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1118,(R (R Z4960 u27 27) u91 91),Z1118,Z1118⟩,⟨(R Z2053 u56 56),Z5697,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2926 57),(R Z6992 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4334 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1327,Z5109,Z1327,Z1327⟩,⟨Z2256,Z6010,Z2256,Z2256⟩,⟨Z3204,(R Z7224 u111 111),Z3204,Z3204⟩⟩,⟨⟨(R u109 (R u77 Z644 77) 109),(R Z4737 u78 78),(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5305,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6513,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,(R Z7677 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z938 u27 27),(R Z4848 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1900 117),(R (R (R Z5478 u27 27) u91 91) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),(R Z6803 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3776,(R Z7788 u111 111),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R Z7834 u111 111),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R Z4875 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1951,Z5523,Z1951,Z1951⟩,⟨Z2806,(R (R Z6845 u30 30) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4111 u124 124),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1161,Z5006,Z1161,Z1161⟩,⟨(R u121 Z2123 121),(R Z5750 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z7049,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z459,(R Z4409 u124 124),Z459,Z459⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5201,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2362,Z6154,Z2362,Z2362⟩,⟨(R u120 Z3298 120),(R Z7286 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u77 Z745 77),(R Z4772 u78 78),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1761,(R (R Z5379 u106 106) u124 124),Z1761,Z1761⟩,⟨Z2635,Z6622,Z2635,Z2635⟩,⟨Z3613,Z7707,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),(R Z4911 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1975,Z5558,Z1975,Z1975⟩,⟨(R u117 Z2848 117),Z6874,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4194 u27 27) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1193 32),(R Z5039 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2189,(R Z5788 u106 106),Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z7120,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z532,(R Z4556 u106 106),Z532,Z532⟩,⟨Z1535,Z5226,Z1535,Z1535⟩,⟨Z2411,Z6366,Z2411,Z2411⟩,⟨Z3373,Z7574,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,(R (R Z5430 u27 27) u91 91),Z1813,Z1813⟩,⟨Z2675,(R Z6685 u64 64),Z2675,Z2675⟩,⟨Z3684,(R Z7735 u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4002 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1100 u30 30),Z4940,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2013,(R Z5666 u106 106),Z2013,Z2013⟩,⟨(R u120 Z2906 120),Z6913,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z330,Z4290,Z330,Z330⟩,⟨(R Z1282 u91 91),(R (R Z5090 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2235,(R Z5861 u124 124),Z2235,Z2235⟩,⟨(R (R Z3180 u30 30) u64 64),Z7143,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4662 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1573,(R Z5268 u106 106),Z1573,Z1573⟩,⟨Z2491,Z6458,Z2491,Z2491⟩,⟨Z3427,(R Z7647 u30 30),Z3427,Z3427⟩⟩,⟨⟨Z897,(R Z4820 u78 78),Z897,Z897⟩,⟨(R u68 Z1848 68),(R (R Z5462 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z6736,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3725,(R (R Z7760 u30 30) u111 111),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4047 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1124,(R (R Z4965 u27 27) u91 91),Z1124,Z1124⟩,⟨(R u120 Z2059 120),(R Z5706 u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2930 121),Z7003,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4349 u27 27) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1331,Z5136,Z1331,Z1331⟩,⟨Z2273,(R Z6026 u64 64),Z2273,Z2273⟩,⟨(R Z3208 u125 125),(R Z7238 u30 30),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u16 Z665 16),(R Z4742 u78 78),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u1 Z1663 1),(R (R Z5315 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6530 u64 64),Z2576,Z2576⟩,⟨Z3527,(R (R Z7686 u64 64) u111 111),Z3527,Z3527⟩⟩,⟨⟨Z950,(R Z4853 u78 78),Z950,Z950⟩,⟨(R u117 Z1909 117),(R (R Z5489 u27 27) u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),Z6818,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3784,(R (R Z7795 u64 64) u111 111),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7839 u64 64),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R Z4887 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1959,Z5530,Z1959,Z1959⟩,⟨(R u53 Z2820 53),Z6851,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z4130 u27 27) u91 91),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1169,(R Z5012 u106 106),Z1169,Z1169⟩,⟨Z2138,(R Z5756 u106 106),Z2138,Z2138⟩,⟨(R u57 Z2955 57),(R Z7094 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z469,(R Z4476 u106 106),Z469,Z469⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R Z5211 u27 27) u91 91),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨Z2366,Z6182,Z2366,Z2366⟩,⟨Z3321,Z7501,Z3321,Z3321⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z4779 u78 78),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1765,(R Z5400 u124 124),Z1765,Z1765⟩,⟨Z2649,(R Z6642 u111 111),Z2649,Z2649⟩,⟨Z3620,Z7714,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨(R u117 Z1058 117),(R Z4918 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1986,Z5572,Z1986,Z1986⟩,⟨(R u120 Z2894 120),(R Z6880 u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z281,Z4230,Z281,Z281⟩,⟨(R u120 Z1215 120),(R Z5044 u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2196,Z5806,Z2196,Z2196⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7127 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4596,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5247,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2421,(R Z6398 u64 64),Z2421,Z2421⟩,⟨Z3382,(R Z7595 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z864,(R (R (R Z4804 u27 27) u78 78) u91 91),Z864,Z864⟩,⟨Z1817,(R (R Z5447 u27 27) u91 91),Z1817,Z1817⟩,⟨(R Z2691 u56 56),(R Z6702 u111 111),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3692,(R Z7739 u30 30),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4011 u78 78) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,Z4950,Z1105,Z1105⟩,⟨(R Z2025 u111 111),(R Z5677 u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u120 Z2910 120),Z6964,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4314 u27 27) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1310 u30 30),(R (R Z5095 u27 27) u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2239,Z5978,Z2239,Z2239⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7151 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4681 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1599,Z5279,Z1599,Z1599⟩,⟨(R Z2501 u111 111),Z6486,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3469,(R (R Z7651 u30 30) u64 64),Z3469,Z3469⟩⟩,⟨⟨Z908,(R Z4838 u78 78),Z908,Z908⟩,⟨(R u68 Z1857 68),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z6742,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3754,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4062 u27 27) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1128,(R Z4976 u124 124),Z1128,Z1128⟩,⟨(R u120 Z2066 120),(R (R Z5714 u106 106) u124 124),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2936 121),(R Z7015 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z387,(R (R (R Z4360 u27 27) u91 91) u124 124),Z387,Z387⟩,⟨Z1337,Z5158,Z1337,Z1337⟩,⟨(R (R Z2291 u106 106) u124 124),Z6070,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3233 u64 64),(R Z7250 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z705,(R (R Z4748 u78 78) u124 124),Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R Z5320 u27 27) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2601,(R Z6550 u30 30),Z2601,Z2601⟩,⟨Z3538,(R Z7691 u30 30),Z3538,Z3538⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4859 u78 78) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5494 u27 27) u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2762 53),(R Z6826 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3795,(R Z7807 u64 64),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R (R Z7847 u64 64) u111 111),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R Z4893 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,(R Z5539 u124 124),Z1965,Z1965⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6855 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z248,Z4162,Z248,Z248⟩,⟨Z1176,(R Z5019 u106 106),Z1176,Z1176⟩,⟨Z2149,(R Z5768 u106 106),Z2149,Z2149⟩,⟨(R u121 Z2981 121),Z7107,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4508,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1475,(R (R Z5216 u27 27) u91 91),Z1475,Z1475⟩,⟨(R u109 Z2377 109),Z6206,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3339,(R Z7511 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z4787 u78 78),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1788,(R (R Z5420 u27 27) u91 91),Z1788,Z1788⟩,⟨Z2661,Z6658,Z2661,Z2661⟩,⟨Z3639,(R Z7724 u111 111),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3947,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),Z4926,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1999,Z5654,Z1999,Z1999⟩,⟨(R u120 Z2898 120),Z6897,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z315,(R Z4242 u124 124),Z315,Z315⟩,⟨(R Z1229 u96 96),Z5050,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2212,(R Z5814 u124 124),Z2212,Z2212⟩,⟨(R Z3075 u64 64),(R Z7132 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4609 u124 124),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1555 32),(R Z5255 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u16 Z2458 16),Z6418,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3412,Z7635,Z3412,Z3412⟩⟩,⟨⟨Z882,(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),Z882,Z882⟩,⟨(R u4 Z1827 4),(R (R Z5452 u27 27) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2705 120),Z6719,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3712,(R Z7749 u30 30),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4027 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1113,(R (R Z4955 u27 27) u91 91),Z1113,Z1113⟩,⟨Z2030,Z5688,Z2030,Z2030⟩,⟨(R u57 Z2918 57),(R Z6979 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4327 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,(R (R Z5100 u27 27) u91 91),Z1317,Z1317⟩,⟨Z2243,Z5994,Z2243,Z2243⟩,⟨Z3199,(R Z7167 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u77 Z638 77) 109),(R Z4722 u124 124),(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R Z1603 u96 96),Z5292,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2505 u80 80) u111 111),Z6498,(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3475,(R Z7659 u64 64),Z3475,Z3475⟩⟩,⟨⟨Z915,(R Z4843 u78 78),Z915,Z915⟩,⟨(R u68 Z1863 68),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z6760,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3761,(R Z7775 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z175,(R Z4084 u106 106),Z175,Z175⟩,⟨Z1137,Z4993,Z1137,Z1137⟩,⟨(R u120 Z2073 120),Z5720,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2943 121),(R Z7026 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4366 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R Z5175 u124 124),Z1394,Z1394⟩,⟨(R u109 (R u77 Z2328 77) 109),Z6122,(R u109 (R u77 Z2328 77) 109),(R u109 (R u77 Z2328 77) 109)⟩,⟨Z3244,Z7259,Z3244,Z3244⟩⟩,⟨⟨(R u16 Z713 16),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1712,(R (R Z5326 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2607,(R Z6589 u111 111),Z2607,Z2607⟩,⟨Z3566,(R Z7695 u30 30),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1935,Z1935⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6833,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3806,(R Z7812 u111 111),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R Z7827 u111 111),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z4871 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1948,(R (R Z5508 u27 27) u91 91),Z1948,Z1948⟩,⟨(R u117 Z2787 117),(R Z6842 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4096,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1156,Z5001,Z1156,Z1156⟩,⟨(R u57 Z2091 57),Z5742,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2948 57),Z7042,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4384 u106 106),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5194,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2359,Z6142,Z2359,Z2359⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7275 u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z725,(R Z4762 u78 78),Z725,Z725⟩,⟨Z1744,Z5356,Z1744,Z1744⟩,⟨Z2613,Z6610,Z2613,Z2613⟩,⟨Z3594,Z7701,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R (R Z4902 u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1972,Z5553,Z1972,Z1972⟩,⟨(R u117 Z2845 117),(R Z6862 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z264,(R Z4177 u124 124),Z264,Z264⟩,⟨Z1181,(R Z5026 u124 124),Z1181,Z1181⟩,⟨Z2160,(R Z5782 u106 106),Z2160,Z2160⟩,⟨(R u57 Z3002 57),(R Z7117 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4547,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1495 u125 125),Z5223,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2407,Z6354,Z2407,Z2407⟩,⟨Z3355,(R Z7522 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),(R Z4794 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R (R Z5426 u27 27) u91 91),Z1803,Z1803⟩,⟨Z2668,(R Z6677 u111 111),Z2668,Z2668⟩,⟨Z3674,(R Z7732 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z88,(R Z3988 u78 78),Z88,Z88⟩,⟨Z1082,Z4932,Z1082,Z1082⟩,⟨Z2004,Z5662,Z2004,Z2004⟩,⟨(R u120 Z2903 120),Z6909,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z327,(R Z4274 u106 106),Z327,Z327⟩,⟨(R u121 Z1270 121),Z5071,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z5846,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7140,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4652,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u32 Z1563 32),Z5263,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u16 Z2469 16),(R Z6446 u64 64),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3422,(R Z7643 u30 30),Z3422,Z3422⟩⟩,⟨⟨Z891,(R (R Z4816 u78 78) u106 106),Z891,Z891⟩,⟨(R u4 Z1836 4),(R (R Z5458 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z6727,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3719,(R Z7757 u30 30),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4038 u78 78) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1119,(R (R Z4961 u27 27) u91 91),Z1119,Z1119⟩,⟨(R Z2055 u56 56),Z5700,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2927 57),(R (R Z6998 u30 30) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4342 u27 27) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R Z5128 u106 106),Z1328,Z1328⟩,⟨Z2258,Z6014,Z2258,Z2258⟩,⟨(R Z3205 u125 125),(R Z7228 u30 30),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R Z4739 u78 78),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5310 u124 124),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6514,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,(R Z7681 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z940,(R (R Z4849 u78 78) u106 106),Z940,Z940⟩,⟨(R u117 Z1903 117),(R (R Z5479 u27 27) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z6805 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3778,(R Z7790 u64 64),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,Z7835,(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R Z4883 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1952,Z5525,Z1952,Z1952⟩,⟨(R u53 Z2817 53),(R Z6846 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4112 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,Z5007,Z1163,Z1163⟩,⟨(R u121 Z2125 121),(R Z5751 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),(R Z7050 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z461,(R Z4410 u124 124),Z461,Z461⟩,⟨(R (R Z1446 u96 96) u124 124),Z5207,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2363,(R Z6158 u111 111),Z2363,Z2363⟩,⟨(R u120 Z3304 120),(R Z7287 u111 111),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4774 u78 78) u106 106),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R Z1762 u106 106),Z5383,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2639,(R Z6626 u64 64),Z2639,Z2639⟩,⟨Z3614,Z7708,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z4912,Z1044,Z1044⟩,⟨Z1977,Z5566,Z1977,Z1977⟩,⟨(R u120 Z2890 120),(R Z6875 u111 111),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z277,(R (R Z4196 u27 27) u91 91),Z277,Z277⟩,⟨(R u32 Z1196 32),Z5040,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2190,Z5796,Z2190,Z2190⟩,⟨(R u121 Z3036 121),Z7123,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4562 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1544,Z5229,Z1544,Z1544⟩,⟨Z2418,Z6370,Z2418,Z2418⟩,⟨Z3375,(R Z7577 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z5443 u27 27) u91 91),Z1814,Z1814⟩,⟨Z2680,(R Z6686 u64 64),Z2680,Z2680⟩,⟨Z3689,(R Z7736 u30 30),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4007 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1101 u30 30),(R Z4942 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2016,(R (R Z5669 u106 106) u124 124),Z2016,Z2016⟩,⟨(R u120 Z2907 120),(R Z6914 u111 111),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z332,(R Z4301 u124 124),Z332,Z332⟩,⟨Z1288,(R (R Z5091 u27 27) u91 91),Z1288,Z1288⟩,⟨(R Z2236 u111 111),Z5954,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7144 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4664 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1593,(R Z5272 u106 106),Z1593,Z1593⟩,⟨Z2492,Z6462,Z2492,Z2492⟩,⟨Z3430,(R Z7648 u30 30),Z3430,Z3430⟩⟩,⟨⟨Z899,(R Z4821 u78 78),Z899,Z899⟩,⟨(R u68 Z1851 68),(R (R Z5463 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z6737,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3729,(R (R Z7762 u30 30) u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4052,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,Z4967,Z1125,Z1125⟩,⟨Z2060,Z5707,Z2060,Z2060⟩,⟨(R u121 Z2932 121),Z7005,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4350 u27 27) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1333,Z5137,Z1333,Z1333⟩,⟨Z2275,Z6030,Z2275,Z2275⟩,⟨(R Z3209 u125 125),Z7242,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u16 Z667 16),(R Z4744 u78 78),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R u65 Z1689 65),(R (R Z5316 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,(R Z6534 u30 30),Z2581,Z2581⟩,⟨Z3528,(R Z7687 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z956,(R (R Z4856 u78 78) u124 124),Z956,Z956⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R (R Z5491 u27 27) u91 91) u124 124),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2759 53),(R Z6819 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3787,Z7803,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R (R Z7841 u64 64) u111 111),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R Z4888 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1961,Z5531,Z1961,Z1961⟩,⟨(R u53 Z2821 53),Z6852,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z228,Z4134,Z228,Z228⟩,⟨Z1172,(R Z5015 u106 106),Z1172,Z1172⟩,⟨Z2140,(R (R Z5758 u106 106) u124 124),Z2140,Z2140⟩,⟨(R u57 Z2956 57),Z7095,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4491,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1471 u13 13) u30 30),(R (R (R Z5212 u27 27) u91 91) u106 106),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨Z2367,Z6186,Z2367,Z2367⟩,⟨Z3331,(R Z7502 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z4781 u78 78) u124 124),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1773,Z5401,Z1773,Z1773⟩,⟨Z2658,Z6646,Z2658,Z2658⟩,⟨Z3632,(R Z7717 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z4919,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1992,Z5576,Z1992,Z1992⟩,⟨(R u120 Z2895 120),(R (R Z6882 u64 64) u111 111),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z301,Z4231,Z301,Z301⟩,⟨(R u120 Z1218 120),Z5045,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2198,(R Z5808 u124 124),Z2198,Z2198⟩,⟨Z3072,(R Z7128 u30 30),Z3072,Z3072⟩⟩,⟨⟨(R Z545 u91 91),Z4599,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5248 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2423 u45 45),Z6402,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3384,(R (R Z7596 u30 30) u64 64),Z3384,Z3384⟩⟩,⟨⟨Z873,(R (R (R Z4806 u27 27) u78 78) u91 91),Z873,Z873⟩,⟨Z1818,(R (R Z5448 u27 27) u91 91),Z1818,Z1818⟩,⟨(R u120 Z2693 120),(R (R Z6706 u64 64) u111 111),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3696,(R (R Z7740 u30 30) u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4015 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,Z4951,Z1107,Z1107⟩,⟨(R Z2027 u111 111),Z5678,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u120 Z2911 120),Z6967,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4322 u27 27) u91 91),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R Z1311 u30 30),(R (R Z5096 u27 27) u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2240 u111 111),Z5982,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3196,(R Z7155 u111 111),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z592 68),(R Z4682 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5282 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2502 u80 80) u111 111),(R Z6490 u64 64),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,⟨Z3470,Z7655,Z3470,Z3470⟩⟩,⟨⟨Z911,(R (R Z4839 u78 78) u106 106),Z911,Z911⟩,⟨(R u68 Z1859 68),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),(R Z6745 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3756,(R (R Z7768 u30 30) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4064 u27 27) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,Z4977,Z1129,Z1129⟩,⟨(R u120 Z2068 120),(R Z5716 u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2937 121),Z7018,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4362 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,(R Z5162 u124 124),Z1338,Z1338⟩,⟨(R (R Z2292 u106 106) u124 124),Z6074,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3234 u64 64),(R Z7252 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4749 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u65 Z1700 65),(R (R Z5322 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R Z6562 u30 30),Z2602,Z2602⟩,⟨Z3540,(R Z7692 u30 30),Z3540,Z3540⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4861 u78 78) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1924,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R Z6828 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3800,Z7808,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R (R Z7850 u64 64) u111 111),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z4895 u78 78) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,Z5540,Z1966,Z1966⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6857,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z249,Z4164,Z249,Z249⟩,⟨Z1177,(R Z5020 u106 106),Z1177,Z1177⟩,⟨Z2151,(R Z5769 u106 106),Z2151,Z2151⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7108 u30 30),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4516 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u77 Z1476 77),(R (R Z5217 u27 27) u91 91),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u109 Z2382 109),Z6210,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3341,(R Z7512 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4788 u78 78),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1796,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1796,Z1796⟩,⟨Z2662,(R Z6662 u111 111),Z2662,Z2662⟩,⟨Z3642,(R Z7726 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3971,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4927 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2000,Z5656,Z2000,Z2000⟩,⟨(R u120 Z2899 120),(R Z6898 u111 111),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z316,Z4247,Z316,Z316⟩,⟨Z1235,(R Z5054 u124 124),Z1235,Z1235⟩,⟨Z2213,(R Z5815 u124 124),Z2213,Z2213⟩,⟨(R Z3077 u64 64),(R Z7133 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4612 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1556 32),Z5256,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2459,Z6422,Z2459,Z2459⟩,⟨Z3413,Z7638,Z3413,Z3413⟩⟩,⟨⟨Z885,(R (R (R Z4811 u27 27) u78 78) u91 91),Z885,Z885⟩,⟨(R u4 Z1828 4),(R (R Z5453 u27 27) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2716 u124 124),Z6723,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3713,(R (R Z7751 u30 30) u111 111),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4028 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,(R (R (R Z4956 u27 27) u91 91) u106 106),Z1114,Z1114⟩,⟨Z2032,(R Z5690 u124 124),Z2032,Z2032⟩,⟨(R u57 Z2920 57),(R Z6981 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4328 u27 27) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1319,(R (R Z5101 u27 27) u91 91),Z1319,Z1319⟩,⟨Z2245,Z5998,Z2245,Z2245⟩,⟨Z3200,(R Z7169 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u77 Z639 77),(R Z4725 u124 124),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5295 u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6502,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,Z7663,Z3489,Z3489⟩⟩,⟨⟨Z916,(R Z4844 u78 78),Z916,Z916⟩,⟨(R u68 Z1864 68),(R (R Z5474 u27 27) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R Z6761 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3762,(R Z7779 u111 111),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4085,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,Z4996,Z1146,Z1146⟩,⟨(R u120 Z2076 120),Z5723,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2944 121),(R Z7028 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4367 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1407 32),Z5176,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u109 (R u77 Z2330 77) 109),Z6126,(R u109 (R u77 Z2330 77) 109),(R u109 (R u77 Z2330 77) 109)⟩,⟨Z3246,Z7261,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z714 16),(R Z4756 u78 78),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1729,Z5329,Z1729,Z1729⟩,⟨Z2608,Z6594,Z2608,Z2608⟩,⟨Z3585,(R (R Z7696 u30 30) u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4866 u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R (R Z5501 u27 27) u91 91),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6835,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3808,(R Z7814 u64 64),Z3808,Z3808⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29971 ok29971)
