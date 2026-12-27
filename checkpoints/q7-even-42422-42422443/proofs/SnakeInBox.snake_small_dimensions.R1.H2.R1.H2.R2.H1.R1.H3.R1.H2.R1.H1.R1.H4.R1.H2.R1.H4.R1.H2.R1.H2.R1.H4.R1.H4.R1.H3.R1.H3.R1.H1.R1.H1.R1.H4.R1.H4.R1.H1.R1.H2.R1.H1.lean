import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s30990 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3539297) (lf 107764890763326) (lf 155659)) (node (lf 90673421238057828838834188) (lf 1144040758250029158) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301387) (lf 1080977167783411766) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693613) (lf 720657313769357326) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624270987) (lf 125353386082334) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 1026932871938015262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761491) (lf 8855365009061525962828) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 10738630676) (lf 2023603) (lf 2023603))) (node (node (lf 98966248267908) (lf 1026919677798285319) (lf 98966248267908) (lf 98966248267908)) (node (lf 68723570860077) (lf 139646432886828) (lf 68723570860077) (lf 68723570860077)) (node (lf 14161633435) (lf 9372081014206750490710) (lf 14161633435) (lf 14161633435)) (node (lf 1720444884832141374) (lf 8117315074638915878938) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 123156108083344) (lf 1026933973664432206) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042086981) (lf 8855355985369596788782) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 1022420481854636088) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359031) (lf 14496825432) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3539307) (lf 118760544075846) (lf 1335443)) (node (lf 131403519221903) (lf 5637505054) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 1144037459110920246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 891800696679612430) (lf 8523735143) (lf 8523735143))) (node (node (lf 81604190059559036492267526) (lf 112155286667269) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002839869819446395028) (lf 138546787287070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 8412724216084984234060) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549813) (lf 8117504222524730900500) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410069) (lf 123154362794038) (lf 3825410069) (lf 3825410069)) (node (lf 138551150198964) (lf 1144026463994478636) (lf 138551150198964) (lf 138551150198964)) (node (lf 139103322218701) (lf 124805308334094) (lf 139103322218701) (lf 139103322218701)) (node (lf 3260681) (lf 120956614574106) (lf 3260681) (lf 3260681))) (node (node (lf 1026919682161262724) (lf 126450682986501) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023109831) (lf 9371972905825460846638) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394278) (lf 78074720927756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440961) (lf 8117360117232259432486) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 3288719377) (lf 918833285130780702) (lf 3288719377) (lf 3288719377)) (node (lf 13893197967) (lf 8855355991966666555450) (lf 13893197967) (lf 13893197967)) (node (lf 62129454063665) (lf 8117423154432903200782) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 131950455947308) (lf 9731956877) (lf 9731956877)) (node (lf 3825655833) (lf 1080990361923141662) (lf 3825655833) (lf 3825655833)) (node (lf 14430134423) (lf 1135020364117213262) (lf 14430134423) (lf 14430134423)) (node (lf 16577798329) (lf 972865490509299734) (lf 16577798329) (lf 16577798329))) (node (node (lf 3959676955) (lf 1026922976333217797) (lf 3959676955) (lf 3959676955)) (node (lf 34638576082975) (lf 1080981565829988396) (lf 34638576082975) (lf 34638576082975)) (node (lf 193520556802136) (lf 15234940950) (lf 193520556802136) (lf 193520556802136)) (node (lf 3375389) (lf 882802294725836848) (lf 3375389) (lf 3375389))) (node (node (lf 3825541159) (lf 1135024762163740677) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 8855364995867386429492) (lf 14027399367) (lf 14027399367)) (node (lf 15638241449) (lf 792721504743063564) (lf 15638241449) (lf 15638241449)) (node (lf 3457359) (lf 8117423173124600873008) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253521) (lf 8925839390) (lf 1253521) (lf 1253521)) (node (lf 3691421747) (lf 138546787041310) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595473) (lf 8486511182484352008250) (lf 132505178595473) (lf 132505178595473)) (node (lf 974965) (lf 6789095454835348815892) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 1080959577006932014) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 98961684070444) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210438467608) (lf 1080987063388209236) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050675347548) (lf 8117504223624242528278) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279072875734843404) (lf 1035940071326973957) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 4228325425) (lf 8264952088618760306734) (lf 4228325425) (lf 4228325425)) (node (lf 843875) (lf 1022418281489170468) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 936853186835775550) (lf 3457325) (lf 3457325))) (node (node (lf 15637815465) (lf 1144037459715145824) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 1035930175722176566) (lf 1663115) (lf 1663115)) (node (lf 1941707) (lf 8117396131735627300876) (lf 1941707) (lf 1941707)) (node (lf 3473751) (lf 127555697705016) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 120959030493246) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 1144046255204073477) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 125351037141046) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177957) (lf 720658413281001486) (lf 16175177957) (lf 16175177957))) (node (node (lf 5167751181) (lf 131950455947294) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740197) (lf 1144026463994478622) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 1008918473160163404) (lf 1728659) (lf 1728659)) (node (lf 1108019663920054450) (lf 96766955749396) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47832447049751) (lf 1080962875676033076) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 1026922976333217836) (lf 8389107765) (lf 8389107765)) (node (lf 68725987057749) (lf 9298240000213807661152) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114718399) (lf 7010609509406131847194) (lf 17114718399) (lf 17114718399))) (node (node (lf 12013838499) (lf 1135020364117164037) (lf 12013838499) (lf 12013838499)) (node (lf 918844288368394372) (lf 7896134300734210031662) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 1022435875286089788) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 7010510435711887654948) (lf 3506487) (lf 3506487)))) (node (node (node (lf 106501) (lf 3457393) (lf 120960775323736) (lf 106501)) (node (lf 131404458745999) (lf 138546786959390) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364581849158054887438) (lf 1144039658134208566) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735087) (lf 10738581518) (lf 8523735087) (lf 8523735087))) (node (node (lf 783705509597364358) (lf 5637505029) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34638441930791) (lf 1080981565829988382) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 8486529206778466173004) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 127553281785876) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 126452763508790) (lf 10805780631) (lf 10805780631)) (node (lf 4228341807) (lf 1026933971449659436) (lf 4228341807) (lf 4228341807)) (node (lf 2089185) (lf 15234875406) (lf 2089185) (lf 2089185)) (node (lf 3162383) (lf 855774099891798052) (lf 3162383) (lf 3162383))) (node (node (lf 56628003266595) (lf 131950321729620) (lf 56628003266595) (lf 56628003266595)) (node (lf 8486466157489772093574) (lf 9372080992216517935150) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1908841) (lf 81373255860236) (lf 1908841) (lf 1908841)) (node (lf 3195205) (lf 8117396146029278461990) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 7583703081) (lf 1080962874132037662) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412365) (lf 8855364999165921312826) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074417) (lf 8117459183229922230286) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715085) (lf 139646903238700) (lf 10805715085) (lf 10805715085)) (node (lf 101716906541208) (lf 1144052852273938462) (lf 101716906541208) (lf 101716906541208)) (node (lf 16577650839) (lf 9298122896727891165262) (lf 16577650839) (lf 16577650839)) (node (lf 16443449529) (lf 7305658333195195957270) (lf 16443449529) (lf 16443449529))) (node (node (lf 1812111373) (lf 1080966174076698682) (lf 1812111373) (lf 1812111373)) (node (lf 69823216672815) (lf 1035951066443415596) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305049) (lf 124806382223408) (lf 15101305049) (lf 15101305049)) (node (lf 3359007) (lf 846777895753318456) (lf 3359007) (lf 3359007))) (node (node (lf 7046766629) (lf 1144031962157006934) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 8855401024664405458996) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 891800696545394700) (lf 909421) (lf 909421)) (node (lf 3211601) (lf 114361021104176) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1646745) (lf 98964972404766) (lf 1646745) (lf 1646745)) (node (lf 12550840499) (lf 102260219002910) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556881) (lf 8486529196882861523002) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 738678309751390228) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 1135002772669693998) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221082) (lf 1135006070465789996) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384921) (lf 1135033558256894036) (lf 14564384921) (lf 14564384921)) (node (lf 114852565098911132447113276) (lf 747685509408800794) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 34636696870927) (lf 1080976069815566412) (lf 34636696870927) (lf 34636696870927)) (node (lf 175926021685304) (lf 95663149203502) (lf 175926021685304) (lf 175926021685304)) (node (lf 1859779) (lf 1022418281623388198) (lf 1859779) (lf 1859779)) (node (lf 3408175) (lf 12751994942) (lf 3408175) (lf 3408175))) (node (node (lf 3959808043) (lf 1080989263820882020) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688525) (lf 927853678659469366) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958059) (lf 8117414146134136815628) (lf 1958059) (lf 1958059)) (node (lf 3211609) (lf 104466221613116) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 8117504248913009967172) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 1144052852273938437) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 1026938369496236086) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 720660612304289806) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 139646903238686) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447589) (lf 1026933971449659422) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 1135019264605585484) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 7969840197942238478356) (lf 8389566517) (lf 8389566517))) (node (node (lf 83573018345606) (lf 102263507337270) (lf 83573018345606) (lf 83573018345606)) (node (lf 4094074925) (lf 1144016568389681196) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 9371981942711529554020) (lf 8389402717) (lf 8389402717)) (node (lf 3416479) (lf 7674701303260138422298) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 1144027564110495822) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 1008901980485746734) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563297027211302) (lf 15235317828) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391803) (lf 8117360116132747804708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 8781505959783715651726) (lf 837765192095219742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300615) (lf 1135039055815114806) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 91268994875406) (lf 16175194319) (lf 16175194319))) (node (node (lf 927837190347636870) (lf 123154362794028) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 34638307581975) (lf 1035951066443415582) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 8855473095452583051340) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986667575) (lf 747685509140365334) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 138546787041285) (lf 12416393365) (lf 12416393365)) (node (lf 4228309023) (lf 123151745450028) (lf 4228309023) (lf 4228309023)) (node (lf 1761487) (lf 1022424877485293588) (lf 1761487) (lf 1761487)) (node (lf 3227925) (lf 828753601639153702) (lf 3227925) (lf 3227925))) (node (node (lf 783718705347707014) (lf 139646433132549) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286983) (lf 7600977391653600460852) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 720660612170072076) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260743) (lf 8117423167627042734118) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 132503030849681) (lf 112155286749214) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553310987325458780586000) (lf 1035930175722389562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057660081) (lf 8117540248023215046670) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027071633) (lf 837765197128482862) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550600218) (lf 1008901980485435436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332287348821) (lf 8855473096552094679118) (lf 53332287348821) (lf 53332287348821)) (node (lf 135256306548920) (lf 96767089967126) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 6241345549) (lf 927853682484691020) (lf 6241345549) (lf 6241345549)) (node (lf 12819316910) (lf 1035953265466703916) (lf 12819316910) (lf 12819316910)) (node (lf 15101272225) (lf 124807724400708) (lf 15101272225) (lf 15101272225)) (node (lf 3490079) (lf 12349341752) (lf 3490079) (lf 3490079))) (node (node (lf 11342766245) (lf 1035951068523839584) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 8855473082258443518004) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 1044923083876270092) (lf 892971) (lf 892971)) (node (lf 3391829) (lf 103366441533496) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1812045835) (lf 112159246352414) (lf 1812045835) (lf 1812045835)) (node (lf 12550824083) (lf 1035930175722176542) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966728) (lf 9298194943326812946490) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 679987) (lf 846764700808478740) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 837768495663366196) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 113254932594732) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1144052852273938516) (lf 1810643) (lf 1810643)) (node (lf 139104597410012) (lf 882793498230161434) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1288063580369010702) (lf 1144026464598868044) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4765294659) (lf 1135002771930923054) (lf 4765294659) (lf 4765294659)) (node (lf 64328208785445) (lf 1022425978204897318) (lf 64328208785445) (lf 64328208785445)) (node (lf 3522863) (lf 936857584882286662) (lf 3522863) (lf 3522863))) (node (node (lf 12550758563) (lf 1144039658738401380) (lf 12550758563) (lf 12550758563)) (node (lf 51132458639373) (lf 1026932871938015286) (lf 51132458639373) (lf 51132458639373)) (node (lf 1071986468854513834) (lf 8117450174931155845132) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3342681) (lf 8117459208518689669180) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597575) (lf 3359083) (lf 8117504250012521594950) (lf 1597575)) (node (lf 97318524510351) (lf 3624239134) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 1144031961552699446) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 792721504877281294) (lf 7584211047) (lf 7584211047))) (node (node (lf 25840603766799) (lf 98964972404780) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915996881045) (lf 117653516222494) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995510293) (lf 8486466156383682871372) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072821) (lf 7674728321559367811092) (lf 2072821) (lf 2072821))) (node (node (lf 1253401) (lf 8926167094) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 1008918473160097836) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389369933) (lf 9372026979807314968678) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 108861986488346) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436579) (lf 123154362794068) (lf 125906229436579) (lf 125906229436579)) (node (lf 47834057990211) (lf 8855401021365870575662) (lf 47834057990211) (lf 47834057990211)) (node (lf 128108608413863) (lf 15235514460) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 8117423166527531106340) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 26941189365801) (lf 1008901980485435422) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405666967751) (lf 918836584202731578) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040911023) (lf 7674674275065304383502) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957263) (lf 126450682658821) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730988573316399126) (lf 1035953265466703902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577667287) (lf 9372026965513663807564) (lf 16577667287) (lf 16577667287)) (node (lf 17114783975) (lf 855771900197453846) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 139647037456438) (lf 14564139161) (lf 14564139161)) (node (lf 8523341855) (lf 138546787287084) (lf 8523341855) (lf 8523341855)) (node (lf 1843297) (lf 1022408384944848918) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 11141382182) (lf 3211543) (lf 3211543))) (node (node (lf 1035923583015338118) (lf 1008923973335646294) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 8855355988668131672116) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404841) (lf 8117261023746805940236) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490125) (lf 7010591507102250238000) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187973) (lf 3506559) (lf 1187973) (lf 1187973)) (node (lf 131953275027600) (lf 123151745204254) (lf 131953275027600) (lf 131953275027600)) (node (lf 132505178595533) (lf 8265105217603160948794) (lf 132505178595533) (lf 132505178595533)) (node (lf 8892402629997261095088) (lf 720658413683654676) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1543675923) (lf 1026916381478387758) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559963) (lf 1144009971319816236) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332425) (lf 1080981565829988436) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 7305757412386998288406) (lf 1024123) (lf 1024123))) (node (node (lf 6241624085) (lf 963882479503720524) (lf 6241624085) (lf 6241624085)) (node (lf 17047216302) (lf 1080990361923141676) (lf 17047216302) (lf 17047216302)) (node (lf 123709890896033) (lf 124809335013468) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260711) (lf 990895282852692028) (lf 3260711) (lf 3260711))) (node (node (lf 11879653541) (lf 1080987063388209159) (lf 11879653541) (lf 11879653541)) (node (lf 13893214411) (lf 918836583665713206) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 8117315066942334484492) (lf 614443) (lf 614443)) (node (lf 3539285) (lf 104465953177656) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11476770955) (lf 117656804573214) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286613) (lf 927853678659469342) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906933904) (lf 9372080998813587701818) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007251) (lf 936836693356052500) (lf 2007251) (lf 2007251))) (node (node (lf 810731505810817156) (lf 98964972666932) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064504365) (lf 125351036895276) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832722075) (lf 8855473100950141190230) (lf 14832722075) (lf 14832722075)) (node (lf 1139544861982818492) (lf 990879889287249946) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 123156108083344) (lf 963883579015348302) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624729795) (lf 7600977388355065577518) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 1022431476434206768) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 972891879459455056) (lf 3375413) (lf 3375413))) (node (node (lf 26941055082509) (lf 1135033558861054054) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 113255335444534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 114358605185036) (lf 7584194637) (lf 7584194637)) (node (lf 3440993) (lf 118759872987196) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286731) (lf 3375461) (lf 8117459209618201296958) (lf 286731)) (node (lf 90673421238059478307602444) (lf 1135039055815114757) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 1135020364117164086) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 7674512145478718750734) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476885643) (lf 126450682544133) (lf 11476885643) (lf 11476885643)) (node (lf 93091568007182266614972436) (lf 1035940071326973982) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134467) (lf 9298086866831360507980) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 90169885884436) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1035926879268028468) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 918836583665713196) (lf 8389107771) (lf 8389107771)) (node (lf 120960373571738) (lf 8855464099248444571744) (lf 120960373571738) (lf 120960373571738)) (node (lf 1720444884832075838) (lf 8117360110635189665818) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 2617548835) (lf 1026933973798649934) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 9298077843139431333934) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8707908163813707907236) (lf 1022421581366280248) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408183) (lf 14765260892) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597587) (lf 3285391) (lf 120959567364166) (lf 1597587)) (node (lf 105015105904783) (lf 117653515894814) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 1035953265466703926) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 936836692953399310) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370651179753903570950) (lf 112159112134700) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9002857884217955877012) (lf 139646433132574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 8855446073854818779212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443547829) (lf 114359142055956) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893717) (lf 125351036895237) (lf 5972893717) (lf 5972893717)) (node (lf 16912982196) (lf 113255335444524) (lf 16912982196) (lf 16912982196)) (node (lf 138553499295948) (lf 1022413881966198798) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293449) (lf 127553684439066) (lf 3293449) (lf 3293449))) (node (node (lf 1026919682362613892) (lf 126452763508820) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7896134315035445444742) (lf 9371981913024715604014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8781695141208057757862) (lf 720657313635139596) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473729) (lf 8560081975002093977638) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1171591) (lf 3391869) (lf 1171591) (lf 1171591)) (node (lf 7583703087) (lf 98961684070430) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 9371864826031473524794) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992432) (lf 104463134605326) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715087) (lf 138546786959365) (lf 10805715087) (lf 10805715087)) (node (lf 11511025036863824265240) (lf 1135033558256893982) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 118211661586583) (lf 8265105228598277226574) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577667257) (lf 990879889018814486) (lf 16577667257) (lf 16577667257))) (node (node (lf 12550627475) (lf 1026922978548154426) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705583) (lf 1135024762163740716) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556802128) (lf 124805308432410) (lf 193520556802128) (lf 193520556802128)) (node (lf 3473693) (lf 936845490254381104) (lf 3473693) (lf 3473693))) (node (node (lf 7046766631) (lf 1135024762768031830) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1008905279020630068) (lf 14564270279) (lf 14564270279)) (node (lf 16175145161) (lf 846764700271607820) (lf 16175145161) (lf 16175145161)) (node (lf 3490127) (lf 104465416306736) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384593) (lf 9060057118) (lf 1384593) (lf 1384593)) (node (lf 3959857203) (lf 139646432886814) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 8855446063959214129210) (lf 123709085556937) (lf 123709085556937)) (node (lf 958563) (lf 6936669407425293664276) (lf 958563) (lf 958563))) (node (node (lf 14161191059) (lf 1080959577141149742) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 1008905279020367916) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691792317210304249880) (lf 1135030259721961556) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14020088513050675347516) (lf 114359276273686) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1279072875734794252) (lf 1035940073541779532) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4094107697) (lf 9371756733043346669614) (lf 4094107697) (lf 4094107697)) (node (lf 811043) (lf 1022420480512458788) (lf 811043) (lf 811043)) (node (lf 3506477) (lf 972881983854805054) (lf 3506477) (lf 3506477))) (node (node (lf 15637881001) (lf 1035953265466703877) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1080966172666970166) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 101164465455116) (lf 1941675) (lf 1941675)) (node (lf 3490135) (lf 7231979464182001549372) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 127556100358206) (lf 1138821)) (node (lf 34637904994319) (lf 1144046255673950320) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 131948912214070) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980517101) (lf 7305586271203111387150) (lf 16980517101) (lf 16980517101))) (node (node (lf 81000834017446539126980612) (lf 138546786844677) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740181) (lf 113255335444510) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 1026932871938080844) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 8117396136133673811988) (lf 2007157) (lf 2007157))) (node (node (lf 84022336846697872777953286) (lf 1135006070465789957) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 499757) (lf 1035930175722176556) (lf 499757) (lf 499757)) (node (lf 6510321749) (lf 9372026976508780085344) (lf 6510321749) (lf 6510321749)) (node (lf 140204243271870) (lf 8117414153830718210074) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 11476983971) (lf 1135020364721520718) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 8265069182209072152622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 15235252284) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522871) (lf 91270471270436) (lf 3522871) (lf 3522871)))) (node (node (node (lf 172037) (lf 3482023) (lf 127558113624156) (lf 172037)) (node (lf 7010555477762724118670) (lf 139646432804894) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920481182758551566) (lf 1080990361923141686) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449731119) (lf 7674584203072756809742) (lf 7449731119) (lf 7449731119))) (node (node (lf 927820697673220230) (lf 8926167084) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638441930775) (lf 1135024762163740702) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788998) (lf 8855464088253328293964) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800631) (lf 720660612841160726) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393367) (lf 126452897726518) (lf 12416393367) (lf 12416393367)) (node (lf 4228341791) (lf 1080977167783411756) (lf 4228341791) (lf 4228341791)) (node (lf 15101255887) (lf 124805308383252) (lf 15101255887) (lf 15101255887)) (node (lf 3244303) (lf 990882088713158692) (lf 3244303) (lf 3244303))) (node (node (lf 56628540203047) (lf 138546787287045) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 1080962874132054068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243941) (lf 720658413146783756) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227973) (lf 8560118003799113007142) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598057) (lf 3506557) (lf 598057) (lf 598057)) (node (lf 7583703057) (lf 1135006070465789982) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434573) (lf 9371873833230728282170) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 108861181181966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 139647037456428) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 95661135872044) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 8412724217184495861838) (lf 135804116066455) (lf 135804116066455)) (node (lf 15638143161) (lf 8117315072439892623382) (lf 15638143161) (lf 15638143161))) (node (node (lf 4093861909) (lf 1135009369605242938) (lf 4093861909) (lf 4093861909)) (node (lf 69823216672799) (lf 1080987063388209196) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305041) (lf 124806919094328) (lf 15101305041) (lf 15101305041)) (node (lf 3408159) (lf 855785095008075832) (lf 3408159) (lf 3408159))) (node (node (lf 3825606697) (lf 1026943869269082208) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 8486511179185817124916) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 936836692819181580) (lf 893027) (lf 893027)) (node (lf 3244369) (lf 118759067680816) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646761) (lf 8925921310) (lf 1646761) (lf 1646761)) (node (lf 12148170915) (lf 963872580610506782) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 8855464078357723643962) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 747685509006147604) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 1144009971790233646) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844155546) (lf 1144013269854748716) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101272265) (lf 1144040757645852756) (lf 15101272265) (lf 15101272265)) (node (lf 14020088509751603462204) (lf 792721505682587674) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 34636696838159) (lf 1135019265209892940) (lf 34636696838159) (lf 34636696838159)) (node (lf 175926021685296) (lf 1008901980485500974) (lf 175926021685296) (lf 175926021685296)) (node (lf 1859747) (lf 1022420480646676518) (lf 1859747) (lf 1859747)) (node (lf 3440943) (lf 936856485370658884) (lf 3440943) (lf 3440943))) (node (node (lf 11745452195) (lf 1135032458745249797) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140421) (lf 112155823800374) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 103363488743436) (lf 1859787) (lf 1859787)) (node (lf 3227993) (lf 7969876248729490063420) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138823) (lf 3506535) (lf 114362363281476) (lf 1138823)) (node (lf 91277957943849737030778894) (lf 1144052852743716988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886822541) (lf 1035945568885194806) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 8117261024846317568014) (lf 16980484301) (lf 16980484301))) (node (node (lf 112159649513604) (lf 139647037456414) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916265447573) (lf 1080977167783411742) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076869) (lf 1144026463994544204) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852564565) (lf 8117414150532183326740) (lf 7852564565) (lf 7852564565))) (node (node (lf 963853893275631750) (lf 112159112134710) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810925) (lf 927853678659469356) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718556749) (lf 9298240002412830916708) (lf 68725718556749) (lf 68725718556749)) (node (lf 3449251) (lf 104463939911706) (lf 3449251) (lf 3449251))) (node (node (lf 55528894308389) (lf 117653516222469) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1080959575597416494) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 15235334214) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440955) (lf 96768029491236) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (node (lf 8781505959783715618958) (lf 918829986595848222) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448523) (lf 1144046255204073526) (lf 14027448523) (lf 14027448523)) (node (lf 16175194287) (lf 7674638246268285353998) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 125351036813317) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 1080987063388209182) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384979) (lf 9298194953222417596492) (lf 14564384979) (lf 14564384979)) (node (lf 2089207) (lf 792721505414152214) (lf 2089207) (lf 2089207))) (node (node (lf 14563877013) (lf 138547391594550) (lf 14563877013) (lf 14563877013)) (node (lf 8523341879) (lf 125351037141036) (lf 8523341879) (lf 8523341879)) (node (lf 2089175) (lf 1022435872601735188) (lf 2089175) (lf 2089175)) (node (lf 3277077) (lf 846768000148668454) (lf 3277077) (lf 3277077))) (node (node (lf 8486285992611741450374) (lf 139646903238740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 918833285667848244) (lf 5436416069) (lf 5436416069)) (node (lf 15638257893) (lf 6789095450437302304780) (lf 15638257893) (lf 15638257893)) (node (lf 3375437) (lf 104464745218086) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253511) (lf 3408255) (lf 1253511) (lf 1253511)) (node (lf 97318457376912) (lf 113254932594718) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553901283135817486237712) (lf 1080966172667183162) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132506789224625) (lf 118756785979406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027202705) (lf 918829990421299246) (lf 14027202705) (lf 14027202705)) (node (lf 94905178115550791936065562) (lf 1026916379263352876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106603593) (lf 9298239990318203011150) (lf 48934106603593) (lf 48934106603593)) (node (lf 1108019664322756792) (lf 8117396137233185439766) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 6241624091) (lf 112155823800325) (lf 6241624091) (lf 6241624091)) (node (lf 139650796044462) (lf 1080989262411497516) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101206689) (lf 124807858618438) (lf 15101206689) (lf 15101206689)) (node (lf 3522847) (lf 855787294031331388) (lf 3522847) (lf 3522847))) (node (node (lf 11879653543) (lf 1035951068658057312) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 9371981916323250487348) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909411) (lf 10738565132) (lf 909411) (lf 909411)) (node (lf 3424597) (lf 7674701319752812838968) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1812062219) (lf 113258757996574) (lf 1812062219) (lf 1812062219)) (node (lf 837768498751226002) (lf 1080966172666970142) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8265082710607389065360) (lf 9371981919621785370682) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 111830139851395718072385586) (lf 855771900063236116) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5704687637) (lf 918833288956182580) (lf 5704687637) (lf 5704687637)) (node (lf 4094124077) (lf 5637586988) (lf 4094124077) (lf 4094124077)) (node (lf 1810635) (lf 8855446079352376918102) (lf 1810635) (lf 1810635)) (node (lf 139104597409980) (lf 891800697484918810) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1288063580368977934) (lf 113255335444485) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 13356277955) (lf 1144009971319881774) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 1022435873809694758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244337) (lf 972886381901316166) (lf 3244337) (lf 3244337))) (node (node (lf 12550758539) (lf 1080990361923141637) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 1080976068271767606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 107761535320076) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 108864268189756) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3391851) (lf 8560226107782356140102) (lf 1204363)) (node (lf 105015240155303) (lf 102258474057758) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 1026943867054456886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 846764700405825550) (lf 8523751535) (lf 8523751535))) (node (node (lf 43432789811215) (lf 98965106622508) (lf 43432789811215) (lf 43432789811215)) (node (lf 6936804533563976614036) (lf 123151745450014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 8855401037858544992332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007269) (lf 8117450179329202356244) (lf 2007269) (lf 2007269))) (node (node (lf 1677910037) (lf 9060384822) (lf 1677910037) (lf 1677910037)) (node (lf 12685099188) (lf 1026932871938015276) (lf 12685099188) (lf 12685099188)) (node (lf 15101305037) (lf 9372081028500401651824) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 8117504225823265783834) (lf 3178761) (lf 3178761))) (node (node (lf 810740302977712260) (lf 125351037140997) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 56630687883331) (lf 9371909855430677545006) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 15571116136) (lf 131407143297191) (lf 131407143297191)) (node (lf 3350935) (lf 104464611000356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 122887) (lf 3449251) (lf 122887) (lf 122887)) (node (lf 3288719405) (lf 1080959575597105182) (lf 3288719405) (lf 3288719405)) (node (lf 16040730831) (lf 7896125300132025040954) (lf 16040730831) (lf 16040730831)) (node (lf 17114718383) (lf 101164599672846) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 126452763508780) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 1080989262411497502) (lf 1515577) (lf 1515577)) (node (lf 14564384919) (lf 9372081008709192351820) (lf 14564384919) (lf 14564384919)) (node (lf 17114783959) (lf 882793497961725974) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269787) (lf 918836587491065914) (lf 1269787) (lf 1269787)) (node (lf 34638576148527) (lf 139646433132588) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555800657) (lf 1022418280549646358) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227927) (lf 828759099197292592) (lf 3227927) (lf 3227927))) (node (node (lf 1384489) (lf 1035945568885194757) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 9298077846437966217268) (lf 7047094345) (lf 7047094345)) (node (lf 16175145189) (lf 84671790792716) (lf 16175145189) (lf 16175145189)) (node (lf 3539277) (lf 101166881374256) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 1080961229026295952) (lf 125351036895262) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 114912858316945) (lf 8486466146488078221370) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085498367919390896) (lf 8117243013746342936596) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 1035923578652311557) (lf 1812127763) (lf 1812127763)) (node (lf 103916399648939) (lf 98959670804524) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287332377) (lf 1135024762163740756) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040507) (lf 103364159832086) (lf 1040507) (lf 1040507))) (node (node (lf 6241624077) (lf 1008918475777507404) (lf 6241624077) (lf 6241624077)) (node (lf 139650796044462) (lf 1144040757645852716) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709622460577) (lf 127558583844968) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375405) (lf 12617777212) (lf 3375405) (lf 3375405))) (node (node (lf 12416524453) (lf 1135030260326170720) (lf 12416524453) (lf 12416524453)) (node (lf 1679563) (lf 927843783054671926) (lf 1679563) (lf 1679563)) (node (lf 109412288176133264657432618) (lf 7231916387398939181068) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359063) (lf 8117450199120411656248) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624254603) (lf 123154228576286) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 112155823800350) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609772716176) (lf 927853679062138956) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007219) (lf 972865490375082004) (lf 2007219) (lf 2007219))) (node (node (lf 83572884127876) (lf 98965106884660) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094124085) (lf 126450682740780) (lf 4094124085) (lf 4094124085)) (node (lf 1728715) (lf 9371981935014948159574) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 1044923084815794202) (lf 2089087) (lf 2089087))) (node (node (lf 15033704600) (lf 1008919575154917454) (lf 15033704600) (lf 15033704600)) (node (lf 14161600707) (lf 918829987132964910) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 1044959919931719728) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424565) (lf 990906277968969808) (lf 3424565) (lf 3424565))) (node (node (lf 90671650296583557193433100) (lf 1135033558995271782) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 963883575726948406) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 118756651761676) (lf 7584194605) (lf 7584194605)) (node (lf 3473761) (lf 120958896275516) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 548875) (lf 3391845) (lf 8117504245614475083838) (lf 548875)) (node (lf 1433647) (lf 1135039056419192944) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 1144027563506122806) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389500973) (lf 8117234003248553295886) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624369291) (lf 126452897726494) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025196665124454420) (lf 1080976068271767582) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 9371873843126332932172) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8117315071340380995604) (lf 1859763) (lf 1859763))) (node (node (lf 47830836387863) (lf 1035926879402246196) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074925) (lf 102260219002924) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 9371972933313251541088) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 96767358402586) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532131) (lf 1035941170838618117) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 9371864819434403758126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003056068993060733092) (lf 1022421581634715708) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424567) (lf 15570567272) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597603) (lf 3375473) (lf 8117540284307098763344) (lf 1597603)) (node (lf 105015105872015) (lf 123151745122334) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523106831) (lf 1080989262411497526) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 990879888481943566) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 112155286667271) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424645268) (lf 1008923970718318622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 9298167931624653324364) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023543) (lf 118757188632596) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 125353251864630) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 963883575726948396) (lf 1564735) (lf 1564735)) (node (lf 1843415) (lf 1022421578547707918) (lf 1843415) (lf 1843415)) (node (lf 3326217) (lf 828752502127525924) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 126452897726548) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 9298239972726016966702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076843046387410583718) (lf 6789068428839538032652) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522881) (lf 96768163708966) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 3288703017) (lf 963869282075574302) (lf 3288703017) (lf 3288703017)) (node (lf 8781587041621250719886) (lf 8265069188806141919290) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510795824) (lf 8117450176030667472910) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456911) (lf 138547391594540) (lf 11879456911) (lf 11879456911)) (node (lf 12416622761) (lf 1135039055815114782) (lf 12416622761) (lf 12416622761)) (node (lf 16577650887) (lf 8486466157483194499150) (lf 16577650887) (lf 16577650887)) (node (lf 16443580633) (lf 1044923084547358742) (lf 16443580633) (lf 16443580633))) (node (node (lf 12550627467) (lf 1035930177802911802) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705567) (lf 1144031961552699436) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520556769360) (lf 124805576917028) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490077) (lf 990888685782925360) (lf 3490077) (lf 3490077))) (node (node (lf 3288670245) (lf 1135024762902249558) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1080962874132299828) (lf 15638012103) (lf 15638012103)) (node (lf 16175145129) (lf 855771899526365196) (lf 16175145129) (lf 16175145129)) (node (lf 3539279) (lf 107763951239216) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1646737) (lf 95666437472286) (lf 1646737) (lf 1646737)) (node (lf 3959873587) (lf 918836583665713182) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 9298167921729048674362) (lf 132505178579145) (lf 132505178579145)) (node (lf 958547) (lf 8117261028144852451348) (lf 958547) (lf 958547))) (node (node (lf 10403111059) (lf 1135002771930857477) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 1026919677798285356) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272279) (lf 1144037459110920276) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675216444) (lf 120956346138646) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 17044242358287) (lf 1080976068271767557) (lf 17044242358287) (lf 17044242358287)) (node (lf 1441185969646010416) (lf 837765192095285294) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1876195) (lf 15235055652) (lf 1876195) (lf 1876195)) (node (lf 3522861) (lf 990896382364319806) (lf 3522861) (lf 3522861))) (node (node (lf 3154485291) (lf 1035953267547095140) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 1135009369000722486) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958115) (lf 7010609501709550452748) (lf 1958115) (lf 1958115)) (node (lf 3539287) (lf 7969849227131725791292) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 7674737355146901635140) (lf 1204357)) (node (lf 34637770711055) (lf 1144046255204073479) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301325) (lf 138546787287094) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177933) (lf 8117243010447808053262) (lf 16175177933) (lf 16175177933))) (node (node (lf 112709673787531) (lf 138547391594526) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915996995749) (lf 963883575726948382) (lf 103915996995749) (lf 103915996995749)) (node (lf 51132995625029) (lf 1035940071327039564) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566565) (lf 101165002326036) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517438318590189256710) (lf 1135006071070359604) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8389107757) (lf 1080966172666970156) (lf 8389107757) (lf 8389107757)) (node (lf 68725987057741) (lf 9372081019704308629600) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162371) (lf 103364428267546) (lf 3162371) (lf 3162371))) (node (node (lf 12013854883) (lf 1135020364855738446) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 8412643134799017001006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798918) (lf 1044959920871243838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309881) (lf 6936768495413189017636) (lf 3309881) (lf 3309881)))) (node (node (node (lf 303109) (lf 3506545) (lf 303109) (lf 303109)) (node (lf 8781505959783715651750) (lf 810743593928343582) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920481182758518798) (lf 1135033558256894006) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194343) (lf 90169483231246) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 5637505031) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 1144031961552699422) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788950) (lf 9298185946023162839116) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798679) (lf 84672461881366) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 131950321729590) (lf 14563877015) (lf 14563877015)) (node (lf 8523341883) (lf 1144027563506122796) (lf 8523341883) (lf 8523341883)) (node (lf 17114603735) (lf 1022408384810631188) (lf 17114603735) (lf 17114603735)) (node (lf 3260687) (lf 11007164452) (lf 3260687) (lf 3260687))) (node (node (lf 88858040197222780681601030) (lf 138547391594580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 1144013269854765108) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 8117243009348296425484) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260741) (lf 103365233573926) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91882494582086001678942224) (lf 1144013269854748702) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192783) (lf 963872580610719802) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 8117504219226196017166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940557) (lf 810743599364210734) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550665770) (lf 918829986595848236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076770979996205891734) (lf 8855446074954330406990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135256306680024) (lf 91269531746326) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 6241345557) (lf 1135009369739460666) (lf 6241345557) (lf 6241345557)) (node (lf 69823216607263) (lf 1135030259721961516) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101304993) (lf 124807187529788) (lf 15101304993) (lf 15101304993)) (node (lf 3440927) (lf 936849888300892216) (lf 3440927) (lf 3440927))) (node (node (lf 7046832169) (lf 1026943869403299936) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 8855446060660679245876) (lf 14564335817) (lf 14564335817)) (node (lf 1007725) (lf 972865489838211084) (lf 1007725) (lf 1007725)) (node (lf 3342673) (lf 120958090969136) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7379454317793767374980) (lf 9060139038) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170899) (lf 1008908577555300382) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353737) (lf 9371972912422530613306) (lf 132506252353737) (lf 132506252353737)) (node (lf 974899) (lf 792721505279934484) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 1144009971924451374) (lf 14161240211) (lf 14161240211)) (node (lf 846779546229620890) (lf 102258474139692) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101272217) (lf 1135039055815114836) (lf 15101272217) (lf 15101272217)) (node (lf 139104664395965) (lf 846764701211131930) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10551816850382935736334) (lf 1135019265344110668) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 175926021652528) (lf 1026916379263418414) (lf 175926021652528) (lf 175926021652528)) (node (lf 1876069) (lf 1022421580158320678) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 990899680899203140) (lf 3457327) (lf 3457327))) (node (node (lf 12550791339) (lf 1135032459349426276) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 963882476215304246) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 8117423153333391573004) (lf 1859755) (lf 1859755)) (node (lf 3277145) (lf 8117450201319434911804) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 118760409858116) (lf 1204359)) (node (lf 97318524510375) (lf 1144052852877934716) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629901) (lf 1080981565829988406) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399366860) (lf 84671925010446) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 112159850864772) (lf 95666437472300) (lf 112159850864772) (lf 112159850864772)) (node (lf 101716973625493) (lf 1135020364117164062) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076821) (lf 8265105227498765598796) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564533) (lf 103364025614356) (lf 7852564533) (lf 7852564533))) (node (node (lf 117657945956486) (lf 113258623778870) (lf 117657945956486) (lf 117657945956486)) (node (lf 8389107765) (lf 112155823800364) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 9372026978707803340900) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 8117450182627737239578) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 117656670355540) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 1135002771931168814) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777063) (lf 15235416144) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473723) (lf 101166076067876) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 8781505959233624260750) (lf 95663149137950) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300559) (lf 1144052852273938486) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718439) (lf 8117360104038119899150) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 125353251864620) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 1135030259721961502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 9371981929517390020684) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023655) (lf 828750302433181718) (lf 2023655) (lf 2023655))) (node (node (lf 12416458905) (lf 138547525812278) (lf 12416458905) (lf 12416458905)) (node (lf 4228243487) (lf 126450682986540) (lf 4228243487) (lf 4228243487)) (node (lf 2089167) (lf 15234924564) (lf 2089167) (lf 2089167)) (node (lf 3326229) (lf 855775199403425830) (lf 3326229) (lf 3326229))) (node (node (lf 1035920284480454790) (lf 139647037456468) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 7896125296833490157620) (lf 5973286981) (lf 5973286981)) (node (lf 16175145191) (lf 6936669403027247153164) (lf 16175145191) (lf 16175145191)) (node (lf 3440973) (lf 107763280150566) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384583) (lf 3441023) (lf 1384583) (lf 1384583)) (node (lf 131953275027624) (lf 5637586974) (lf 131953275027624) (lf 131953275027624)) (node (lf 101553901350691461298454544) (lf 1135009369000935482) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919587536) (lf 120955809267726) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7674638256168252850316) (lf 927837189676056622) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105016045559987) (lf 1080959575597105196) (lf 105016045559987) (lf 105016045559987)) (node (lf 48934106603545) (lf 9372026966613175435342) (lf 48934106603545) (lf 48934106603545)) (node (lf 135255501242552) (lf 101165136543766) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 4093812749) (lf 112159112200268) (lf 4093812749) (lf 4093812749)) (node (lf 17047216314) (lf 1135032458745249836) (lf 17047216314) (lf 17047216314)) (node (lf 123709890961617) (lf 124808529707088) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195173) (lf 936852087324147772) (lf 3195173) (lf 3195173))) (node (node (lf 12416524455) (lf 1080987063388209157) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 9298239976024551850036) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 6936714439023520940044) (lf 909355) (lf 909355)) (node (lf 3473749) (lf 8117423177522647384120) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9597722763) (lf 8926167070) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 1135009369000722462) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 9298239979323086733370) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023669) (lf 882793497827508244) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840614172431630340) (lf 927840488210939956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499771) (lf 117653515976748) (lf 499771) (lf 499771)) (node (lf 1810587) (lf 9298167937122211463254) (lf 1810587) (lf 1810587)) (node (lf 139104597278908) (lf 936836693758705690) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 10551816850382935736334) (lf 113258623828046) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 13624713411) (lf 8486340039101441851438) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 15235072038) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 990900780410830918) (lf 3309873) (lf 3309873))) (node (node (lf 837765199679471754) (lf 1080990363332509798) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344237589254090412032012) (lf 1135019264605519926) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584194661) (lf 8117459182130410602508) (lf 7584194661) (lf 7584194661)) (node (lf 3375457) (lf 114361826410556) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335435) (lf 3457387) (lf 114362497499206) (lf 1335435)) (node (lf 105015240155279) (lf 112155286667294) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 1080987063388209206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211023) (lf 855771899660582926) (lf 7584211023) (lf 7584211023))) (node (node (lf 25840603750411) (lf 8925921324) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 125351037141022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 9298122895628379537484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007221) (lf 107762072190996) (lf 2007221) (lf 2007221))) (node (node (lf 3825410071) (lf 117656670355510) (lf 3825410071) (lf 3825410071)) (node (lf 138551150198964) (lf 1080976068271767596) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980386013) (lf 124805308317708) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 114359544709146) (lf 3211529) (lf 3211529))) (node (node (lf 1026913085091496068) (lf 125353251864660) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630687948871) (lf 8855446057362144362542) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 720654015100207116) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375425) (lf 8117459195324550135844) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 62125695688749) (lf 1135002771930857502) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027448463) (lf 8265060181606887161914) (lf 14027448463) (lf 14027448463)) (node (lf 16040714415) (lf 7010609502809062080526) (lf 16040714415) (lf 16040714415))) (node (node (lf 5435957261) (lf 126452897726508) (lf 5435957261) (lf 5435957261)) (node (lf 3825655861) (lf 1135032458745249822) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 1008919572671791182) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 891800697216483350) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080595987) (lf 102263507550266) (lf 2080595987) (lf 2080595987)) (node (lf 34638576148511) (lf 1008923970718318636) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401323098192) (lf 1022420479572934678) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277079) (lf 846773497706807344) (lf 3277079) (lf 3277079))) (node (node (lf 2751782949) (lf 1035945571099918422) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 9371864822732938641460) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388489) (lf 738678309214519308) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359055) (lf 103365904662576) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384581) (lf 138547525812229) (lf 1384581) (lf 1384581)) (node (lf 131953274978448) (lf 126450682740766) (lf 131953274978448) (lf 131953274978448)) (node (lf 132505178595529) (lf 9298122885732774887482) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367650955440) (lf 82473304375316) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10134659219) (lf 1035923580733145134) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 837768490630152236) (lf 103916399648923) (lf 103916399648923)) (node (lf 103971162662587912732344344) (lf 1026943867054456916) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007675) (lf 8117423158830949711894) (lf 1007675) (lf 1007675))) (node (node (lf 1279072873453092876) (lf 1026932871938015237) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 4228358201) (lf 1135039055815114796) (lf 4228358201) (lf 4228358201)) (node (lf 1013430876934635680) (lf 1859744) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391789) (lf 882809991307231294) (lf 3391789) (lf 3391789))) (node (node (lf 15637749925) (lf 1135030260460388448) (lf 15637749925) (lf 15637749925)) (node (lf 1695947) (lf 1008908577555300406) (lf 1695947) (lf 1695947)) (node (lf 1958125) (lf 8117360102938608271372) (lf 1958125) (lf 1958125)) (node (lf 3408215) (lf 107764488110136) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10403045515) (lf 123154362794014) (lf 10403045515) (lf 10403045515)) (node (lf 33538661720085) (lf 963882476215304222) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 7896134317226884448332) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 990879888884596756) (lf 2023651) (lf 2023651))) (node (node (lf 810731505810817156) (lf 1008905281637974068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570860085) (lf 131948911968300) (lf 68723570860085) (lf 68723570860085)) (node (lf 1728667) (lf 9298239994716249522262) (lf 1728667) (lf 1728667)) (node (lf 1720444884832141422) (lf 10738679834) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 15033704592) (lf 1008919575289135182) (lf 15033704592) (lf 15033704592)) (node (lf 8338874188302428700867) (lf 7896125293534955274286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 11811971120) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 13959954512) (lf 3473717) (lf 3473717))) (node (node (lf 90673421238059478307651620) (lf 1144040757645852677) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 1008919572671742006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501029) (lf 120955675049996) (lf 8389501029) (lf 8389501029)) (node (lf 3490145) (lf 127555966140476) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286739) (lf 3424613) (lf 114361960628286) (lf 286739)) (node (lf 34637904994343) (lf 1135039056553410672) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 123151745450038) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 81373390077966) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 131950321729566) (lf 1155085) (lf 1155085)) (node (lf 103916265447603) (lf 1135019264605519902) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728707) (lf 963882476215369804) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 8117360107336654782484) (lf 1728691) (lf 1728691))) (node (node (lf 47830836371475) (lf 1080962875541815348) (lf 47830836371475) (lf 47830836371475)) (node (lf 499765) (lf 1008908577555300396) (lf 499765) (lf 499765)) (node (lf 53332555767885) (lf 8855473106447699329120) (lf 53332555767885) (lf 53332555767885)) (node (lf 17114783935) (lf 8117396139432208695322) (lf 17114783935) (lf 17114783935))) (node (node (lf 11476967587) (lf 1080977169192976462) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 927837186387722286) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1022425979681292348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473719) (lf 6789149506826970382372) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 120960238452816) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 125351036813342) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920481182758551622) (lf 1135032458745249846) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735119) (lf 1044923084010487822) (lf 8523735119) (lf 8523735119))) (node (node (lf 96216999387275) (lf 113258623778860) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796967) (lf 1026938369496236062) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 9371954907919625748556) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 120956211920916) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 126450682740741) (lf 10268893333) (lf 10268893333)) (node (lf 4228341815) (lf 1008919572671741996) (lf 4228341815) (lf 4228341815)) (node (lf 1843407) (lf 1022431474152505358) (lf 1843407) (lf 1843407)) (node (lf 3195149) (lf 846766900637040676) (lf 3195149) (lf 3195149))) (node (node (lf 56628003282983) (lf 131948912214021) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 9372026949020989390894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 6936642381429482881036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 7231952430489609371686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 7583703085) (lf 1008905279020367902) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 8486430117691059191866) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 107761669537806) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940559) (lf 139646432804869) (lf 14026940559) (lf 14026940559)) (node (lf 12416622745) (lf 1144046255204073502) (lf 12416622745) (lf 12416622745)) (node (lf 14430036119) (lf 8855401038958056620110) (lf 14430036119) (lf 14430036119)) (node (lf 16443580601) (lf 10738647062) (lf 16443580601) (lf 16443580601))) (node (node (lf 102264984453258) (lf 1035930177937129530) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638307647519) (lf 1026943867054456876) (lf 34638307647519) (lf 34638307647519)) (node (lf 1585320401323098192) (lf 124805711134758) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522845) (lf 11812470832) (lf 3522845) (lf 3522845))) (node (node (lf 3825541157) (lf 1144031962022789206) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1144013269855010868) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 882793497290637324) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178833) (lf 108863462883376) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1384601) (lf 95666571690014) (lf 1384601) (lf 1384601)) (node (lf 3691405347) (lf 927843783054671902) (lf 3691405347) (lf 3691405347)) (node (lf 132506252353741) (lf 9371954898024021098554) (lf 132506252353741) (lf 132506252353741)) (node (lf 958515) (lf 84672327663636) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 1135002772535476270) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844221098) (lf 1080962874132037676) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14564384969) (lf 1144039658134208596) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050138345532) (lf 738678310154043418) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 34636696870935) (lf 1080976069681348684) (lf 34636696870935) (lf 34636696870935)) (node (lf 1441185969646010416) (lf 918829986595913774) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892579) (lf 1022413883576811558) (lf 1892579) (lf 1892579)) (node (lf 3359023) (lf 1044939577892864062) (lf 3359023) (lf 3359023))) (node (node (lf 3959791659) (lf 1080989262411497477) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 1144016568389681206) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 7231970430594467725324) (lf 1958091) (lf 1958091)) (node (lf 3178841) (lf 8117423179721670639676) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 8117459212916736180292) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 1144046255808168048) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 139646433132598) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 82472901722126) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174300680324) (lf 138547525812254) (lf 79174300680324) (lf 79174300680324)) (node (lf 103915996995733) (lf 1008919572671741982) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995624981) (lf 1080976068271833164) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 7231970434992514236436) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517546404981246148614) (lf 1144013270325116980) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1024061) (lf 1135009369000722476) (lf 1024061) (lf 1024061)) (node (lf 6510321741) (lf 8855473108646722584676) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 7231979445490303877146) (lf 3195139) (lf 3195139))) (node (node (lf 8338730055520019054755) (lf 1144027563976278094) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 8855364992568851546158) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118798886) (lf 15235268670) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 7010555471708161441828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3539313) (lf 565253) (lf 565253)) (node (lf 8781442908838841073806) (lf 95661135872030) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920480632667160590) (lf 1144040757645852726) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114734831) (lf 8117315068041846112270) (lf 17114734831) (lf 17114734831))) (node (node (lf 927837190414786694) (lf 117656670355500) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 30239992635415) (lf 1026943867054456862) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713690646) (lf 9371972922318135263308) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986798647) (lf 738678309885607958) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780629) (lf 131950455947318) (lf 10805780629) (lf 10805780629)) (node (lf 4228309039) (lf 117653516222508) (lf 4228309039) (lf 4228309039)) (node (lf 17114603727) (lf 1022420479438716948) (lf 17114603727) (lf 17114603727)) (node (lf 3195157) (lf 792724804620124198) (lf 3195157) (lf 3195157))) (node (node (lf 127005338427555) (lf 138547525812308) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 9371783757939645825076) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960348811304) (lf 82472767504396) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3342661) (lf 7231979452087373643814) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 132503030849705) (lf 102258474139678) (lf 132503030849705) (lf 132503030849705)) (node (lf 62128917192781) (lf 1008908577555513402) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 114358739402766) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879587985) (lf 95666437537838) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550665754) (lf 95663149137964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 9298167932724164952142) (lf 1777753) (lf 1777753)) (node (lf 135256306679992) (lf 8117360108436166410262) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 4093861901) (lf 1144016568860000314) (lf 4093861901) (lf 4093861901)) (node (lf 140200551866543) (lf 1144037459110920236) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101272273) (lf 124807321747518) (lf 15101272273) (lf 15101272273)) (node (lf 3473695) (lf 990893083829436472) (lf 3473695) (lf 3473695))) (node (node (lf 7046897705) (lf 1035951066443415557) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 9371954894725486215220) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 990879888347725836) (lf 893003) (lf 893003)) (node (lf 3375445) (lf 127555160834096) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006739467) (lf 102263507337246) (lf 1006739467) (lf 1006739467)) (node (lf 12550824099) (lf 1026922976333217822) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 8855473085556978401338) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 828750302298963988) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 98964972421172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 112155286749228) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008925627905540248) (lf 1144046255204073556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104127525053) (lf 855771900465889306) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1288063580369010710) (lf 1144026464464650316) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1597507) (lf 1080959575597170734) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1022424878693253158) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506479) (lf 13154648132) (lf 3506479) (lf 3506479))) (node (node (lf 11745452171) (lf 1144039658604183652) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140365) (lf 1008918473160097846) (lf 51132727140365) (lf 51132727140365)) (node (lf 1663147) (lf 104463000387596) (lf 1663147) (lf 1663147)) (node (lf 3293529) (lf 107764756545596) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 120959433146436) (lf 1335431)) (node (lf 105015240155307) (lf 95660598984734) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898132676) (lf 1135024762163740726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 747685508603494414) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 95666571690028) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 1144027563506122782) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 8412679180088710447180) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 104463537258516) (lf 7852433461) (lf 7852433461))) (node (node (lf 117657878806662) (lf 113258757996598) (lf 117657878806662) (lf 117657878806662)) (node (lf 8389107757) (lf 963882476215304236) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 9298240003512342544486) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 8117459189826991996954) (lf 3547567) (lf 3547567))) (node (node (lf 88253503491431971867082756) (lf 117656804573268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687899719) (lf 1144009971320127534) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288167) (lf 15235481688) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506491) (lf 103365099356196) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1613957) (lf 3539315) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 963865983540641822) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 7600977394952135344186) (lf 14027448519) (lf 14027448519)) (node (lf 16040911055) (lf 96766553096206) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473615) (lf 125353386082348) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407757334) (lf 1144037459110920222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384967) (lf 9298239989218691383372) (lf 14564384967) (lf 14564384967)) (node (lf 2023639) (lf 846764700942696470) (lf 2023639) (lf 2023639))) (node (node (lf 14563942553) (lf 139646903238710) (lf 14563942553) (lf 14563942553)) (node (lf 8523341871) (lf 131948912214060) (lf 8523341871) (lf 8523341871)) (node (lf 139653010866382) (lf 124805308399638) (lf 139653010866382) (lf 139653010866382)) (node (lf 3162391) (lf 990883188224786470) (lf 3162391) (lf 3162391))) (node (node (lf 1035923583082487942) (lf 1008923973201428566) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 8265060178308352278580) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 7010456379322219577356) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457357) (lf 8117504232420335550502) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646727) (lf 3473791) (lf 1646727) (lf 1646727)) (node (lf 1080961229026295952) (lf 117653515976734) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 101553901350691461164236816) (lf 1144016568389894202) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919587504) (lf 127552879132686) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1204243) (lf 95666437783598) (lf 1204243) (lf 1204243)) (node (lf 105016045559979) (lf 1135002771930857516) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348761) (lf 1008923970718318676) (lf 53332287348761) (lf 53332287348761)) (node (lf 134155989614776) (lf 7010609507207108591638) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 6241296397) (lf 112159246417996) (lf 6241296397) (lf 6241296397)) (node (lf 139650796044462) (lf 1144039658134208556) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890961569) (lf 124809066578008) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227943) (lf 972880884343177276) (lf 3227943) (lf 3227943))) (node (node (lf 15637749927) (lf 1080987064797626464) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 9372026952319524274228) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 7231862344203410636812) (lf 811051) (lf 811051)) (node (lf 3490133) (lf 8560145035292481929272) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10403029131) (lf 9060384798) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 1144016568389681182) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609906966672) (lf 9372026955618059157562) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007267) (lf 891800697082265620) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190675) (lf 927840488345157684) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107771) (lf 123151745204268) (lf 8389107771) (lf 8389107771)) (node (lf 14832787611) (lf 9298185951520720978006) (lf 14832787611) (lf 14832787611)) (node (lf 139104060407996) (lf 972865490777735194) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10805772432) (lf 113258758045774) (lf 10805772432) (lf 10805772432)) (node (lf 14161584323) (lf 9371783754641110941742) (lf 14161584323) (lf 14161584323)) (node (lf 107598382910851810972958756) (lf 1022421580829409328) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326257) (lf 13288865862) (lf 3326257) (lf 3326257))) (node (node (lf 24741897609229) (lf 1135033558256893957) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 1144026463994478646) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389533805) (lf 8117504218126684389388) (lf 8389533805) (lf 8389533805)) (node (lf 3408225) (lf 8117540273311982485564) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597579) (lf 3506539) (lf 8117540278809540624454) (lf 1597579)) (node (lf 131404458762415) (lf 113254932512798) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854107422429315212) (lf 1135030259721961526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 882793497424855054) (lf 7584210991) (lf 7584210991))) (node (node (lf 43433863667727) (lf 102263507337260) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759956) (lf 131948912214046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 9371909871923351961676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549861) (lf 8117459186528457113620) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893719) (lf 123154228576310) (lf 5972893719) (lf 5972893719)) (node (lf 16912982202) (lf 1135019264605519916) (lf 16912982202) (lf 16912982202)) (node (lf 16980353229) (lf 15234859020) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 118757591285786) (lf 3227913) (lf 3227913))) (node (node (lf 8412526037914533249156) (lf 125351037140999) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 9298167915131978907694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 8117206980551277395980) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408193) (lf 120957285662756) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 3288719401) (lf 1144009971319816222) (lf 3288719401) (lf 3288719401)) (node (lf 13893198023) (lf 8486421110491804434490) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 103363622961166) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 131950321729580) (lf 5436219409) (lf 5436219409)) (node (lf 31339772813353) (lf 1144039658134208542) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134471) (lf 1080977167783460942) (lf 14430134471) (lf 14430134471)) (node (lf 16577798361) (lf 936836693490270230) (lf 16577798361) (lf 16577798361))) (node (node (lf 2080595979) (lf 1008908580172857402) (lf 2080595979) (lf 2080595979)) (node (lf 69823216705591) (lf 1026938369496236076) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401323098192) (lf 1022421579084578838) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293463) (lf 855780696961564720) (lf 3293463) (lf 3293463))) (node (node (lf 3288670247) (lf 1080981567373705302) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 8265069185507607035956) (lf 13490512069) (lf 13490512069)) (node (lf 15638241481) (lf 747685508469276684) (lf 15638241481) (lf 15638241481)) (node (lf 3440975) (lf 7231979457584931782704) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646725) (lf 139647037456389) (lf 1646725) (lf 1646725)) (node (lf 1466419) (lf 131948911968286) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 9371909862027747311674) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085497268139327664) (lf 720660612706942996) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403094675) (lf 1035923580867362862) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 918833285130780716) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691760790363645214744) (lf 1035951066443415636) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2072701) (lf 104463671476246) (lf 2072701) (lf 2072701))) (node (node (lf 1279072875734843412) (lf 1026932874152804428) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 4228358193) (lf 1144046255204073516) (lf 4228358193) (lf 4228358193)) (node (lf 827491) (lf 1022408385884373028) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 891817190561988670) (lf 3440941) (lf 3440941))) (node (node (lf 12416589993) (lf 1144037459580928096) (lf 12416589993) (lf 12416589993)) (node (lf 1663171) (lf 1026922976333217846) (lf 1663171) (lf 1663171)) (node (lf 1941731) (lf 96766418878476) (lf 1941731) (lf 1941731)) (node (lf 3424599) (lf 120958627840056) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11476787339) (lf 125353251864606) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 1008918473160097822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 8412643151291691417676) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 1044923084413141012) (lf 2023635) (lf 2023635))) (node (node (lf 98966046916740) (lf 1026919680013271092) (lf 98966046916740) (lf 98966046916740)) (node (lf 4094124077) (lf 138546787041324) (lf 4094124077) (lf 4094124077)) (node (lf 1663131) (lf 9372026971011221946454) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529086) (lf 90170288537626) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123156108083344) (lf 1026933971449659397) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 8265060175009817395246) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 15235153968) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 990910676015480920) (lf 3522869) (lf 3522869))) (node (node (lf 90673421238059478307651596) (lf 1144040758115811430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 1026933971449659446) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 127552744914956) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 8117450202418946539582) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p30990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b23aac7550e39463e82d87828e43138c02687210fd9462e8c5871ea31b1fac8c5c8390f9527c64f789f100d94626063806ca30f41041b35185827201b28c1c11d024a12b28c0c48106f60e8a8bfc5110a8545f6068817f00d211e28bdc30f1eb143ce31d90f2a2f31ae431a870aa2ef1b7419f87fca2931ac48a45131a2621c2a8bac83b0fbd11de3548476a2e71ffc3e151718272077c8b7c0d300d945b63d38798a2d71e1c8b4c82b1021430636e833f2181459e315809f047608428b2c6dd04ca0cf416643a18742167a8b1c84f0f1e458636d86ff0cda0b328afd0711081457636e83272181456e1ce8d92a2b343942f8515782f63572869c5fb21a5455642287f6a22b445442151538fea150a3dec8510f79431e2b090c6a2a30ce4894514f8d4e188437e514d818a02aa8a5c5eb0d06140a8a4c1090571451e1ce858ca28b05ec7c1514382f63d6a8a0c5ab0c8544fe044838107f544f6428879ca27718a488d513988b2111289bc30d04760daa875c3cb00d940d60be82ed206a09bc87551358e4201320bec5ef03e207cc0be478d8fe61e32899c60d0ca944c634082e6a25f186c37e512d903a176a880c3dd220144ae084809f02e544a636c86a90e01449e24380268e231c44421512588961912891c68d0e331c6442086e2a24307b42f8511f8d020bba87fd0ff0fbd44763ce836aa2371b6c381511983e60514176511780ca01a40bc51158e221fdc2a151138c4e1c0a888c6d90c0a0c3411d86e7221f0dac886c843108a1e7a3fec6ab0e011c5638a87fca217039408b51098c36441e35586fc84b31344256425584b2018c12a51058c0643f2881c6290db61aac1a486fea20318c42f850ff9076215287ec6db0dc243ee3b890f98db61a9c87bc6210dfd43d62b085908dd7180c34786eaa1e70d3c38550f183ae07442c050ef8ace15ac0d948198e3220642ed481b8bb6083c40d88450ed143b62ed884110a22062875c27107c20f7c01350e9848e190a873d0cb10a943962b4856b004d401e2269006a1c71aa437e50e190921ede41587b6a1bf148437bc6130ded43762fd844b07ae02241fc50db9086211441350d9a07e209286bc61b21ab1b6c37f50d3848e1912868c5650d3e183c2c050cf83da08c23b8d0bb109d1c5e38b8770a1871b6c0f290c2a19b1dac865c83b101d43260f2823d041d411e82385daa18f0e742c850c5902220ac3f050c3866e08ec38290b9041d430613282cca17f11fc25546fd8db61bf285ec0af0186031479f50bb90a221023b6c82b0ed942e63b6882b10ad42de0d8863903691c864118720a16b0dcc1d242a5806a07440c2819e85370a6c33d82a4a167033c0c050b1808e074c10d81b0a15f038c0708688a15b09a417350ab80661a7408050a98aa6196a7bcc4b309721a227b9d0a91ee60ebc7bc50a987620ee47b850a7806604c403644c58b320f1426250a58ace166c2f850a3830a0672850c69d053d427e024837907b20e8a21fc43f20620ea41d3843706e6105a818c3bf0782105a21fc43f2061131602384c481f3037c07c509d828e0b9484dc4ff0be142661ed85f0898b06d401283a6897f131425f8688a12f04d40bb509580920f140364f859f0a19047be50938ace1ae434450918d3a0a8a847c291059142360648176811f00c40474755907e1d52843c047210d42260e89088a11704d40bf5089808e06140da5087836a003c0365085808e074c0db446388c601b23c8c791108a1d2a841c19506221c4a840c60f0d3e1bca83fc6db0d560d2c382507d879e01b283dc5cb0dd241e642087190f1e20c416685d70ce5172e2e585d10ce60b3441a883b0f2541de06e80fe88ef1b6c1a2847720911c4e28a83810d2602242af8579100e1c4c3af87b520b217641fd507580c213ba839c3df074941c6428878e88ef417437f447188e2019423b4b5996b22b02837c4490a8541b611d903aa0b3181c82c50538abe1a543009052a0d70af41b4506984d20a8a29ec4d10a79419e2b2857ea0cb178c37c50638e7620e4395506187b6140a82bc61307b61be433c8502a0931b6c1a2814105fe079c1684cd190b60dac3d2c7170f4932c61e486cc96b341245ac4bd1a07e1fd25accd1917a2334468b86990de627d43098cb116b23d6c0448deb01920252824c30b16b133e6084816e99a31b6c8248cf910821c644278cd099f31b6c288830f20c131be348860506261b8a5e8cd192092346436d8cf918de415c38c879d10822f4468b851105e24186373860516b12f46178831917a20da415e8c2aa0af213c82b8d18a0bf1b6c38087030cc21724371504b859e199c82550518db6050428890510e32210437286610cce1c04167905d90a6416e4228790a0a31b6c3c7884f059e19b43804cf98db641443c8871119f141660448200a0af1b6c668505584c60b32829c1950af141460a082f105a2079c5ac504f8a0e4136224853ca0970b442e886e2a0930d2c61547c78e5220f43e35047908a206a822c373077e1a6c1c65043847618a419b83670dfe41063ce903f90a2213a81ec605062e1b9a81dc30b06d540e638a8858a06f02246e150358a061a1c1764cf98db6214c668c7010e061aa43138cf90a623342819c507093505f628184870912009a0bdc17b00c205f2818c379075540be1eb839d084d40b6030806704b9) (ReplayFast.packedGroup 6 0x157c31286af03563e1c15985a90f16163c3d38814a38f1acc1a88702a38b07a48ae46e58db21b9282ac1e920a945967748dbf029239aa800c0372372003400590010d6618bc381909d22c9400680089eea3870b648b2c033006243ea8b1ce810292374a7cac5b50d6a3e5287dce811ba6052477e50f78c62117c32d50bb8b6a402e3168656a003016402e8253006a23ac464823b032a3e4a7a0c6e32176458a699d00b0ade40023e0c82b0f8120d619b832d11a11e8e6e181491dd91c6638c878e8ed721343d283668b231b6487d86e2896b12d43444491834a08b20fbc1f70cfa179434286770b2216d44fc85a9006e46e44f6855f006600d43b588c512661abc3d18809121a0a8436589ad09163d044a5448b8d2618042af86dd1f4e09943c7879310a220ec40188350ae619cc248848b1a653d06499867d0d06016c006804f1b7a43cc509888d02221b6c69b91970212270a404c1951011203e0ca880e83ef07dc6dec05b00b205da4edc2730d11207613482f104be252c36e81e906760b320fbc037237227b43b588c50c6616442d4803503ee24cc4ed8809121a20746de894b064e3e6a6dec033006a09a415086c10f463ca240ec037237227b42c885a90ed623140fb893300b2017402d85b500be421c30086330abe207432d90f712963e9c3c78851100645942ba481d806e46e44f685910b521dac46281f71266202448689db0c0216d44fc855f1b7a2072773c6b306a936f60198031006a09a415182d91b7a39a40a48ee6901318042af8695060a098415e857504fe2024415877c93b718042af868b0d3a15d44868809060a098415e882b0efa09fa2b8c32305cd07de3b588c50c6616442da89f90b5200dc8dc89ed00b60164019803500ba017c0ca890d0d3a24cc84381f70cb6470c150825f0d0209a4368894b0dba3e9c3c7879310a220ec40187f5106a24cc3578601006200dc4ed85711e8207e46e349db899e111c2af85730ce6153c4ed8547091a26b28e1c8c5032a243434e89330b521b2c36086af118a06544868601006643dc4a586dd05e609947d3878f0f26214441d8803106a26b42af86930ae619cc23e849109161a241438e90a3830c7c15150f780b2002c02781ed045e17c421a80aa83ef16442da89f9006e46e44f6876b118a0654486869d12661abc30086330abe00cc01a81f705421a0413487a312961b747d387990f4e216c40e870b21ee284a40ec8c51266252c7d38795105620740f386dd0c66085c2f883d50bb6188c1ee898a83ef0654486869d126627e42d482bb0d821e8c0fb91658d2626b23d1c32506661c2c50941f7832a2434300855f1ed208dc499805b001a013c10b85f1111a04441ea81f71296079c17991651d5e0d920fbc6af006600c401a826921e60a8c3448a1305e211f436d862106ca1e8c3d0882b1076204440e88350b1e176c33981f7055e36aa7d3c1e705e64572407c6950abe180411d81e5060a15d40fe880710761d7a3efc58f232a0b323b5c5910b6a27e447386250b5200dc8dc89ed0abe3e9c49986af0356163c407883b0ed6231411d87dea37f098415e82b2a37b17a432d51a98eda1e527d3c3371f4e1acc50945918b2200d46b28591006e46e44f68d910ade366a7f0d1a900993f7610c821d05dd3eae318845f0ca93e9e192833714261c0e317870a8b2324cc2c8803723721c0c4f64f87806a00dc7c38fab0ade3e9a7cac62d0b411c0e34e890d00b600d401b805d057a0b247f08f950ade3f722c8c037237227b402d8059001a013c2c88a130d6618bc36686550a9e22340bf893302221c0c084853313853abe838879c8e0700d401b8ec51d7615bc75745918b22262c3188655088e117c22c89db12d61c0c35286b50d6e27e44e186210dfa213c42887f5135a46ce283853c9f6b157c01a80371f16163c2b78fb48fbf079410747038b22262c318865508be1b34298805b00be13ba2c8c70313b6189c36d8037237227b42af91b30c5a18cc4fc88e70d4e0cdc382885710aa20ac41d88110fbe164436684e5237a470a2c8d1c1126606ac2c851b38e06276c31386db0caa111c233896b07ae46fc21387bf0f8620ec3ff87df10b2470c36686a523661c128e1c4cf09ca270c4d686a9217d46fe1c991c10d9a167c27291bea3831ad435b91bf93f246f61ce89c28e07108c29c91bd0c661c0c32a51bd884614e438191b70cbd1c0e02c805f0e0611ca8dcc565237146ee407883b0f7d1c0e4ed84591316111c1ed8702a3731a6c2dd857ea36f016402e8252a36b0bc41b551b3866624ca381c6270db600c401b841f2366453c38186fd13f20cdc35285670b6a18b42d088e70cae08542f851b38a0a454e427885122a5462e41588088eab18842c6471f90721c7c026445588aa462c0264197809a1d540cb51b1900e20ec42341b3843606ca4e6d191139a1b428d7c7e70e6f20f439b51ad89da01b24e6c135139920ce42288330ce546ae21284a912f11cbe41f872ea3531c9c38e51a781b204328d2c12d0221468e237806ca34331e48cfc32718691e1641d878495d30c1c1858ae8a33b1a548cdc83b106a19ca3f5c8390fd51ca641e8728a3330cb41998be4a32f1a9c31084cd07261c14873858ca32b45a43ca50c58d5a12ac862858ca3271f24393c83f0e4d464609b89cd819e01b24e5c9cb139a)) (q (ReplayFast.packedGroup 6 0x76c76c50b98c52027c83f90b90425429634d85bb0d99421e300819503f90e8635b86310ace16d41d04f9b8c4a1a9c3824f9587ae112421546d79c8608247d9457f8d3632c42bf46d58daa19d436b4f899e8215727c3c13703013d0627591ac9e2b1a0433d8ed98d9a1b3c09c82c89c3f39e470084251ced36f66e28e7302ae3d926b1ce111b3a05247004d339c3e3aec0b28ef09a5f3be476181651c49274674d8f15029237c24e3c63108b2196a4dbc63108c2196a4bdc6310b86117432a491f913a225419d889e9023158431286af102121ee28b89188fbf22ec44e8895113e158431286af035607a43ef484f83d21c661a187189087455442148118356163a38cc6290e071b647a046ff9276144c49e46e38d1a17f4280c6d90dc510a62b38f9486cb1acc38141f786ca18cc0fb86d9006e46e421488110a021c644a188b503ce0cb449286ab21821e643d3885b21f21bfc4f286270ace16d435a85a12176260432a859f042a10c4852471983ee14041b28429006e46e42fe868d109e1c643c7c333065a244238cc8110db217f434686e3108221443c78035006e16447cd87190b6a34ca427c8110db21b8c42088510f1e00dc8dc83250b221c642b386b51ac51c664088f8911763e9c4a2450183ee10a440880372372016c02c8031006a14043598703064a1c644a18925116a3e9c3c788510f3a14a40bf884e8e3307dc21485010d661c0c19288110db2016c02c8031006a17f434687190a7205fc371884110862144422878f0f3e21ec427889f10c209940a082ce90f700c401a889d109f3cb41b581f91ba5204618682f7113d1c660fb8365085200dc8dc8d2f0e32140435987031022213c006805b009e0444008805f10f61a146b185290a6a14cc4e883a312f626dc1ce8109063e3b6243dc69d006600d48e0484f8a5221ea408c529123d140636c80372372253c4f788c9126e0bdc2fe868d0a011c6636c88ff11e222642fe868d05ee23bc280c7191f4d10a6697836503ee00dc8dc8033006a3e1c89184290a021a7413482a1057636f440886d9006600c401a8925116a0ccc7cd8e971bde07e40ab8367221a40f2408c81106660ce443548118db21a342fe86e3108621143cf8031006a00dc7cd8def0b220d9c69981f9102115c636c85fd0d1a1b8c42188450f3e0da2280c1f706ca34bc89184291f0e00dc8dc88ff0bfa1a3428086b512064734477450183ee0d946979123085207b47c386d9006e46e447f868d0bfa1b8c4208851109e14042b8805b00ba19ec47782c906661b3c87c85b51205140619290f91206159c6b1442983da3e1c31986d9006e46e402d8059006600d402e805f121e27bc34e8269054217f43468dbd0a0219f435a86b70d8217c484389ff138e19541ea8235088e26cc04b84350a2e263c3748623073a21243e084288a0307b413482ef126e1a7402d8059112205dc1988d4f0be214043444dbda27a36f48e151238d6643ca877c77d0ec320ac3b04d2f80b609d402e82c903ee0c241918d2e9e5f0ccc44e4d638c6616d42d0821b217534be0198035106b3e5c74a827b1fa11d9e01880370ecd20462da88ba8ecf119c210436583ee00dc8dc876706ca19f42b383510e063cbc41a8d8e86cb1d9c33e856703ee00dc8dc8033006234bc40883650e0636f46b188cd227a0b64800cd2b1a3a3ed60a48d429f0f0bc4186913d1131358e027805d21de159c02c91d51aea06ac12988bb04763522697c7670ace07dc01b91b9239e19dc33e805b04ea017416486d1006e46e42b38f870e06358c18491c31a5d358e02d80590aa205fa697c033006a34bc6b1827b1b011d9e0fb8037237240043b38fb50df6013c007805d106a06c41a98f951f66448c46c88d111ba17f434682f70b21448e89182f7128a06ac48851238c521b647c486ab03561bfc4f2884f0bfa448a7dac767006e46e4027800f00ba06c47ca881190220ccc19b88ce9023013c02e800f0362204446c88dd119a17f4346913d05e21642408c6d9006600d4408890312521a74134913d0d560a8417882bb208622ea408c629006600d435390f9109e215c428882b0f3a20447da869d04d244f415082f105760da27dac8ff11de06ac7da513d806600d47d7c69d20d13e26492868d23951d9e3b3804f00ba003c0d88f95006e46e48e38f2f809e017400781b1006a00dc49b88eb13de27fc1a9894f065e157c31286af03563ebc7c482f703d215bc8ae91950b1d1d9e027805d001e06c47ca805b00b23cbc8e48365806600d449b88eb121e27fc197869d04d218940d582a305420bc415d88c903ca08ec1078365227a1d9a797c04f00ba003c0d88f951e5e1acc3818033006a475c466869d04d2470c15151d7809e017400781b11f2a01648ea825323ae22ec11d8f46a3af06ac79c51d580b200cc018803500ba23bc34e826905460b64129889d0476474e7758e6d02923702797c04f00ba003c0d88059126e23ac4ff81ab04a6232411d8f2ea00307dc01b91b9009e003c02e81b11f2a40048e7c6910612473c18486910db20cdc31491cb0d560af437f91d1a0820da28e7c8d9119e23742fe91cd866616428e5c925125217f42c85001809e017400781b11f2a00dc8dc805b00b240047c391c98a5205fa7c3c05b04ea0174164804f001e06c449b88eb13de27fc1978261057a) (ReplayFast.packedGroup 6 0xc3c1b451f19856453c42d87a510b21c5460e82bb0a62300419c836905e20c3c61886990dea4154282906f17e547be2998c15185614d460083a9073a05ec7bb51ed95fa30cc60a86ad0c42297c19c90d510ae45a43e086db0ac230041ce83d70a3a43d421788170dea069404b809f03ce2dbc5f1822f063240b48f5c1df059147a6118823303d606d28f3c13101f9478e0f682e6a3973bcc2548ef6a17301f405850218bfe42e25ccd0210a4e2e62861c6050dd12e666159021173213b403386d50b8e1a6c36886b3186618842d490c3182a1ab42b08a5f180220f4865885506724352810d1cb182a307461590211866453c42c871523c630c434c904320aa1bc45f9860f184a302c1c8850723cb0e0480b51e39856302c862d14f10b21c5486250218a6a472c60a8c1d173230ac60083a9073a302c2688f77026e40828f0c3812067134423f86932065472e5cc90c38d6e019c27486d521861b428e1c5050a36472c3704b99973230ac29285290a4e30546198c01229e0e748e191d4a3bf1a7c30791dd8a3a1bc28edc6130de1475e03e80aaa3ab1ab442b885522d245d43aa84ab0b52133c36a4b99a3ae30545cc8c1d1856476c61886990a6a41546198bf3229e216438a90430de217cc30791d51849476e29a8c331856453c42c871523b3305460e8c0b218b134486251d78a622e628eacc15183a302c27784d108fe141c36a85a907021a4c2b9849b209f1f5c4054b99983a30ac6008b99186614dc8a7885310b21c4438a904ea35b180c370504f8d6e302c8d68c310d321b4482a84cf209e2fca8d6c68f0a121b842fe8c250d361b442678540a0ab184c28f86f0973314cc6158c01182a0e741d486230d663ddc5cc817f0b52018c82a4831889220c28d3c1e906061ba48af82d0a32f031c057517f81a205e28bdc71522fd14f6284853ca28f07640d1512d8d321b3a895c1e10b8d43260728110a18b14242a050c38d36171a85cc3810ae5423e2fe86e8a0f71efc8ba84aaa0ab43142e35051818a02ba386c1e5102d026604c870ca0970dcc1d3470d8e1a1c3a821c5051816247e26885408fbf247c3ef503d8db6465a817c33122553e6e36c907a8b9b010c8d645cb8b9a172a428c6d92095211636d9042907f0d1c85c457f8aca15fa41ec6ad228d20ee288917a907318a4861443f809210fa389c6070e2520de18190509063188c8174433880210ca3e1c5610f8520ae36d8f9a90531b7482a4823807a469a3aac5610ea906ce02381b290431b6481e481f8c3e43223fec6db0ff920160ed908e8fff032c12e42d18dba0b422b9c55f0ae516362b0858c870700bc1c1408b8052022a087c03d021d043601e810c821700f408540f5805603d2050c03b0141029601d80a4814700ec05141ad807e06b21c2c02f07090e7e020839e8e031b6c380458f8ac2163a3aec8450eb91f4642287d08fb72114402472590a21c923d8c8510fb51e0642887808e9321443a447ad90461eb23acc8230eb11cb6411872c8f57208c3d847a790721eaa3abc8390ead1cee41c873a8e6320e4398478b8f4e1e2a3bfc7a70efd1d963d387648ea71e9c3a947478f4e1d1a3f1c7ff0fc51f5e3ff87d68f731ffc3dc47518ffe1d423a2c7ff0e89205e415912c900f20ac414477b90761dea3e9c83b0fa51ebe41d88068f371e6c3d747f38f36205a3f8c79b0fe11f363cd87cc8eeb1fcc3ba4009907e00223d4c83f0f511c3641e870c8ce720dc3394725906219ca2edc8210bb51c8e40f85da809b1c94026471d8e46013238dc71d00991c3e38d804c80131c3c00447998f321e9c42d90d4a2271b6c88942cd8dba0b32167c6dd059d0b4e36e82d28dc31b6437046e98db21ba2373c6d90dcd15d62af85748aef157c2bb45798abe15e2841c607210510c60248430a34b01148d2514d808645324e3c60d138d1d9e3068766a30301248c050b7808e42da8e7c0cb011d43c62b290f0a16b012485a510b808a442a871c62721c5428e0e890a2898b075c26240f9806603e28e6c077011d06c602381b0836b011c0da41b9808e06e21d3c049074d0eae02483aa874b01241d243a380920e8a1d4c049075106de02381b6833b00d40ce50578a3e415a049c031012502460188090831f15ac0c7437d8ad20df207fc03301fd03ee01980fa815b010c05640b1808602c22d3c5670b4d41de0199076822701140894117808a045a08ac045022902be02180ae8153010c05440ab808602aa04ac031012903f601980fc822301140884101806604022c0c5650b0116162b285848b4b159c2d245a38ace168a2d0c5670b41167e2b3859e833700d40cd41a3806a068a0cfc035033d068601a81a0871700dc1c54389806e0e221c7c037071d0e3601b838c872300dc1c84c6f8db231ba2c1c5650b05161e2b28586886b010c21a51b98c1246e2822c037208943162b0869b0da2133c8e190c4a397180c5f951c987ba1112386c70d0011470e23f8c0a97331b542a884ee94772e640848a3aa35b02a403f9073810217c281cd0390486091c56b5039974a08ec5ae44859b5639640a48eaa890717b40f981f10d12120c2428026886710cc2a584728f8718842c747058db6189c215870520721f0a21ac0c7086a46b2218c43120e5470633b867d0d9946b604080aaa32b010c023822ea2ab1a6c2b285810d9e))) (q (q (ReplayFast.packedGroup 6 0x1124620485185ee2142943c06101f54a16940843ea507065434a8574a5030d2c3fe527f869a1c0293ec34d227549ee34786e4a4f31a8437952778d321b4293ac19504fd49ce1c08578a4e3180c3028b1c947705c40b781091476027c663526f977211245e0526d861241aa935d0f3173a06940d585a71a0d49a616e8688a4cb49947b45267861e3d6a932c2d91df9498e0d59148a4c31a3c301925f8dc249763b887008907120c176525b8d7a1a22926c69b14bd1f76348860524991f4624f87d10fb9496630286e0a4af1a443478bc498571a446154b8fa0fe49543148b8ea4ab189c83f525382120e74258525184d20bb2927c1ab041d45ae8b582b2a49b0c4c374524b867a31da386c62b0e1949262f985f0a48f16a42d05245862a1a443724211813e18ac108524384ca45227cac09f0c563e52920c1090d62096623f8258a47f0994167523d825a045291dc61103391dfe3bf8672a47307540db523780c6019c0bc51318c7607b48985159828a050c1729158a46b01940bf523380c211ea918c141059d48be134829ea45b04a4088522b8c220e32914c3190df1489e187868f0a2e1b92912c2f303ce0b42911c63d0be1488623f849aa43f1aa4268921d8e02486e5e88540a4270b641aa4837868a20da908c2690d1147de34784d1241e1b928ecc1ed06b1455642987110dc143fe2fe868d0dc1431603f80b09e2b01e40474a5f8d6a297a60ac84b02c31d140b047f78d1e1aa426887f698170ce48894b6f8d121ece1bb8388887f1ecc293843f16de30743d9843f0d161a6c6058c250a1217f4370884b0e2a14c448f8c14887f1ecc293843e9803181418685008fab4174380443f887e1ecc31b85310a6a1f5461947f78fee15025f9d0ff09591f566058c1d182a134435486b5180230c482a8bf30a0e1f54612860f210216cc2c0912d05224552600cc150d52302c60e868f0a1247643fbc7f70fea1c4481f86e10b921bf25d5c17b1ed11f561c085ff0d2611fc24d87d50f9e462c3d88573095616a41c9859e94bf16cc3de47b398023c5461987b314be2dbe34c8c3094bf297c5b78c1d0a4a2eaa5f1c3150a012eae52f8b6f183a305487188530e22302c34586790d3a1a6c61285fd0dc2144c9098bf296df302c31385090d1619ec34e869b175630942fe86e11082212c81f874522360c941a2834d17c62dbc0f682e705de0bc409d80f302bd1ef62cf85a50bba18e4878921103611ece6008f151866189c36d87b30a4a30548718857218a30c482a851d23be2fcc37a8c2507ae17fc2af881715fa079c3de8be2a18b300478a8c330f66149460a90e310a61c4421f90c50b6630942fe868d061e1402862cc011e2a30cc3d98525182a438c42d87a5087e1ad452f91f70d9d1ece21f86b518023c5461986270ace297c60e853709021a248628c25243630c482a8bf30f66302a90dcc2514be17f43468339061e444c90cc7710a01431635a85b30d9a12dc2cf85a50bba18e487890c48f7b0c645d5908318151ece2ff844907ae141c349838107e61ed43d987af0f7a15cc7ca84270b52027c1c98b6f0c72167a90bc18903354856079831509461ba43ebc7d71095484e5d58c0b07b6146c281813b0a2e03cc18a86e910961d140af5211830a160278ac533182a14a460e8f150d161a6434d8c0b1862309426885090bfa4842906c37307453c5629485331e2945ee8bd884a9e2b10fc78a8c251802305460e920d18621a342fe8c0b09a21424908c6e1241f212c38a8540a41b41545f9844907ae302c905c5ff09a21a4c23f85070702126c1f987b70fa9469e0a091a69e2b1ae42d98f1524161b32290c52123b5482e31a86b907860f442cf4f158c6a1ae42d986cf0b3e16840ea83a306f60dcc849858505123c52904c1ef014e08c2903c2d506a948167be8f77084a38a28f6c1d7036143160c681b0a03b42bc14580fc98570c543744b9987061e6c026443fa03a149c6158c010c4640748628c15087e30c45cc856109d614a434c8c3320aa453c28e8bf310ae1bc48b485dd0bc617cc41e85a923da1b52821c60f0d3e1bc280ed01d183a30ac8628c15087e30c45cc806900ca1a6429a905518662fcc8a788590e2a410c0bf850f1f0540768628c15087e30c45cc8c2b180214dc1ce8c01183a1a64359905517e611c4224901d23870f0c1e286cca18b1494298843f18622e646008c1d0d6e1a642738c0b0d9a0f3c2df83cb184a41545f984490702404a21fd0c50a4e30ac9028c15218a30041ce8c0b185614a4619914f10a61c4434791c30a2e1b8481185f30c0610fc5f952058a4a43168628c0aa4070c3c37352019f023ddc2548ec6a18b48046158c1d2406305429a90c5186548066158c1d240630543568b99180214dc1ce86b32402302c26885090d1e11fc25586e10e221f72901cb9918561adc605868f240214243708841207e14cc8a78c32a40317cc2fe8c250aff16fc2bf43878c220e1c83351ff80fa02a28fec699225a0f4436851fb81ca47e60958110a3df008c1d24b99a3de2e6461585250a5230cc8a7885b0f4a149c8fc8c310d32147482a86f117e617742f185f323d947e661982bb23ea297a8f8c1e30b8d47be5cc82bb1856297c60e91ef1866453c42c885b0e2a1e948f88c1523ee30c434c90430dea0bc419c8368a3ef0aec8fac33923e7) (ReplayFast.packedGroup 6 0x179c20d44198842178420c52e5882a10142f852e384de07c417652e1825e03ea204c57b08120e2a3d4c64d0c8e17c22b6c7a9070a15b40d152df852a03f2960c3cb0c1a4b0296ec6a30b0d1c7638e877504994b6e19b8329065e2f9a96cc31f1eb54b5e1e783cd00d601a416492d58d3a1b32969c40d08f54b460668478800f042c00381ac97132e242688b86a59f0f141d452cda0e21e741b452cb80d6018c23c52c981ca4692963c0c91f0d2f8e2fb869117c54b160e3802d007a047489a52c387b61072960c57b07154afe0758688a57b155427752bb83a206c295cc69b0b014ade06f80faa56b15f41c652b380ee0242957c373179216cc1c652ad86e60e22953c075018202aa8b0d03f20e24582952c79f0f3a416c81f9160902f1b74334866f902e1e5442b91608cd319a433792a3a1aa4a8682e82cca52f07640cf528583b60672938c26104ff0af413f52618d1e14243725257819e422a875c03721d549263548700a46b46c42b9466d8cda0b3290ac0b71e85476603980a2a0d702e470c504b818a08742e64e1f8c0a1a3c2804d038d2248523aac6a721f2439c3aa4bc9877e412a5c9c38d082d2b9e34690fc95ab00dc018841a8fb3454c88d474184d2127e17691d905d10fe630286e685031dc4922425989e613d412c85050502147428f853f15aa127c6858ce119462f3467980f3060e0ce43548b930dde0fe45a585650112058c3a0903f21aa49fc30b91211739127e140851d04b22b5429b850509ea147c0bd853f09e62b9c17886ef093e0ce46ae8f6905ae17c431e8358893f33bc65c8bd719fe2d7c34b80f309a211fc044849f02c61d1c3ec4ae78a7e3d6c183830b15cd2b56140851d0a0a096427a851f0a7e13cc2988ad519c2328c5e680f3060e2d2c0448163087e1d0481f92a4972714fc84083f895ab147428f853f15aa11c40bd8b9305e21bbc5e48d031aba10fc70f834b03da17c430b907f10b61e948354e1f887e0d641a58f689793323c5dc80f31dfa3a0483b80ff02023b1c00d806102ca02ac7144b938a7e2f245c98d03a52e2f02640c13302012f265dc8b93860e3d6a56ac47102f6342c65c929719a9297e09b923509dd0fe66708ca3179a340c8418b4a850313d412c85052492152c2a6851b0a4e149456a8281196e334c95186270ea21ee48b987e307ae33f4676847f087e0fe451d85ff084e344c1c9839d0d36297c68b4b8f8ee21b9a140c505087e0d2c355828105e22e3c5c9885710aa214c42c87b722ea1c443a886e50cca1a3c65f8c8f0c060fe25c9c34b22512e3e66c926119350a0621f828103da0bb41348271022e03fc1878eb71ce204249534ad58a0a346c6778cb919aa33fc950847f0c061d443dc87e307f30f5c21f86b10662042451d817302de12c41fc8ebf012e0e4c0a48115024e387a51dc6b1066204240b9842509610a0621f8b8f10b21d4442987110696141451d8ad51726495c37485d10c062e046478c81177203cc1404b938a0a09a493891190dd202c43478e1b1726027c65f4ad5887e0c5418b814b029e2b5413482711792045c07f81091cb12b5688c80b101262cac56a809f1b39492612c850502f64ab49248d0906724a14951885b0e2a1e9495782f106d20aec9598cfd243e33b2959c5050a82133c35b883f0da14abe7ad830b16b949260bd84f109e6096428292af256614dc1788d5d087e0d2c9408f6910a60d6416b87110c7a492437352b385e2357421f834b25023da442982d50e221b9434586b70d114ac613882eca55f05ec93352ad82f609642828d1b1a160c3c7ad92af255a33fc8fb8ceea55b357427886b7255a1a22957c2d5087e0cc47b452ad9a360c3c7ad883f8d3a0c8a140c09f069a4954130883f10aa21643bd875105020ab40b952ab89a203cc23f849ea53f032404a5131825204523c0c7810ef11f9606080948e9718a486a42598e96147428f84f509e614d429982588f8b059470e4259887e0cc40bd85050a7e096431d834f03da44c46a786ef0be10966238825919e6338494f8bcd0e9a0c1c9564259a55604243588259197e1f445e0453f8d420c6413486f30bc60bb212cc6b102120cc412c8c8f17263e5481787530f89096626882590fca45d43a987f902e614fc04f844917014aae9558f7ca55b1dec946c69724d70af4130911f81e60a023a5c5290e953336198928c8e9714cc29a8505223e3424679843f066205ec6708f6908fe1a3c3588109061e333419887070e120d3c5ce929f013e18ac3a7874d0e961db48ba871109621ba41c985d124d6084a88fc4f5087e14cc29a92ad19a633f488f81090d621d348ba825919d94ab621f833102f613c47b4870702f635741878f5b05aa0c8c34e8688a557331c954c44919351f46268847f04b21a5c07987d0a54f33640798bc88f6313443d88258a54b342c92a8ccca54721649509285a50a346a950c84b0a0a4a4c4108b5ea23f10fc8178ba5069e07b488f90f2a53f33348178b9ca1870c5c34790c2a4e717fc939529d86aa3bba94dc331087d4a660f682eea51b0424358928ca2630d3c898529788923df294ac6990d994a4e19c928888af02f422b9193a326022a948c6030dcd4a3e07281128f6315043d887f4a2230cd4888528d857a098415a528b866a0794108528990b2212c88d87010b9219843704c499892)) (q (ReplayFast.packedGroup 6 0x7640cd480d82622032152c53b0549503e1dc80bf0e1d50360668094901b20349d1540b81b6043a38fc03d023e1c7aa04c06b00ca094c319825c844f07bc1139072a80f031c21e91d6a80b18f42225403819647328ffc0c523fd1f1e3e38450a803033420692b2a7ff00641c653fd844617c283ec1e120f9021604280830be110e62c98439074943c687881b4a7f709ac01352bb830a4aea9fcc43d018e11ca9fbc63107b24fd630685f0854b0ecc24983eb054a0e0a9f9c21927e303142e652218a2648821f9c3d707e5436e1238c0121b619129f7c2430c854fb634c8520a7d719e433f86d0846704bc0bb422b846617a411553e98d321bd233ac60f0ce9419685686a120c94f9e28184810a6d1d4e981875310b641fa9f2d1790b8d4f8e872904506e61a241378026a7c321248c585788ae717d42b94bd1a25e2f442a253df8186475a9eed28126061d4442c53db825e03ec95b80e30a054f6600f8023090e051c28153d7819247329eac5190a2e32229e9c08f08314f4681f90e29f1b06547c653cfa26a1fb427052bf8aa23d6a076c0ed257d4f36033806302ed4f2e1e1806ca793110c95353c7826a0b229e2c54d02f5065e0668196a78710f406380aaa78315440bd53bf8036023a152c2a509b94ef62cc81b4a7770f2c1c653b9878a0e9a9dbc0c901214ed6064808ea7670dcc1df8388a763078c03653af826e030c0bf53ad8b76182432b53ab9126224403653a981be4e3a9d3c00d002a01b29d2c00b002601b214bc29701f54e8e85780faa15703a48d24297a15642ba144c6b70d6a0e9a0cfc289033d0a2e07e828b052e1a229d0c07900f617c29cfc57d07154ad61e592b4a69b07449a6539d82ca0824050539b82ca4762045c06f07da022a9ccc031019201b28c9c3b301720fb4037919308a5458619681e722c14e5e3558333057a461c86a539586ee0e3a110c6091f55086610c82210be14e4e254810c840707e404541fb83f6174410153918a9a05e29c7c13301f54e3622183a2a0eb019483a538b8a6e0f74281538983c6076c2c053878886475a9c2c47908e6183420f507d81a641f29c1c0730141203614b935a8fb71f6c406538180fa43929bfcc21064e319a9bed03f0e0101d6060807501514a5e2b2856b252d4de607d829e9a4f02fc05b8d26824f15942b4937881bb049c06e80faa6f704bc0648180832f103404841838306065a9bcc411071d34c6015802f1a614dde062821d04b54dd6009805101214d861e19360a6e7194c8f842cf825e04020afc2cf02be1d143cb5371821a46bc26e536f816a44d29b6c0df01fd4dae1e393629c9715942b58e4aa6d3006c0484d518ade35429b3c67d0d06159c2b484cd086e0e929b2cd91092e365a9b1c5650ad20e329b0c5670ad212dc1d3535f830235729aec3c707154d6e09881008f3701343cd8384a6b30ce453453578aca159c6738cef0b5633aa9aac85320b60b3a9a5c5650ace015c02a85c6a5a715942b483c90719470e06692d29d5f171c76c4e578b861952729c67d0cee470a725c1db033d352e6a58d4504f634aa723c33317b938b60f182c8933f15942b3890180d2019c2e347ad81a611e233ac69f0df1166e1938fa709973abc1b540e7807a039c70744c78bba178c11844c386e60e32073c0411c96131c07342a58f5a1fb2073c0e7007e38c40208e4b098a395c1528e53099601a403581130042037426181b489970a9472980411c9600fc71884c51cae045c07380411c96008c01080dd074e130e70380411c9600fc718859b0cea1a74822869b2696391c71684970ade267a152c0411c9600fc71884c51cae039c096811301ba1a7482286c90d36381c7238e3b054a38b413d856f1201039e7148129007e38c40208e4b1a52039c2ce80e90221039e01f8e310082392c694922d0046008407381b5098601ac1d344c38986132c344535383aa06d29a8c0dd024e044a9a7c5990b3a1b329a6c18503354d2e0cf82a503ba16829a4c26f03e20b9a8f6c5a723da167a9a3c58703ba419a9a2c44f089a2de29a1c0cb01a6106a9a0c60d08d6032420e533f818647fa328c6510c9617c299ec0cf1f0d4cee35590d4a6730c24930533783b6068a98cc42921764cd40e99318a66b18b42da86548eff182c18c92788dfb486437e465f832a1dfa32ec65f0bba197241ec56110794cce0b58e1aa6631a1c27884fd02fa0bba997c80721d14cb660090db21d14cae34c9054a65304ac08a532780c20442992c4fd20694c8e309851f0df14c8603b82eaa63f16ac30c90e8a63b0764129531b86b20b9a98cc0d304a54c5e86a85d505994c5612381fca1d317ec87453138a3a1bd21f4c3e903fd4c4640c875a8eff49c4130877e90171ee44054cb187220f2c658530f83ba068a986c3cb07214c2e2d986d2a613199c33086650d161e148ba82b5095a4c1e15d84cf0da120b63dc882ca60b091c1b35303869633e2980c33919a2435297fc26925fd05be3a8816ea5ff41a414e813101f5480e2fb9202a5eb17dc97a52fd879e11e28bfc13722fd4bee81f90d4a5f3144497945738b5615ca97bc69105fa140297ac51124054bce17b86e6a5e312043444d078a121a3c3704b5996b2341a977c5c503ee01b2976c6c50d7e1a22074c0e901ce1a22975c0750182023a974c49725cf036407a44218bba) (q (ReplayFast.packedGroup 6 0x112c5df551381264de403d8502aa235034a32865a8d771aec344550fa6f2374aa86c3551ed1542e8b0875aa9cb182c3784673a9ca19cc6335457a976515aa84c28d0d11541e0328388a49f079411d924e9a0b40fc3ad4ca7994e34148418bceaa0b00d401982a2aa071814a12550185ea0c2c5834cc38896330aa7fc3370e9553f618594fca51708ec945481b8ac218940d5881aa9fb0c3c5a654fba61a0e441e38654a99f533c5a5823b173953e618782f518c953de7539029092e405aa7ac0c9211553ce8e890d4a9e3422c6ae54ef8c4e435282ed05d291153b631884590cb1174e36d85d2a9d75054a1252cd85ea0c9c0a092cca70b452c9c28502a9631164a58947ea9cf18a4a7354e9a5f6210298bc30f0dc9391e0798e808ce7539472345d7860a21122e9c5d30ce6466c8b68855262d174e2eb85d2a9cf189c5c554e5865a0cac55b51218c664482a71cff91fde125c74a54e18c0a0c3490c54df83a6094aa6ec63b2241536e0a2814321c953660a082d0a9af050477e54d589ea3562a47c5b10cb1172e23f85ca85a30cac1685385890e1224a4785f095ab017c01b803100b24e1456a547f8c1a1164a3f54d388b20f6420d54d1878e0e42a67c24704862b42a66c30b060e2b8aa65c1411dd953260aa8db08a8f1fe42a351e3869e478aa63c23706d9531631a859ea987090ca2f54c187920e42a5fc2430c3e1912a5ec259156552ee01b80350b0d0db6198836ca8af515c2c054b986620da2a5bc569277552d6233860d0a364b0a0ffc605180208ec0f281ff109152ce3198358a9634bac22254af83ca08eca3e5079a742024a2e5c2f70db20c9c13286b10b9641e42804f9b84ca1a3c7cd54ad877a4f3aa55d3fb0d1152a60a094889f3711fc7cd54a785de0bac1348322a29b07b417782eb04de09c4a1f85e707c20f7c8a68047004d52960a48dcea9470b647ac54a181e6243a935d26b126d527e35a859ea93b457c6004f9b8d623e6a3acc0470092169a0d6c1ad0eb21cf2a4dc33123e5526619a8210a60b30048869304a92f00ac01784a2a92b18442c15305861a4c12a49c06126d1524685780fe93b7008c01289daa91f07bc0f58026a91b112c1f9548b892e3dfaa44c327247d521e1ee85f0a19b006c07d41ff8ec207fa2c7c20f219a163a923c76d100e083c32181a5248d521631a86b90b41166e123859aa903091c1b552cda59a48fa1f2c3e50c89160696e94810b01520e00f8023028d52061e58388a8ff0f6420e50998c1a4262a3ec0890c0e07faa3dc06700c2094aa3cc3d707f551de19a94759dde51ce73981491b8951c60ef8252a8df05540ab8f58a8db2b141218a3ca8d704c495b5469860e292a892c61d2249519e1858a289e070d3c0f682ea9d0f2b0c53081ab147937767438f0302923772209c403082617c294cc34f25311e863d08368a8cb032c04a546386b20bbaa30c30b060e2baa783cf071e89517e30f8642a8bb16cca2dc6b50b4151660798e70a8af0664013437586ea0e22a2ac04d0f9a1142a29c69b0b664934a23c5810b0a0efc1b9861107115106032806902ed3c1e736814d1dd53a2ea23944116bd37867458f07029237827c6c3051f19514606691cca89f111c20c544da05a512e0678176a893078412e5447848e08ec5d3544581a60972a21c0f317ad51061218ad8a87f1a1c16e8502a24f0bbc34480ed028a449a8a6c22d229a08d2a1ec01f015550ee19a833116e550e651f832f14c52dc65b8832f066228f25b8ca61066a2dc2a1bc5fb03fd50d6062825ca68f161c9a3819aa1eb45a487a537980ee024a942c26926f2037c8349285053d4de613492ff033a019c0ed937885670acc10794338eda1e1a9acd359065a0c9c6075359a6b2315aa18c5a90c8550be0f690aca85b42e4058807f05d94576355903f20e243542ea915ca8570f6c30691588aeb17f43468574a64b09a488c81430902439490850878c3e4c92231c46908c5416630d8305048e4e5a40cc3050476079484343118bfe157c0ca81e5062220643ad9058a8530bdc0f486e322be4572a13c6b30e15509617b8501108241c419686ab22ba175490c5423878a0e8a8a0c24322815086280941f8ee24a02a0ec6290486334488d4dd581120c446ea5321812601e4990541b8626079411e8c6f210e4fbe3b2884ca433486486a51a388da468a17dc26305f648c2977c5c325dd40f62b0903ca2ab17dc8aa539d8bee506a145c13105151f4628587d0a3ef14248fb50bd808642f23ccc6ab0f3148863479220a1b717dc86d53258bee4fba8b0c2f322c101ce039939c8cd313c499245d38ba619a29ecc26528394cee30d933a840702ec1015393823e4e4a045c0b901154ef61ef93d8a5d3047c97452af87964aba204c3cf081110e61e28438a0cb0c64832419f83b6067a9cfc3cb273d4b7e0eb93bca42b04c496f483d8c4620f2861c5172185483605c9214a0d702fc83547c38d4e1f0a411c11b104506ce0e981b28fff077c3ff50c1825e4ada073c03b01cd130e1df84c288630efc90643c1878210c285ac3bf2169428e01a90a28f330cfc3cc90c0a83b079c19f82cca2ab455499d53fb84da4feaa0dd219267550662dd91b90c5a4ecc2cf54179662180466e860519c61a7c3039055191150562e485d12545504e10985d9085d46160ef9184a823) (ReplayFast.packedGroup 6 0xdcc222555b84b23e0a0b0c2ff0112058491254338a0e556a109d1492866084a7fbc4490a1a409a7f6cfed1d26125c7fb433b8c4a0ceaa55c6290e05447e34b911ea4870cf492145478fa6151a8e2c7b9238943b63338500a18f1ab486345d38d3a17ac1f094aa8b9f11fc35485d287fb157c2fe90ed0dc50fd61fe85cf07e956b61799480ab5746b48d89272a84b1a34a1252a1865a1c0e38195ab0cce4a82ad5d0d50cc21c0aad4c30127b1569e19f933a85f70cac17d53b78bee14028e2c55f0dba079c9db51a9865a175219dc33b238a06ac8d4820eab4b07740ce55a384de07c417755a1811236c297dc0891ba544de31491372b2a1e7433092faa18f188c86352b181fe4db49584c2b8a32180c615526d866249b2acfc751205d567603b802695cf17f4573559b85ea0c3c63c55998d3a00d401982a085471a7414e880d0545531617a830b1435285e1238a16a88f113c2fc94be9fd71ae431a94c5288e1682748ce9109323faa3fcc7f92b2f142c48f54138c56027ca094183807e060a899c62f22651b862fe850d08921b822b8c30f0ae15656600910d226d17fe1e283a487e717fc810850707e511a628d83db2b1a107c23491ccab271834233958d87b6146c20b51a7ab1a40821a0c341234d564632a865701a611caac7cfc50ade3e4a5b3c34b16cd48863d294b88faf0e048d687d7244156368d891acab170d248aa4b6986660cdc5b44575838e15d2120c24122695626420903f2afd561e06f8146ab0b0bfc57f532fa65e215aac1c62d0c722e92ac0c8530e22144487f557f86661ff288dc77122350fce40583f2aafb1534281513b83ca411a336c3372275175688d87010baa19b2abdc85724f919be36d862707ae19ba87ad0f5096155e630d911aa937210c48f4d078b5620f229ec44d1a0e210c29e53178a2640848d886e8a43b1aaca75520b8c6642628f2c5f71a0d445632785f09f2b145c98b910d293531ce306912098e3146c8304c69a41e4982630d47b2165316ea15852298a321244039086988f01a403385c70da92dd634d8b74987f16ec32e4be188920f5c9054b758c5e1acc2bf4b0b8d3247724a3cbe1187e2dd44a38c61161631c4628851d277a410c634838f23c92f864a38c6116164fb46384b75928e31845858c7118a214549f68c3e928f2c2c638869920aa251a538c3392439251e61f894718e629c45f08c5116ea134462d850710b21c54837911496eb3144283894718e629c42a087f5207e2f824a3c52918c214cc62d8b0b18e231445388945128e1a6499586b3187e14d462391b307ae11243fd920b0f8231a47ca8b750c7605ec2bf917188e23df288ac531188d2c2e6288b0b18c214243479317222a316c420903f14e214cc2988c47181631ca88acb0b18c23144852c30f23ed2c2e2948c730a4a316c6288527188e438c429871121862c2a5f0d28117c115fe30485bb275a42942bf865522e21b3a370c68d222a1b82abbc61b048e0c2c98055758c06146437355738d1a30029d8c3cf276155c628a91e4a24b091c89251b3889246caab7c6a9225d507619b941c8eaf098434b8832842b074c0c58215036106f63e0842e830706f40c140078e761d5c003556d80de0282ab5c11502221adc07455698d321bc2ab3cfcb1d12125c7e255659ede3e0424b8e80aac704bc07c47338e6603d2ab0c093012a4de4a32929f0036018407e8f06a23f0c1c88f465f860a197a3b3c3db0ecd557e1ec8459082d555622c86312265488e0f69222a19b43348e754ef8c1a5552a4ed49d1f4d4346868934d0b4152be18594ae80e702dc039548f8c12523a56ac6a929dd1d9e3b38ad4a4e71a4c93951ad8d1e46b2a69c60d29a540863499020a5071804941419f8312067a9f1c04927c555763068656aab717fc1f95559879a11caaabc5dd0de5531635c94c4aaab119c32d55538a2a145c5dd55518a2e145464e46a18d42476aaa2c0692a89511e95d9446aa9f14d4239554d831606e2a6fc21b29bd552e30794ba87e70e041f9554989263a72aa3c06108e50fce22483f2aa8b018423a5543a0b655060f482cca24b17e4892553f889e17e43224cb7889a32daa47c62d291d4dc608f93708deb1a8437a553d889e143c2a1553b9eca056c6e24c7f889a113c63f4bb1889e2ec2826d04d10b154e60848b42aa6f18cc1175177a7b245b442d9176aa6b4e84047504d8e2a41325e0c6271781515e0f39456a9d7099419f94ea891b123c2468e9ca8af186c3cc416182c21e5a392c14f1ba5168e233865c8ac718b42d142678ac6099c39251a78a2e469a351c6090d46515aa99c4ff22b1496e2b3925a8b3f18b435e85b10b3d54c62f3822eaa5f144c8aa4ad58c1a00dc01894d315a954b62fb86e0aa57077c85352ff84d20a8c06f92fea0cf07e46fe47bda0ce4ecc3de525b8902496aa94c1e70f31329e6538b4eaa4f03a408b50f5a1ea1f82a92c51722a9548e28b952186063e6a8f4c22b03ae47a28aac61b22a9545e0f383012a2e457c166551fa6da03fc13882e8aa3b075c0db53b78c021c8a951c077276d41261a1862903d24a8a3eac3450faa4122a8dc085028d4d560a0834526aa4352a8cc09704691c6618081e70c0a1c62a8bc3011c3d5166a5d806c977f0c1ca2c4bb7977e2eda8d6c513235954561aa8f52a6ff0cb49bf4bbf979a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8e56c85651742060c2b581a11a622d8a69fd5e72891349609b85572165344668885df0cee1bc2688c1830cfa19dc36895d91ab92f4e2b3856b174f075c0da429f853e36140c18d8106aa0af40c18ba70d0a17b41768d8117a617942f585df121e45625d3c6851b02159c33b8ba697a701140238d5a853f518433b81830d0a0a742b2856b053e01540ce429f8d0a17b4153829f05da159c33b8183053a42242f282f516ee577c1aa822c853f0bd434285ed053e4c6c5bb429f83061a14acc8677053e037c872807d0ace0a7484485e50bda577c1174ba7853a0a7c84480dd1ab50a9e2b3856b040a06e469283531ada06ac5d382a71b0a0bcc5ad42a78ace15ac10281b91a4a0d4c6b681ab0306360c15e8bd3174e07a42b28d11055a34fc15386850cee0bc4aa087950ec22d6c11d860103fa064406e82a09a630af40ca8d609a4b159c2b58205037234c4692820503060d646c182ad1a9e34fc094944a9a4b08146b38d6b06b2353c6bb933f041234926b5c2050bda1a14a314d678ace15ac10281b91a61356e69e82ad1ad52e9e4a381ab16ed2e8e6ba96051b1d08fe2b2856717462e9c2d58ba08307060c11f867d0cee4b4c3664d4780d201ac1644d458aca15a433b8521071d34e66a98d470b16356a69ac06926c534c61ac8d6c9a2b17f434693e121fd27fe2b3856b26a517fe2ff8ce50a2e34322ffc5110a1633c211fc5ff047e060c33e85e50aca177c32a865725ae077c06995df13fe345409c8d4513e134b625493ce9a2b060c8e04ceb927228040d588ec93ff422c2ad91c0847f455c2ff823f1c960a549ab8d9126ca34d424c85491b3117fe0c18d9a89170a4c9ad42e79b3636442b78d64847f08fc2b3856b03be06d40c185651b3636446b28d750ade4704688858b26c2364a11fc1830aca366c6c88d651afe15bc68a824716ad060e2f686850bbe19dc0c186f3047e0b9ca3595f685cf060c6c5423f8cee177c0c186f303c608fc4cf934b2bce43ac365936519e20c3c6c5418383c608fc4cf82c90aca159c8f883cf2696579c87586cb0526060c3ff95f084831a4caf94183847e4d2caf381e3133e43ac1648293052209d42b2856723e20f3c1d686cb0ad606d46b282411b2a35fc69880bf1b2e35d469a8123048e060a120c23f2696579c0f1899f21d61b2c9b28cee847f1b2c11f9373048219f42f285eb0d06159c02280430092280422284cd1322456c4e442418ace15ac0f181b51aea090417385650ad6122c2b381e3036a57d4365856927764d942d489b31676339c60795bd10120b1c5e3448b85ce1b2c2b28569277657f2173c23f0b86078c2f686850bbe19dc09890a72b7e0944379835916e62b645d482e7061a2ddc1938d848483078c2f68685040a0904030848b2b7e0d64173960089171b2c2b385650ad24eec9b2848a8483159c2e181e3214e0904245cceb0356303a120c6cb0aca15a49dd9364847f170ca7885390d96159c2b581e3036a17942b285df0ad2196ca7790f708de0e2c2ff848b13fe429c11f82411a5a06acafd4d2d8aca15a42e194f10bca53bc1c581e30bbe196c23785670ad606d436590f70bfe122c4ff90a726ca33aa120c5650ad2170ca7885e529de0e2c0f185df0cb611bc2b3856b036a1b2c87b85ff091627fc85395fc847f34c46b98d671ade35c469683b50082048c24b8b9709c608fc12087ec93ff159c0228939140223b49b381ab139235cc69c84a91ae1122e2b285c329e217940f185df0cb611bc2f69195214e1b2c2d485672bfe468c16492ef13e224dc4ff88c913661dfc357848b129d57fea7885e503c6177c32d846f0bda159c2b581b5045a08bc87b82c72bfe0d542f6868523ae0bb2affc5df0cee477419155f58bca17b42ef8251045e031c32d53738aca159c1e79372a9e357fc2f685e50ace15ac0f181b529e257d4329822f018e170c36593a726ce10f429b53a782564e9c8fc55f5a9e2357492b95f4a9e3579ca785605840e35fab01cb73066228faaffcd5d0bca15942ef85672bfe47c4ae4865b01a2422ab00d2db1b1d57fe032908aabfb4d945cb55fba6ca303aafcd3a5011d232e46488cb2b7957de176959aabeb17942ef865aabe317ac2ef841b1b2a347c6c893652be157ce2fe9316a6cb4d9469a55c38c02570aaf8c3ed192557be068865a9f6b3ed469555ed8bca177c32b55eba16635726a8c76b0dc535166a88d44abd335946bf81f91a3d579e2b285672bcb019403185c68bff159c2b485feabc719046bf55e18cfa19dc36755df8aca15acaeec1d90339576e0618176abb3155c0bd55d78bd615942ef8569078e10741c755d58da20f44895538181ca4e02ae9c3d10b8d57461e68478a887510c67755cf89ca4a52ae6c5e30bd2195aae5cefd02a2374aae3d5c71d0157260679470a3130f348c44f2d9e5a374c0fc8f46ab8f055c6e947698eba1da2ae2c33704863f0a741c0f3032a3a0a833c32305d13e7e01880351f3e419c7e655c38d1e4c5aae0c23b048e2382adfc293059156f62e185c500d956ee1ce9022a27318c4024804307b244e22d2c6b50b661692adcc6350d721d628edc69923b556de7ba84251ef556d62da949ea277181489d55b38d560ccc8df5137866e44da882c9a90d1e259c88289f4ab630ccc87c4feb8d3616cc7f553cb80924f2aad7c3d90816) (ReplayFast.packedGroup 6 0x16d4366427f9232363448c8d8b10aa214c3bd905b115609fcab989ac84ff3e9c6c0819504c21a54182827e9b1b55fc43a4d8b908240fc43a957f1231361645f84291175360eac488749b0323e449e8d812279160e30485829aff184c01880371afd360647c8319127935fe1ed851f083d1bf631386fc9af7157c8ce4d79866233e26bbc5f30bfa17dca5d89e89aeb483c3734d739cf637340a48ef69adb17dc3734d5386560bd47a9427d9e4a09f47a447c59dde1f1475c487590ea354a2e5c68f0b9521d6359800d001621d4879814690eb35b402d805902ee21d402d80330062003429989950226246408484848a7b17dc29e4d719cfa529477c4d6f9eda522c73e4d6d80b60164294817900be14cc2778033006e55926b5c2870de535a60a081609aa7354c6b2cd65119226cca50869f13de243c02d8059006600d40ca908312de4fb40c08e689acb354c4d98a130a2e243c18a927b108e1dec34b926a9aaf0e040448dda8b370bcc2cd4d55870237ca6a9c9b31aaa355c5098d531191358675381491bf9354e3478937293a253c1348d529aaf016402e95690d422324305896f04ba14547cf4d559aaa284c6ab88c89ab70c6489e4d5780b60164018851f0a3a25bc0c092fa9aab24dc4d9868f1aaa09a44a7949d1191355649b8d5384ea35ac15d868f1f2a22426a5c39d217d35164a1869f129534fe492869f126534ee308869b297534e62fb90fc8d3f1a7caa54235808e010c2f785e7046916f634e825d0c1216f4a2c4d37805200ec9b74b7786720cac5bb4d2799021a749d14d239a4e348c05c8d789a530fc42498c86998b154c0bd41ad879e3312085c1ad021527fe4ff8d289a6b0ee4228918d09b934a6020803f1ae134460a88d42824f049c6888d5c9a3f078c8534d119b2234a469a95da998b15942b386532255128e23f84a2975b18fc2e34b65819208ca295c0c9026e05da093cd910bd61a0c2958b65175a049c2814bd38bfa1a342c84bad9a8619f42b285690cee34747da814f25a6353424593bb0da52d962958b649753366caf18d949747014c0c04b65a78a452a4e6d0631045156e2ad917e919704a4947452b9b224dac29547eb9a5635640ab8d1c8a5736442b389cd0fd642d45e4852b02f51fae3f588cb222e4d8a465c54d26c6015caeb88cb01ca35023f5c5eb0bca025c222867d0d0615942b4810326c60e3c969806500d20eb488b83e3099a4e4429c8d451b26365405c842508a21f2c3f58d97023e12a46cc84dd0a2e33224e6cd9125a6025c6c885e50bd615944e684c3088927366aa8d57139a364433e86830ace19dc85a8d53084a2d9446580e5099a34dc2548cc5174634e44ff86d297471594a5b4b6596ca34ac68e815729a92d966c880df16c927366aa8d57012e17942f580450092273469b84452356354a5b2d36300d203ea4e6c67d0d06011402484cc9273103429148cb8ad615a4018959c847f032484b41d386662d920c1c939047e0c942f285ed139a580c11a8ba303a6232c0c18685066226d44488a4d05de0af49c08d3b056235a25d1c5e50bda2e86021804704692736465832f047d074e465823f065e074cb01823e83a708fc19285e50bda159c0e990892bbe08b249ccbd31ac1074e0c186850cee0a8414e8d11047e0c942f285ed1272011c0e982311ab60bbc18f493983061a1433b82a1053a344411f83250bca17b41168235008624e24dac331064e29da49ccd5b1fba0c7a465c9cd186a08fc19285e50bda26d40e988cb16e608d449c85651852060c34286771602577c1868d651b1606545d6831f0542356c17749cd8cee26d4aef8b01047e0c942f285ed03a6232c5b982350aca30a40c186851aca35740ca8bad25d60a8468f812f011242cc2908bf6936b08fc19285670ad626d40dc8ba316e526d60c1823f064a19f42f285ed0cee08b45e986ce919708fc19a8a62847f060c33e85e50bbe19dc4da8d5d047e232c6b086d11f0e57bcaf3429f81a208ca11fc23f136a35840c18d5d127219f433b86d1026e0a7caf38176936b08fc33b85651852060c33e86d125a636444da8bf70702303a4dac1830cfa19dc368823f126e35840f089391a7e170c8c892d30ca6577c34289b502660a846a58bac9197177c33b91dc854f145c607429f8bca177c32d80d125dd08fe11f829f1a220a9c4658d6d030619f42ef86770d9e07dc0f085c3174223b44e68d5c97432e8402995ea974335b42ef81d32bea19f433b81830d9e1b44aef868525de04cc15083229197344411f8d6d03a60a7c17882a7030619f42b285690cee1b3c368865303c2170c27693bb136a232c5d095f513e126d62f585df2686106c9d291ce919719f433b81830d9e16a44658ba9170a09045cb48cb830619f433b86d109da1b3c0f085a90bbe07dc0e995f51e82232c50a89b52b8625c26b6c18316c719f42b285670cee575436741d38ace15ac0e981b4847f08fc6b68b6306aa0a7c11f8d6d16c60b648ab85eb0d0655f46ae4d6d8b5235826b5d599121d359e06182329a43350c69b81651a4135860c195e09ab700cc2b5856900fa037c0134d3185b20c725b1c5e50bda08b45e98d8c847f0a9c2b285e50bbe15ac5b195a50cae3a2c11f8d7a96c70a9c5b181830d0a19dc1508d3106b235da698cad91aba23ac4768e8b2bd204bc06495bd2bd9)) (q (ReplayFast.packedGroup 6 0x234c46b91ad108240fc88488ce86870c4c13f834311a6235c46891ad108240fc351434386260d0c49e86ff12221a3cac54343862617dc18183428e070c4c47788f90d1e54ba1a1c34310f51a8ead388ce862721d401b91b90d460c4c13f8703119a225446c819504fe225446686df006200d41918dd48e071a8c38188b511320c543718841207e1c66881889c8e071a8c435870311f231bc420903f22062492381c317062602243718841207e440c4248761062607943018201032a23ba351c31307c609fc02788450d46228c44a46a386260f8c02788450c0618a435188b51286079418087028d470c4c1f1804f108a180c34686a3113e0bdc42746a3862e1a3438c86e3108240fc8818910809f013c006800b00221a8a422c86b04fe235c134959905761a74019803520d20bc41898915116a2114044866103fd245619b82692b320aec34e8033006a41a4178886b1aa208ec45548af8c5a56d2189c31310ea1e3c36f81f690f707a4a55431390d621ec189470386861c0a451c8d911a2233c346950290f71a744aa8d83133a1a3413f88d7061a08ec19b87191aa224f415d82692b310c4e435827f11ae23e4314831304764e5c48c4875935221ae43a886b0d1e09fc467833700ba003c0d88037237210a449289290bfa21ec87e4875925a21ae13f887510d6238243ac86b0d1e09fc02e800f036210a446e86210d560ccca70889490d7440c3eec8530e22489a3c7c60d11451dc601b91b9085227923b3c2611af51bf63b8952c8bab0e0428987dc8b9f051c9f345bd93d234ec4b34491a0e240fc1a285d4891f1aa437e448d8c1a07da13fc48f091a09fc43a84910d261a3c69f85bd0b9e35146ad82691b16566415d8d988b9f12342de88751a7e0ccc34e805b00be54a48ae861b0c4e18844128d8b1b1a376c4c089e913ca16d435a83a11f5613bc36645bd85e20bcc89e8d448923123c24688750b7a09a43c7830b091e16f412f848d04d2252c34f849104fe21d42e7886b2a521d9a2e7c25f091a09a44a5827f10ea186c31386211386173c457891d125a24541d08928938709a44a4898b128922be457887493171a0434e860b0b6a35ac896494b892209fc43a89331296466417995290b9e186c3138621138628144c583a113f116f643a848f091a566415d869d2a0a0bc4248886b1b320ccc3558031006e34e42de8a0529a6262c31394f29b330ccc12391872211360e01a80370c22161a2dec48f091a1a7402d8059009e00c401a803700ba25ac6cc808913da362c2c285bd048e377a69cc87504fe1234248886b1a721a7c6ad87679afe250c3b3893a9a730ccc457cfa722da216c3fe486b84fe34fc49987671afe244a3b3c031006e0e040448df28923123443a8c01109a1e9424887672b320aec8fa886a8ecf123413f887504be09a4488832d2a2d12466c18c00891f123443a889d091e231413f868f0922227c134959905763e5443044918d560bdca75448f90ea123444e86ab04fe1b6c02c8033006e017c36f869f1ab622d444f855f0d2609942488e4b117e17d4884885710aa1edc8cd847f115e35fc29888a3114e11d41c0844b291a123c74c44918d3e22d413f805b00b200dc6bf851d114606041c08f6e891b09fc2488d39091a1d9c44c88c500b6016401980371afe14744518181070203cc73a4767892234e4246850521fe211c3c28841207e1d9c43a8e83117d1d9e43a863f11320c2444e83332b662f4c0d28d84891b34e413f849100b600cc01b805d091a3ae43b38899070256ac2898e9b04f60b247ed4eb99a72123443a8899117e2f8c420903f1d07442444e47678ece228a246cd39113234e472588bf1a7209fc24886930abe21d436d805b006600dc02e82c9113a1aac1998261057a435c42a919b091a3f7a725c8c51bcf182cab44d39892234e413f8033006a3a0a6c0d03f0ef134e6248805900ba34e44868d8104ba241c1238e4b04fe00dc1c08fc49b0334e448686990c1655a4248827f10ea016c02e82c911de0ccc6c0890321f2215c8c58de70b524084725cd7f11e5379e319805b00be1b3c32a86d50d6e4af26c0c6b50b6a3b6269cc49104fe1a4c43a8c01108240fcabf88ee892309fc43a8035006e124447f869f23721a6c2c2890d120e16a444c868f0c364cb2248c491116a09fc34b8875006a00dc34f869b0b0a161c30885b31b02228c45d88c50a263cbc69c449190ea12446f3869f1b1641644994de7892209fc4f68d7f12be00cc01880f3011236a26edc5f30c16184c4af887500b200c401b805d04ba27a430d82470c8a37367e283ed1bbd363643a8035006e1a7c34d85851b1616a46cd4491806a00dc637884922d2201c6c68dcd0d36161c30884909b9b363443a89e920b22492248c6df04fe21d401a80370c2a124434d85850a2616a46cd89669b1b00dc8dc8d8d124912462f185dd0dbe21d402c8035006e017412e86150d3616142d985a91b3644144fa832509221f0a6cdc61b21d11f763ee91b120a5366613f896b0702231402c8031006e420c1858089121a379c18f82692b32425c6e34d918c0e44fa6c6c30d10ea0ccc3028c6f0d22211c2c8878513ca56cc0d284289b1700dc4f691b91409360601b88b5237222fa13fc27f10ea00d401b8919133a46e434d89a90b0a16a4455861b21d2436488449ad8d6a) (ReplayFast.packedGroup 6 0x1b6413f88cd006e46e42da88ff03ee240c346860d0c9e1894479889903ca08ec18681ff07fa0f9c7e241f5830207d413f88cd236e226411d8fce83eb060413f88cd006a00dc2d481f511fe46dc44c823b2b1d07d601a80370b050606008827f006e46e40c088e713da1a544628819032a0c143af877b24e224ca0c0c011041e06044d981f5091a25ba0fac20f00ba016c02c805f006e46e44f885d51191060634880372372004413f836503ee0c942f9818103ea23644ce88b50612144c0f286e9109214d43b6898122ce21fa0fac18104fe46dc0fa88d70baa22520fac01103ee18342f9869100b2017c18481f511564c5c2d4865d0a52553a0fac3090d2220640ca85d50ebe1dec9388918830300440fb860d0d2200dc8dc827f0f1e234c4af8309103206543af877b24e200442468912802309fc02c805d0302096c00887188303060400883a500b601640bf830b1eb5060600881810e3222fa0c0c011006209fc44a803304863ef474481551bbd00460fa83a500b60164008818104fe46dc18c803111a2227c11d8dc1011235fc49d41f580220c641a9827f03ea0d448bc41f58b2216a436e8059002209fc007800b063207d48db82f106a61a7c018803500ba017c2e3860b2ad218bc32d84330be257a444e82650fbd21ae13f95c104862252422c1b12909164613f8d7f074a016c02c8011030246dc18c8353001a002c02f81470a6a11cc32e94d710890cee0f4833a80230d4c02d805d0d321acc2c8886b22f20b5416486d10a6a0042435c591074a016c02c818104fe1a641a991b70d661a7c02e805f10d60b5c76c85c70c5e357430595690cb610cc2f8486b80ba0d4c35986990d3e017c1b28eae909f00cc01891d2908b09fc02c805d04b6016c0bf8865110e090c7a348298d2a49d22c8c3530d661a6434f827f00ba017c76c835106ca4f92008c3530d661a6413f800f0022017c2b3863523da3de41d14353841e26cc107869f13de35fc2c88353074a016c02c8033006e0604a508e7486a7083c13f88eb006e356c46491b706a64b6c11d8fbe874b0e94351c60b161514b60d590c6874b20a49f6869f041e0164008805d00be1a8c4d9895513521acc297852d12ea11d44d183a50b8e112c2d595cf20360e744ca46a3841e09fc29488eb141620a49f6896f00b201744648257047a1a8a296c52f04fe003c008805f0c6a14b2414c69f041e017402d805900be14a44f846a3806200dc6ab452d8a5a0e8c8f64591841e25bc1c089b2862714bc29683a2841f2114165859110d6090c19b827f00b20174107825b10521a7c31483130df600d401b83531f1e3efc351882510f622d44278d3e90f717d42b794c28d4721142c88629207e458435148458b2221ac121833704fe016402e820f04b620a431483130df600d401b88451ab6351444f835312223e3c7df91030ade4cba422c8450b2221ac121862911320c1c9cb889c908b0c2c4358591048609fc02c805d041e096c7de859110d6090c13f805900ba083c12d8313006600c4451887b108a3512451c59110d6090c13f805900ba083c12d8033006223c4422ce891bbe2114ae2487b90d6164419b88190eb640fcabc486b84fe016402e820f04b620a434f8591006a00dc4f4886b1292356c48388bf101e21d6ae0958e90d7083c2c88629117e24b4427c2f32a5120a6414820f04fe016401a805d109e096c7c9484f8626083c50282430b2120a6189820f140a16441218313109e243441488c4909f00c413f805900ba083c12d8ddf00663a242c88313140a571437d80350d3a0d4c834884585b2052478248298626083c50285910c521b6c13f8059006200dc02e81e50bf6065412b89ed1f8a377c6be869b0d16360c413896b07ce411a345c035006e52ec2c285f32861083e1898591066e1a2c0f28629047620a4a7f88570eda083c422885b0f4a46d438c4845834a10a44fc81ab126520a618986ab12661a9c355827f0c164c64494468b8d160c4c46287198c161c0e34c86f28d170c4c462868b1132182c178859104fe0cdcab49319117643e4429905b1052227c28e805b00b200cc018818122c64992345c2f10b2218a418c889f03d21e6444e4591862609fc47385910e061c6434588948e33182c93c468b862609fc47385910e061a2c005800f063223440fa8845062609fc473860b0c2e189c31088d511ba159ca4347038b221a2c13f831311ce238430d88950e320c643814845aa52233a38cc27f0b222254470861b0d161a74019803520d21c0e467952911a11a2e34e827f006600d4178906911a20bcc44a459184fe235c13f88cd0626239c34f88d9006600dc0798e9d070235fc4694343806a00dca4a431386861a2c18987030b22227412187188d171a2c347868d1b0626722c8c3130e0608f40f283430bee186c01880370e320cdc600830d21b653842c88849088e1a944948421248d1c661a183130bee186c018803722060d2442b9155100e1414a2786448e070c4c30d827f11ae233c44a868f0d560ccca7046a384fe1c6444a43438d460cdc1a183130e0609a489e959905e20aec422868f1232366445548458626186c9ce930511391c0e4228519108a1c0c34883130bee00d4a9690fd22aa21044948919207e514c86b89250cd60e0468148458626255448986ff8d1e5492351c31304fe))) (q (q (ReplayFast.packedGroup 6 0x1ad49a690a30d3a15fa150c69d05410d0e25d923c86771a7483b412b825655aa006c60d115e10a42b390bb266a003410a909f0ca10be62dc900a85a710d405780ab08f211cc03f863327e9028e00593b0800b1cb43d580a3000a0e7a142c58d2376109a13fd1532af1083e8018e41084a40120fec1331a4d07de10582091f6107a671a8e2f040e39020c0c5fb03ca08f40fe411185f2079c13181950d2a1804424884710821d843bd907104020a140a482d2821b3da41b08f50815b0ed41c140a9825655ac34e82c880bf047c086405d889e112c622405b863241a202ccfcd28ca37f201bc4a50cca127201ac00b00da46140f086ce8067002c069907d230a1b3a018c63928ba4d34a2940118c1216ec95c400f86f24ee2006c60d0c5a11942db8654801702a40c0869d04fe00d401b800b11a2233c00688d925ba16143048111112a23847d385b30f2a237440386190d150036054827f00162344467801105ee1a3410788e1276e210483894a910c9002e107827f00b202a402d8033006200340058351001e21bc0bb814728ed003e007824300b9003e00788be80bb0ca400882f703d2060434e8d7703ee1b8c28086670d1e55043ca88071352267430f868a809f090c7d2400f8152003c194832f1221003e02f827f0022013c054800f00ba02b44a1868d0362083c4a4861f265a16a4a428432841f09fc02780a9238d02b602f81e504760044186827f001e017405681f70dc627a40d8892506761dc20fbc1811082213483887a5059a0d9c12f82bb2b3102b60f28011061a18140c080ad260a140415d88412b3241c412f82cc815b017c008868f0d1a267202fc0ad0652017a056c035006e060434e85850b524b743048d8303ca08ec008830d0c0a02a436c89491276187c345932d104e198c388875d22760fa4373405f806a00dc0c092dd0c120044186805f015a527449640ad806a00dc0c0869d0b0a16a496e86090cce55043ca85b322d224b440889f480bf00d401b81810d3a16142d4823b00220c340fb404f815200440c0869d041e09fc01a803711d6253c17b832900be0f8c464823b015a27bc0278585141616a40fbc61f0d164cb441386672a85017e10781810d3a016c02c805d00be25bc6c189f1015b0044054820f129e09fc4759429126d02a600881810d3a00cc01a9069041e02a4464860504fe23ac17880ad12de1464a57876103eb212437340ad815a083c0c080a904fe23ac34e8035119208ec8db801100b60164018803700ba017c6c194d313e2282c346861f2b1e4cb2056c20f0152263c005805904fe02b447588c9047646dc02d889102ee027c70c411184fe570443588be8153060434e8033006a41a40fa834300b60034088805902ee002c13f80a900620d4c44a95c106ca07dc16c860d090a358c46981652b410d4e0fa81810d3a00cc01a906900b2016c0bb805d04fe003c0d88031048608ec6c288bf113a06ac1b28dbf1cd60b640a48ee8868709fc432823b10c107d6359818100b2016c34e803302ee09fc8db80311b8239b46a4884f02ae484427b8f44802300440fa896b118a022413f88e704760d0c02d8059006205dc6e0434384fe46da0fac01103021a746c181f5140a18340fbc01103ed07d6008827f11ce090c31f827f00b2017412d801113da17d40fa85a9002224cc13f88e72986209c417905b0f4a0d0c15d836d11190d0e008827f11ce0604019803505362074acc41f5802224cc02e827f001e06c4473820f142652144fc85ab03563e8a0c0c01104fe003c02e8181074a0ff42c185a903ea28144b5834313da16ac42289f883eb160c2d483fd006a00dc0fa835312be1a6c2c2435387fa07d40c0896704fe234c121858300b2017412d8035006e563a0fac5830b5209fc02c805d0302096c01a8037068607d445f8895116a090cac741f58b0616a41a1827f00b201740c0825b006a00dc0fa887511b107d62c185a9068607d42c8823d03ca0d4c5f1884928361db44c0949910fd16462c185a9068609fc02c805d0302096c0fa8011006a27a4ae083231f19160e0c083fd03ea160c2c888bf101e16f22c8c58307fa07d4008859112d623144078d3b13d916466288be28b0709fc0c0835303ea004447388e111aa1a4430e932d112912362ee870a886725142d5894287fb060413f8059006200dc02e843307fa096c6e643fd86a60ff40c0898704fe235411e88a688670d4c1fe8181130e09fc46a824300b2060413f805d04b60d4c0c0805900be0f8c23a8fc887fb0ff413f818111c218740fa801111ce1a4422590db11290ff61d2818107fa10cc224852913ad10ce0c083fd03ea016402f835307c611d4005827f015a016c019805d091a10cc701827b059238e2219c3fd030210ca246c18100b2017c1a983e308ea002c13f80ad006a38ac219c09f110d0ff602c805f03020d4c1f184750896060413f805900ba096c1218fc887cf17bc20d43a5841e35921a9c535041e06045058011142609fc47581f517c6212440390870bee52fc1a9852713bd0d4e2d4820f141609fc475824300b2017412d8035006e113c4b7958f068627ba0ffc16b1d6507d60c0890704fe2334121805900ba096c00580a910d207d447a809f1c6d07d6107890f0a5e09fc02c8181120e2334121805d04b6016c0bf8f46830307d40088181121a) (ReplayFast.packedGroup 6 0x27cc29288b913761aa4abb888282bb057428589a082bb128c4fb83f512c2147c0d4898502ba1d1c4008de713e611342a1415d82ba26ec3a189a082bb128c4fb83f512c2147c014802b090205748304743835226143dd89fd005e00ac268803727a21f3a0d4c4a313ee0fd44b087bb13fa00bc015853113761aa44d084d1006e1f3c81f912f035227ca0aec13b02b90fd63dd89fd094627dc1fa874310ae21fc178871913e6442449343f5894627dc014802d005e462c3db83f5088e113c22489f3130a182c3188655134216ec93989e290ff00a401581628f77128c4fb8029005e00ac29489cf10fe0bc499589610a6a143c4c2844907ea1eec3a3816290ff128c4fb8529139e4cac84089610a6a278c4c2853313422f844dd480b9016414a251c8b90c0a0c5c014802d10fe140442487610402079446d81e7128e210481f87b7110e278c2518985005e049c44686e912c218441ed912129ba249c4f9910913f9221e2fe86e32362221a374c029005e51e20fac7b703e9128e25186051171128e4d0868f111a00bc187802b0dd2211c3e984a30a6226ea446c5171341221e016802f0d1a15e243fc68f134121ee87083fa8017002c8c44875801656f22e9c00b0ba521be00593ca90d7002c5ba48698016316a433c00b2a652196005938490c3002c8a644638016118a42fc00b224d213e005942a908b002c992482b8016468a413c00b27f5207600591849023002c9f1480f80164cc2334c00b0cd1120e00584828fef002c7c447df80163d023eac00b232105f6005817c8f57002c81a478f80164252013c00b004d01b6005806c8d074304341477196fa08ec58b46838d060b640bd875d8a520d52341c683019e034406186630d3e0d641aa82e51f5e08bc851948f21111a7e294817a8d071a7434f86830eba1acc36786cd0aa2422a3aec69f06aa425c2bf469f8d3a425c16c817b02ee13b477386d08d07002c34e86832b7a0b1c09b90a10d171a04368468380a605da333c1ab0c31198e31794b28c9f1a348474619a18e439c56a45d18d0619fc33c95268b9f446c9db45bd80160f348b745b99c5205ac76345b7823e12a42128d348b3f0d1c931435386a64aea1a0c68f06810e9631883a4873f17d41cf41078a16041a2c8c5fd2849163619989b48b0704a49c8405b8d3a016a2c0c0b52ad915fe34e922e89871a74908429d8d3a0a72252c13102661b521f4c69d25090216042909c874b0f64a58439f8c3245021cdc69d25fd0e5e35487d4870717ec98a436786664572140c5090fed06a631884590c1a0f6c28f853128fe105c1bf812725d64e842228bc90986473ca4741a78e22416c13192f70ba20b320bfc3032951041e34b92aa8073002ca6d914a802f010c02480170072041c1ee8445280a18c431b81a702fe238c5ac834d1056216c3d2906d118105fe00b8039020e069c0bf89b90d5255dc458417f82fe00e408381a9229e216438a953d12b2565c4ab41a98072005c0248043020e0f742228637137a55bc42b8807280a237ca23896302ff005c024804307ba05fc1b6841c834f012402183dd088a18c4a02817f00a2004c43e887910ce2224ab78857100e511c438808f0839041e2988016820b1a6437c409da29e4a0449540999dca059472a403993c200e450a8511002e0a0431e863700a60144023817919d63cda01cc039070625c201cc017050218dc5008631141e18f4476885f1126278422785311392143c02480470072010c0228ee11f6e40647268105020e06a40d383970736027404c4281808601248e4801682ff17742f08444802f005c140817f12e10a0600b8383142a0d9c140438380a2004c309839e86cf14444f04281802e264402183a51ca905fe4c883e913c1005e00b838302fe0d9c140805300a2010c0bc89570a160e9471243fd82d63afa1c1c0510026006402b838d27a505fe1b38281002e006402b83e3071611241c183e300a601449ba83fd07e205fc7b543fd80a601440bf8dca8707010c1fe4281802e0d9c00c805710e6260c140898d07060e2c4a8805300a205e49ba850f093b373c7bd843387da3db21c1c01900ae0f6c3098b9285035604219401786ce005c1c1828110e623dc21988530e224ce44bb4433a502245a140c01706ce144421983670706005c021853707fa012422682811212167c47d89050d1e453c429871124b2226a140c44d009212744b4859f0502258a24ec4810c224b0c830808702760c5460a924485030a048a7443386ce005c021850d08920ff672683a580a6014402483fc87070d9c00b8383074a3fdc43943fd82fe56da1c1c383002a004c1d2887107b6173a1d2c3670706005c288805300a200540098043008a05e40a38d2e870709a42b285370d3a1adc978401786ce005c1c1898d074a25b41f4c44900a601440bc850f1ef50e9602880130c220e7e04792c287070144009860f011e4b0c30786750d3a159400c85370d6e4bc4146858086f301240228378802f0d9c1c1805300a2410c00b8a07089a05fc7be4017802e01540cd801086f312041bc4383a08626321b3c97d06ce26621bcc6b709990db60288013011d0d9e02980510032015402b836d2656256c1c4904313960e0428a836686db014c02880490086277428b81792b6e38921b3c049008640447228425201d0d4e00586332112)) (q (ReplayFast.packedGroup 6 0x1ebc6f38b5285d3141c1168325009e2d5c90f8b3f05d21df442c43e9809e1eec5ab43a1809e0b2c1aa822c85d3013c1d08b5684d709ac0ce422d95f208b45a982e915ca098415e804f16ae0ccc3558b33223e4df43bc42e987d209a4216859f05d22d522cfcb47009e2d5c1878800885b0fa40278b5706661aac134869d009e2d5c45b86a316aa363c59987630c4218a45a88ad308521ad40f681af10bd0fa60278b5706662c243e88b5505ee0c7c7f4422d95f208b45aa804f16ae0ccc37f8b32845b08b457c93ed1636013c5ab83331666145428e9008845b2be41168b0904ca013c5ab86ab0c360bd49aa8a26845b2d1c0278b5715f21aac19990d710a61c4411683e925ea2d521f4c26905d30c64174934907d108b60278b5715f21aac19990d710aa1e1431f8ae52b660af42cf822d15a609541218fb8845b06945a3804f16ae1aac19990d710b61e9442b87c10c3618fc0f686b9165211347e992cb288a08ac11680c725fa3f5a116c1a5045608b404b8639085a162c5a8459f95f2013c5ab86ab0666435c42a878515ca56cc0d282bd10b61e9431f859f0d722b4c12a95c48d7307b431e8a27298e08b22cfcb470c7e013c5ab8af906662ca43ad90068153120435d404f8a662cfc29a8b290a522d1c0548b53089a2be45138109009e2b4c8918b090b1211c48be932b16aa0bdc96c45899dc644c47be40a9967e14a45a3804f15a6448c58487d116aa0bdc8fb8b32809f289c027859f16a1013e29a85890152013a2cfcaf903561abc31285330a6a2cfc5948109218e0e7487a88150ce21e2c2cf4589a2f208141a88535144e428c35c8567040a2be459480a9013e162471d82bd15ca1a7413482a103fa1b422c4c0b1015e007403181b0809f289c594809f040a2be4214804f16a609541218fbb1c6e0ab405880af1da2006c99340a995f2289c594809f040a16245a88567015210a45a98255048638dc05780c31e8d02a65138af903aa06c4054801d0162383c0848533167d013e102842916a609540274589840a16240d592391c6202bc0618f388743444c87c957916522d441d08b5290074174884477d8e2a41bc3be48019002214c388926116652006abf8af88feb1dec9468af88fa3379c513851d02f6050427a8efc8ba70f7c2e947cf8a86210c37347af8f5e142c2a187f5207e1eee9408af88f5f11343bec53116511d8ea7492268ebf0a8c34e806703b64e8c850475b9a8e4b2c23c82c980c20b222d5c5ab25051d666198bf7089e3082250c1090fa10f9630d81e7048e0cb417991610942205c41283e48eaf0d9ca0a884125e51d1e18681e725411d1603492328e2707740f182a086ef0f2c1bb838c8dd3030c9c344e1823e0ec425484e08aeb047c27091af00bd0bf619991d12afd069e17e81a68217091c11d8b808143159434d8688800f41048364003839e15d2000c1bf000e1cac05080010006042a34bc1ed045d15e60ec829c8ae71d5c429452f8d6a16cc34d86ce80671a642da90bb266a1d6489686cd079a04e401944bf8d6a22bc2da83930d9a133c25543f78c620f6422c9555138e07841298065018a4d0c1fb844526c64fdc16d84be8943079c30d82472a1650da1fbc3d9268603145e48444847b08f4a2f43f58126025400d9286850717dc5c7956e83f716ec32a41f58d661b420d4c2c5214d058e03b814682bb06a418781a902c607d428b851912a6057429489b082bb057429289930e86438c2d488570ec222a4014802d03f608dc12385a3134d07d628b852712e5058e0d486df0506058c4d383f512e607d44a9851b2b2612840ae802d0056129c1ce8bc91f3a3a7c7f88299064507d630181f50dd10fd6016802f044234544cd4163805200ac2fb86e710961d140b14283805200ac0b18747109a489a0d4c15d050606a41fa93ed005a2c2c30788a1116649cc4018529207e453c46343f5915206a618586a307ea14bc8ef89a7005200b412381fb0ebe1d8c3d787b903520fdc293897e8a5f4fb44a943f58d464fb4014802d005e0fd44b28247061607ec3af87af0a3a15cc821895c87eb1a64989802d05e20fd4389851d20864fb401489e71282091c18c85152ac237f21fac2f10c0e00a401681e704021d7c3ad87af20e249cc7d391df12450a0e0ae885d0506133c27289ab13821ab42978a031186153c1fa89eb04421824435898914220e7485f87e310b216ec32a94ff0c6623921fac9ab005a00bc34986010af2413c1fa46678a9e1972297c4e5099e230c4d589c102ba1ab42978989073a199c3af9175217d199e1238029005a199a297c247005200b434b852e8507149c141469790ae1d8433341a98bea06a2333c30b03f515ce34985728a5f24c429795b114210a0e0ae89890cce14944e089310d2e27ac4d587cf0efa215c14187551216284434e87ba8f9f1a4c016802f231615e430088c28d2f26ac34d86970eaa28443ddc6b30d991d561998ad48d2f11fc1ce86ad10aa45d4258810911150a0e016802b057a098434b828287ef00a401783d70bf2112c1fb46678b52199c4984743907a439c87146679312057444583310a5228443aa839d0a4a27022bbc10917e641fa110c5bb0441128e1a48666894314944c943f5805e00ac26784e5094211fc4e041a9805a00bc2d5857682bb128c4fb87bb13fa05744e7851d1bce) (q (ReplayFast.packedGroup 6 0x1e8a1e4d06108324b0c24383c9245525a683a863f05d2096c7c38967821a3d1a3c3c7871df925960ab81591b69258e0a4814b1bd5258617a830706162b724afd0271d46053478e495585620ab47ec46f39dbe3b341548ed48517389c77d81651d89089e36790af051503162948955044e41d435980c50a461a6437985df012a07f43d140c58d66452c0fe85350189257638485f092ab154452f49539c9e3c740b28ee281330264790494f843a4142461c8c31e8d252e6e5815b1ea924164828f7a829f053c7ac49499dfa3b1c0b38f688c83377c6ff86411bf1250e7448ea90c823a8a113c2270d66250c0998549091613bc8fe8522928b1a7414986ce9287089c3598941a29607f249ed0271f9a190481542278a52089a49dcfcd1d1212647e24905920a39e2113c53520ea0ba431f825d044d24de34486cf050e3b6245fc63f0ace1594ae98ba8844f41d40628a5f0a461bbc113863f22e1089e91e8937254e02bc05590010c76089c45f493791a22382062ca5f247a18fc2388f7d11c2242495388d0806b031401a4909ab8e3e0a0fbcebf1c46059477a41e983ee07a44848fc09267529c18f49319d4237dc0a48f1a925b3e147a3428d851a485a495cec302d63892494ca2323ee2882493cf611d7e059c77a49259e7a37040ad8f449247457c97c491d8042233a48cc61125850f9e2f183e6922f4b4c2f5491594b229845298a570a7a2952489c15302b636c2488c7af044a0352487d089104a0a82486c2f5061e0c2c58745eb8bbe17ac20b441f86c23cf214dc5df0bd6107a135d0a104d60a6a485c2d9063d24261068fa0920f052c77c4905829a3bd2481c827214123fe3f2856e91c3235c470844b151d23ee29a95d0824300f40904041808200f475e489f89e617c23d1c7a3113e532472f48f985ea0c3c53a414f9b9e053c77c41f783ee07a2118d361046123de63f8ccb18fe112c65048f5a7a60242479c8f311ea368c0ad8e7c91eb0564a378dce91e7370ca378e7091e303b4a8d48ef9cfe37440a48efa87870f0c1d448ed8292372a475c0d5274906860c381a091cf1634527832d14c51de660f844d180509e6121877884ef09e47348e6f04ee39c2472d29703b2485c34448b98c1e4d1a090c041117104760908e59023a39ba470c8d714fd235631f8bb7089a2ec205dc8d5017e02ec6e548df85c61a2246dce591ce605ac70048cd85560ac47d445698ad2276a45dc1671dd922761238a248f8b090c50b479b9e863d341b18f54807f00f401f456f8f8a2274708816b1d55086610c8254876f233405f88ba805b00b42b783b70f3500fe020803f1d910fa601e88da84fb0fa4794427984fa09e413d8f2691bb38dc78281651da116e62dc8f6891b3236472f48db80763822090c12102363ad23eec0430fb9236672c81651c0123566e080bd1e85234e46a88d291af113c2268a7887fb0ff471148d5817a02e46ce48d39b9602d471148d19dfa38a40b28ec687fb0ff47b048cf833a0a82060c043018201b2466d20d20d638ca464c1d903be0a82463c6e30d1a48d2462c2431599230e7ad83631ea115ee2bd8614917f07bc839822e8ef318fc9a2877916fd22ee05b8e228817102c9cf48b98076382a45bc0d9021d048e091811b1d81225e1238243112d22d6112835091671834aaf48ab805e2e62453cd431a56052c6a6441b8bbe17ac20d45d1898217422bbc6a90aed0d264538a51069228ca453c34d16cd228e70d8eed02ca3ada44fc14b029e368a3d1c7a31ce122763e2816902ce3822000c2090001226e11190c487e30fc42498d2914f604245f548999132226c6fe83eb1be5226e1f683ef202d22668098df907e2409a44ace37084a3f1a448c1c703963e4a0dec1ab073a06f2446d5570e15222e7c1815b1ba51e1e7c1814d1d010c0618081e70c0a43b4166462b848e2b3a2eccb1509a22c5a019c6b50065028e09a80d10145084e34e9508837b027c315914904261e1c2ec81bc8017010c0054887830e066a118c5eb0bca1112041c07d010608c2221c0c3271a110ca1e43c580920f1468f43bb8776114a441c57d214521fe09b84ee90bf1a74914485da3060da23c5cc810f15210e23f86b124a509ce00e8272904b06340da481795ee042459e480b9ed60fc46e5480188922caa3fec6ab0d4e1aa460947f59e1e3c441f68db68eb7113c3ad44e38772138a3eec0c500d91f4630d8bc08f77143c6b44273803609ca216c63508591ebe02381d700d91e2ea48935b02021ad46234189831206823bed4330702202a3bccb9d08962e2a3adc44b164d15d625485748dff01746248c6280bb017461e844d186d1aee7828f1d0c823c8a2c0ce4f0b0237e235cc5e30bba2e822cfc02f005a00a46eb442d8d6a16cc86843e99ece15bc7ae43a19e963ca413d8e7285d301ac03384ee845b088c21a85f0809f08b409d82e9168e013c5ab8525144e2cfc9ee8af8845b0ba45a383a1161208b4192804f16ae22dc59983e916aa147429387ab16520bc418c911315ca1fd442a43e996660ba45a383a1161208b4192804f16ae22dc34783e905e21eac282851b0a4a2c6c59f86030d52497a1f4cb33045a0c940278b570a2e49ec420903f07d10ba61748b3287d31ff457c42e985d22d5451387dd07d10ba628582e91636147c1168325009e2d5c513921f167e) (ReplayFast.packedGroup 6 0xaf417e46418d6e171c0fe8699011a342c0bd8ac720aa4bc465c864118ee0c6416a9443087e0cc4739464186561eec5af45c789d21adc04682f1099e12040fe817b0b8e130c3208ced19c22a7c288955a8c8305ec3208e471799190674086410a1231a2320c0f317a9171e35b831d0d3a4bc41aa843f2ad60a1c08689828b2b02342678d0b1a3633bc2ff920f244d160627486b725e255ac16a8167275e3da2295c5172186193c02742798d36182413c9389130d12ee2fe804e89734a7c6fe441b98a631a463142e7965a2c841f9804e85372a142248a9284f3004434d91b9051a2dba118c5bb27fe21d210ccc75068a2b12046c29b0432049c1bf808d2bbe18fc1188b630ffe106a118cd95024e0dfc33e85650ace19dc31f84e709d200d4895823105ce23da10cc531084212e40fe821904f20232259c1d9051909e699e91db28ca242210cc421097207f4377808d1a4a12ec14d84a70a3e13d427994650c7e095410c820506b615bc4708278806b010c01a442189020c8c18f86b70985087e10f821b0b4d0d6e10b821f0be10a6e31f808d079a14c43d6420ba29e2972046c08d04162ea42ad8d5c8417023431f899f2bce4d7a103c6d7040e082c71842799d4616044e68ee284273a5c6f781491e2502360bd808c82cf084c13c816702d2383a13cce1502d63ab2109ce431dbe0594789408d853613d432086c509d255ac04686410d960a6c31f852313121bbc298899b1efa3d1c468827909e6043411493fc811b0a6c27a863f011a19041e8829b23861aea060ce211d7a0594779408d8c821b1427486b707a214ac25986410d8a13a4ab582130c8218fc1e8852b0b8e1adc36286cb09d202347a388d1096e0304086925b0a6214cc1ad85a7084218e49dd801f0161023614d851f0a5619041e884e90d7603041db829b080a104435b86c503fa1b2c08e82130c7e171c240925b096e0df400080470f5e165404682db25c91aee35b81fd21f50d6e16a891106b514ae32086c5131e190435b86c50d7614ac97588d10d761adc32081fd0d9604740eb92eb076e000235dc29b10461aec475c4f511a1208e05d86b70c8207f4365811d03ae000435dc6b70c821b140fe90fb00fa1aea259c6bb00ee208a109c6b70c821b1447585c10c220a6c208858709664bc4109921691d70a6c475894389ea43ea475c6b703f9208e35d807d11d51aee076814705ba4bc2320c9910ab6264435d92c70c81001641180050e791aee14d86b7128a250c0a484f50d7526464c884f50535264614d86b7128a139c31f892d238643ea4a2c945190125b62409060918f4024772816b1ca909fe19c827e8b9f186c2e745fb8a2a36422fcc5fd118d00ce3058032847b17ec11e43e58bf20f921a9c04706a52506183928c922f046c97348bf819225b21e4c0eb079122de08d88b6908b19fc0fe42858c460a1241fc69d108907fe79f81ff1c310a6e35b829b27522502295c48113210a6e41f852b05361adc25984bb0a624a9c4ce89172566018c45f89a0922f14ac48b89a193221b14496499da0c223444cdc8e11ef9264634480ed079120fe0bd89088537266c41f84e70c7e264431f853108e20a6c4cd86b7063e4bc41ed943e933718fc8ed8988932b0ce46a74993866a2dda4c8c53125a1263e274956a931314c4238429ba5a60a6a4c3c69b0b821b3a4c2ce9f1e2e05246fa40d181a211e24c1cfc31da20aac7dd49819b56055c72c493d9b3a055c70049159b8a07e479449079e8e38a405b800085530aac1548eca91f7245454385151541202e49e894302ae190224ec49d11f6202a062c981018a39f40a98e5e818b26040628906930339c40628f589297252c7bd475985c60d52219c75911f610ca3acc759065a0ccc5ec47598eb20c9c621497f83b2068a4bed40311e5103e2079534886710cc6e749759ae225d46d881571cbd25d60a8814d1b45068e13581a292e738146cf81491c2525960a6896492df572c7c1496da6d24b82190c93d0c82054435d408d811a209c19047098e123a024b5c0b9017e38da116c22d0b9925a61f68f6e92ab071c0e08f8a922b146428b8a7a91db3584790425b9dea23b473c407584b64ea403a48fb87de0fac6e348df8e0e237a12dc52904b51c260ac8f5a84b718fc12d907511f51bce00e8ba684b701d412d90752399096e03a825b07a221fc27a890880033d1c71481b71d8e000479c426f84de009a20aca9b156a144c53f41bd868e06f212dd07500ea473412d43c980ee0b740a3425b82f601d41e4825b00ea0b6427e84f5082a1a6434e8d30882b0ba435989370bbe55a418f43c989ea23ca12dc17b0d6618fc385863b05d241d412d892c836f3d4476382ad1e7103160ac814d1dd901d6294863f20ea23ec359807520ea3e1c17480c50c7e097445f81fd036e18eca9a84150f0d06de174863f018a41d412e932b00ea448c83a8f870d660ba445f81fd063e1e8a03ad0751f0e0ba431f825b00ea1b2c4964075818a4cac1e4807505d218fc83a825b117e03140db87090de61f1678a92e48de71acc174863f20ea096c45f81fd1f0e48f446887c51e0d06de1e4853500ea41d47c3917905d248f40db856f122a1bcc4aa8f3105563eca1e4c0c526561acc174863f20ea096c45f81fd018a25a41e484f120ea0ba431f825b117e3e1c1a884c30646)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f8a100c1a90dee08043d581a90dea14ea151cec31eea12a47bf420183520e9410082a318be2ab42598b4485470414309838306720a8c1aa95151eca0bcc626850718750e0e5358aa914fa0f9451142a396822cbc58b861b089e141c3ec4201820a184c10082a314ee28ac473845a85470e0c15184b38656116e17995148547315c1518c4287072cec59082a389a2141c7bf42018d52041430985f30bc219d434c85950966239c380845b10ae215409d87610fa6140c27386870cfe0a8c3af8191033a0074049820114ca143c0a7420185e6079c1c1820101122a12259c1050bc2184c2f98339096604ec281867f0912031407d880d205a0d5418895148b2b14ec281867f2922031229dd37909d34db4479445b8d521c0442a88530fa6416c273922514d229bc532845b2065139e510804f23c22872259c6a906721c0442b880727ba0d5421f84b31ec63d9430d82470a761912259c35515de2bcc2838f6488b729a4537838114c90e9638c81a983520e943d5813b24ce33d46868ab527ba307a1d2c1a924ce319417a8f5a859b17dc30d8746835306a414482cd0f5614dc21b83a508b64734210c88b1eb50e961448745251e3e0c41d920106bb143c64e42cd86ba3e0a144c2cd1f0506a629b81a929fa3d641ee81a908421eac2598143028a04ec33485ff0a320a2453f8bef27ba3252144c6310c1a51fc45983a520624bacad78289102112cea7e8d0d169a2ad419c8f530a6e0b949fb9379206e3292248c1eb2415108621081a909222c1c62c8c6718ca29b48a888530e22387c6274491835212442598a25156e2a94196912910a6416c388830089670d546a9449199ea34345a68397156911ae19c8f5288cb264c7a94421a9f206a60d48f8288370b1c32043f3858e0b141f942d390ea1b320d4c2cd06ba1eac29b814308b21174230937905a623cc0d491e687e711ac232806c87433bb40a88dc286c701a4aa3435d9eb6142c1ae435f81be546a1aec51105ea3152188c31106be0d7479d43119e960d8c79f42d39186194c36a42cd9f0214ec7be42318b8608c2106cdbd1c4a083479b4279818e0b4a10cc63323d2195a02dc3cd27f100de1e883cd0cb900d627a90008017455c27486b70016108434c81fd25e208643058de7096600d402d8310806b108434c821920aa002c6f394651a4a13a435b84e7006a182c29992f103fa00dc13c831b29820a1c13686cf0c92194c8d283552a3615bc5368a7f26fe51cc3fa42198d6e108434c92f1090200dc005808d043249a416a82550a6252f44304219884200dc04686b70d324bc412f800b043214cc685421998c62d2c0f3823705e20cb426582cc84270ccc5e94037801613a435b80370432084c34c83190c16379c9788311a3d60b6c3678649113d086601b800b09d21adc273808d04261a640fe831904aa4cf4891848125e2239493491eb05aa09c48d2843f006a15bc5638a4906660e82109c6bb006f14cc0058037063e379c692850509d21adc2738699006a182c0fe84cf25e24154298946504f20c6c4c7828704da262c1aa912d0b521924a8d856f0432084c3d78a8a84270c4419682128623299453383f314dd08665518a89157e0fcc54b4189849e09440364037801600dc99e86b70d320234978831b131e0a1c7638355087e3d441558f68806f002c11b808d05e206246778c53153e0ce401b418985e2023400582370312133c284868f0b2a106c90e843e8313346c63a8ac5043200de248911c801714cc2e3889302f6182c35b869925e2415401b848109d2139c18884c305aa09e40c4800b12221df419c8f6892232a8c5cb8bc71676339c19a81951e51224e35d83108f5b302c65e46bb8d6e120448845818a224912188c03702f60d549ac8f6885cf180c28684490f9d00de24085c709d21adc27384210c161a6482a92f102f614c401b82e7098649a4ab582d504f2002c65386db29ce0c4419c856f232e42f432e86cb02190c465478a7f1472291c5128311155d0b9e1aa82e706520bc42e384210c1642ec35b869925e2097c01b82e709d20d540058a6d15621aec51c42e789d2171c210860b06aa002c01b8ab713262eaa01bc6b70b8e1084305869925e21204274803705ce49a416a800b0efa0ce42c0477d97560ccc19b8a2e86230f5c18842e7806e10841aa82e706530ce45d542e789d2171c305835500162eac19683371461002e85d86330cae196c2e2800b23d100de35b85c70842182c34c8de70a6205ec9789055090213a42738037098649a4ab582d504f20624194856f254e13cc9fc91210cba16a4173943b122a3cfa194ca89152e2934515877d157d00de2e3842106aa139c274860b0d6e1a6482a8de70a0a0ca497884cf17560cac4c98c4b0c664eb401b432982f6224c19486330cae1eb44a3432994ee28fc1948944928f2a5c5449591275a16a41f98abe928b0d5c7b447b586721ed2488c4c3064523de526894114c5208e2f085e70cb51eee1bf91b88f6b14242a0871525111ebe3d7832d2436444a01bcc4318da50cc1c083f30f6a16a43e9912d006e0a1c0798bae8f5f251c61c904d229d1006200865a8f5b26dc43a46d78c1a53b2320c2c500d9171e35b808d0b8e1a6432092f10dae0b540bd843f06663da236bc6b70b8e1a64978817b1e8e0c6c143835502191aee353904885fb) (ReplayFast.packedGroup 6 0xf1416983ad0aea34849bb9427132a060a2bac8f91b1234f42ba8d86946717942ef865b2bce023a453c9ef14261be44538a33019628c418f4a3393de1be4453867d0cee288c2a486cd0a96284c2f285df0cb60c7caf38a31a7da0252513c1c5037e357a511d14b13df284c27a89ee835b19f42f285650ace19dc366855d0da20f3c0d683e529de47c2509c6f91426285c2a490010cee19f436885df09161c0c4868d4c942f34746888d5894271be427a8a118fd6282e33e86772752281ea3586d08df315448e086770cfa1b442a981350bca177ca2581770cb6579a23dc05700a211ea25ec4bd0df1281631990789407005402980fa8f8b032c3e28094898f54ec7a94219898e08624fec0dd21f5132631784c893ef025487d4441888218c421e84c9a7e6196a260c4c90982130a470c9f70f0d0a6e14d88e093f3192488a49f787ea25ba4facf7d07723e024f9c01f13e5100630684010be127ce304860d25824d7432e49c1877227024f8c5ef13e2140a1afc5e90bc60d7a0dcc5e3037127c633f93a293df049c1bf937928a217aa000c8d1000127b64b6853692bb0b944ae49eb82f623424c0d1010a6d24f6a3d88c2882b10542878511150d05ae49e8dbd02d626042ca493d927a389245dcf5311763ada4f4c17b0e4905a60b48eec93b348044ec49e782f643ea4f2c4f5074926a628f89a8938f3d6c4e38e8086c741841b140d1887603424f1ce3d1dae059478441b9831606e20cdc01d033525964b28da702a2398a4efcf751cee055c6e448e191c22aca4edc08d00e91c963928f5a93b33dcc7408e291d8e48140028f7693af303c1978b9693ab0b6418d49cf8d6e139493b49cd8d6e1a64381800b0da11c963928efc93973f7c74681571bc5260e4c189cd02b605646d449b9939626e40a981591ccd27366f581571d29272e7868e95029a3fea4e4d40102a9271e0a58efc82ab3d6c6e981551d0126e67538f2102963fea0fccf991f8207e46f641b9837206c217cc5e3237906e617c81b8823b2b6458081ab16b500061db811d000100b60e4802c89d339d40a68ef0829f13a40a748cd820203fc03093be855323341548ed292270c1c46a46bb9bd226e478543a19bc20e840a8814d1b490e866d981571cc1053e0a78913074112f63099378875f0ee41d7901e896b12f425a412382461aec08f8e58937726ec7aa49c387721c824e0c3b1076a40324dec30f15d1074e19681d293773bd40a58e7891ab2edc29c88d524dd1f1606587c49373052474945478a16151a164c06305911016317860d018a1e8c20284112742065c899865b0b8a4d0c12944ef827213ba13ecf6704fa3d7c79a858b1a1d26de288850b18190d76288835c8d5f0794159c6af056526d60288ba285671894159491b84c20af448d49b38d5a352a2a3c10709a2151a4d8c44d17d118b63168c7d089e331a316c44d255100ce3168032935740642548ee093534db407f848920c116fe2248cb683f718240fd43878d3616fc1c349a79dd63d140a88dc09347042c58e49a192ea0b646de498b8c0e15840f286251315267e35686b1185d0ace0d5832f04c20af415947678d621d9a4cec32f0c4a493a20ec4670c1a10724cdc30f2ae9264641092911629263e31c949e93174c44a574989905e43a24c3d199233d251634e8944930737f47fd81551d4d251e6f7900902ae3a5a4a2c41b0da10ae6132923f231e0ae20e9c33703a524de8e285fa92570e748ea48b3865e22ca48dc6b103560cbc8b590c6922b18dca2d49118ec252ba02cc24700b120b6892882d21b90fde30586990e324c641fb47c781721f1c8ec48e5a0b2301a46bcbef08962ff2459d4af0ed2493a44fcd81128120be41787a52b590a161ce8284912716a43a1488b86364fa2432c6b50d364c2a209c095011e033497284130c1a01ec20b486183da094a408d3a907491fd6358826523351ebea7f8d05295d1e6e20d83228efb1b3c16289368ebf032cafc475ba16e48222f3c5e10bce19523a3c69d21421a0436747458cf219fc36747098f8a025237bd04b0c16095235dc1231cf519d66b6927b153d195e34e95268c8b203c28146419e9e39f413d8f2a8537235c14d4375830e57720f9c3c706e903be97182e103e603bc01345ff9326239a2e3c91b0212265a2e1c6c70d821a2220fcefd1c5205a47b4431186223d4c20f8f48897712ec7f6459592563d9229dcb190eb62d2a273d3d5194a145467144bb9d22124c24a8e8e89671264752440f81a6103a066c0cd081f103ca06449da0523b942549022874b1c247c1438387060e9222dc3db07ba11c2219c5110a162e521f8c5110a1633b21f2c0cd25650e9621f924b158d0e0e21f833f07050e6ea9c8afe87070d2c53942018c6621920a1ccc102862e520d4c6050975050e66d8c0d094633a2082cd5d040206a41c187ab028a050c082861326f223cc082861326f2178c2ee8719027619d49b6946b01f641941cd806102321d1481690a306b21e6c11780ab08460f941d28b4e87cb02ec18589251eae091c12283b913aa276422a43a5967a28949ee8af6870708040d48675020a1c642f086130706140c2449395018a0fd407d8745205a12744928b19048e328a1c1c1a90cea1c64082861326f223cc06f80dd01f601a43a2839112960d54219953b1fca3b5c6f28fe707e2)) (q (ReplayFast.packedGroup 6 0x25400f9506836703fc080802308c9043629384f50a4a00049d980410a7222bc0ae846b01c219dc134874103f653ec086838f261a0e4434285e3004a1b5432e83ad0cf6529c06b81b3091635cc8b288ef11a6048409181e088d71a7407041e1838612146b193cf02ca472a020c001008211ac27a81e118ea346c1968141253911ae020800104b207869d985250a4e3df40f0859301ba4802020c04103c3149427a85668083000406e84f50b3e149c27a93b31ee60374020830f0a7209647c08f5b1eee3b1c2db81e10916047c2708f47261a14bc3f6824b0492057489a446580d20e2222bc34b26750006294800087a719c41e24357806a237a146c6090cb101c6187946680031494000807106ae149c8dc83d3063e24341aa828d23423d4a1e9caa115922a545438abd145229d41eb8627126d0ede1aa88ba86af000403880e1006a149c27884f523721a7413487410d0a0d5c24585c30bda19721abc2f1135a46e428286d50b524b3c1ab8ac9152a2a1c5558a61076e1d521abc677237204340f6867b06ae32ec6488c9d17ea320c659847f125649521abc35719b633dc33e8b4286af0f4c1cd81090112300c616839d1b9101c6038800084270d5c232407189ea01c4109428d86aa11aa109c21306aa0c7c48688e71fd1084e1aa831f121a22ec06e828d0f4501c629384f50a7201c4070c4f50646127c070856b0f46082e164809480e346e434e89ad0e820bc4105807114a22a245418213150101c613486850cee1a744d6863f021a07b433d85670b6e3df44fa8dd31dfa0a64796807108ad082e17891b90a0a1a2c2959291108240fcabf820a8a57180c5518a2b157e2a5c295808907020f5c43d468b8cee04340f6867b1ba625a47be4685806a1a7406e956b2652045c033891c8cfb02241c08dc68cf700d43f287c501261974379822e821b00d41ac8241021a0be42b7947b2ad519de2f48663294d185630d911b1ad9161601a8131203a170a1e9cdab1d7e0fb475d40e1893e1d0407091e70ad50eae16c85b88707484c2dc427d908240fc897956f0d56295a0f0c5b71259000613e81e1000219da13ec3d30002078437d86150d3a149427a85270daa1294366848b058a0a5407d86b50e8216140118021075606d41aa838304f919de30a80dd0a4a13d429486d509161d04acd83551176298c53b8aad1546172c56443d38002078430a869d0a4a13d429386d50d9a129424582c50d6a03ec01183ab07a6429c39280cb1259185625281008b670254a3280630b65078600081e08bd72a7c5248941087d177e8848a5283c314a429281e08b6f23444a7894883c300d427984f50daa16dc34e86cd02561ad42f583550c2a0e0c2ef81e08c2b24b42f6d46521f517ae34e874105e20a442c286150bca24b42b3843f15822b1c56282131575179601a825503da0d6c49945df91fe51d22dbc4f50646271a05dc3f50e49000605d80008b3f0d544a44225806a1b0440640bb89ea14a405d80dd06aa25244738f6883c32aa421f8ac5153e548c53940bb806a149c29484f109ea149429c85df09861ad436083f502ba4b3c05d410da18a090205dc0dd1ea21c947c081250532270405d81e1286a40b407388d301f600845d389550b6d02ee7c08f51024a02ec7a3810d03da529c2f28225007e167a2f2c0bb1f023d4409280e70b3d04361ac810c8bbf03fc07084f50646127a2cfc59f1ea23e0444889c10b6f48049e741d783ae243a2d9c7e501260254115801d0eb5164e64e844b1991159e87d87e50acd000600089428b0f0ce4abc456b8cf61a2a000c56b000115d618794688ad713d44e380350bba14a42f187e528ca1c24049861500c600742d984f5036a08bc120c3591265044e54482411545000600081128acf2344146c1152926045a089c4f5138d000601a85290a4a149c27884f50fca519410a81130b8216cc34d8587051a025419185c300c255ac487800084832afc1208ac8876f215c429918b22d21c441db9021154e2ae441e8a90876f2a743278aa08227519427a87e502261ad431c8593006a0edc32b831d0aca1b4433d835920cd159601a86c702550ede1db856482271f941db89012bca024400f801b0756044c2b2c8d113b1085601a907881a3154c06841b9842a06e2272c9cf13990ffe354899e80b7153c02d41f387fe07ca1e2c6ad21e9077605c85b6835b25f4062418399162f4c646412781a60f3440e40d7929e24ca005c4e5001500e60ee829c806b35740bd86f9007200d42a48a11142d00d601a8a0b0cee19f4368803502621b3406b85ed0d0a0bb41498e2c806b00e437c80350fd500e6093837f0072060c2a4854f0bd60fd20c1c039141619dc33e86d10072035c2f6868509160bb201cc0d7024e0dfc0c185490a9e00e20c1c67d0bca177c33b86cd03064fb451895112bcd060e37c81832296152c2f680d70d0a0bb433b867d0da214e40d68d490cee19f436885650d9a159c2f285df0bda1a1417681ad0cb647c472989ff075a579c2b5832305224bac04793531a46006c51391f9024e00bc091804d0fe235046cb84e11b2506b62f285df239e032c3ff80131cae1e6a0c1c6f909ea06b201cc5eb26ea00e206bc677144619f42a486d10d9a078c2a589ef14261be429c85e50bbe229c50180dd026203ec245801b01ae1c0c51980cb2a56) (ReplayFast.packedGroup 6 0xcf413280e119c20b045e1869d05e614cc66b80750d6204240fa82bb056a1e0c82d94a885e70bcc59840e1872a03846728477180e5274598447793321a344358cdc81c30e540708a9a872b0b045e18ce30c1600cc3818cdf16620e5431084770993002c264447799ae11dc54d439585822f0c671860b0d3a0b2c672862f0d661a7c32c94d715350b061ca8ce5065a2a6c17d916d10b60b021caca9b05f61e4c3c28c07199a14cc66b43678d6e1702160d113197a14c49248cd681c30d140708841058245b442d8c0b22a232f42988cd68583050442840e185ee0d9c60340a5848e02945908533048e2874577835d02120294590863f0a5214d458c8471162611342c440a5848e0294581861b05ea2bbc355826526aa2872052c24715de18fc070885b0f4a0b0434e80a504920d72160cadf143a0c1c15e94b884931adc13485c0814b02941238b03143a091c26b8b1321c6214c17a832d20b6050491f8aee814b091c50e833909ae2c4c871885b0f4a21643a888530e2221548ba8785014a1aa430d86fb11422294125824915de0424666930315be04ec134849f05e20c641b48b1f05821d8c9db86650aee12c41ca872089af091c052852716310296123956f10b21c5405285410a162c52052c247143a091c45085d9114a092426b940f0e5255bc12186af084621643a8824b06722bbc084930302e604fc05245d98d52129c12385d917a11abe29c84a70df614da1aec0b10d5e327428e86af193a21ec5da8b170d3a172464f876b18fa189c37a94e505e20c6464d884506ba30ea43dcbed0b92327c3578c9d01622c5c82c86a319351dae29380b08e17147444546af849e327c2e4c5290161093e3578c9b14fa2fb41a580b1049e1724420903f181643e463e8c9908be16d432e45c9a44e321a280c34b0d561a4418482bd283e14042e490d52442216a127ca7d17da0d2c11b8b17061a093c5da8c6f057a1daa127c2370d5e326c3858b7d162e21ec3108c9904a2093c05889590d3a1f7c4d6487b861a29f45f686ab26011c2e89b8b168d5f29f45f686ab2aee2c5a1aec1e7254a5202058cc950d5e327c0588b7d14fa22441ae912318750d765da863b0d660b2c17d916d109a0d7434c888b0e16141443d435d993a0d74922489194fa18ec34e9427064a0d3c61d8bed05ea52a4838879d10f61a74282835d29ca2c5ca408c9a90f70d3c61d8bed05ea52a43cb87150d664b349838540908b0ccc5f646af94fa0ce458b830b0d5e326c41dd57920825202357cc9514fa2c5c185817b0d5e14144228c3b17da4a0417e8853176a1c441fc877f1939001e19c800724f91abe53e83390d5e379c64d957910b61e9458b877186165202357ca7d0672325437d8c9d06ba0c3c41b883b0c2a3d9461d8c9b05ae1a2464385f30d1e50845f640b181621dc43578c9c8ee302c41b2832512b221ac64b868d2b2a2c5a357c20500660d9464c8bed06a21dfc5da8b170ee21aba058c20519362df4121869f04aa3d1a040d0c5010202c2422cbed162e211464e95a90c0a248a422c2f32a52515c3108c9b0066326240ec511104120361998a188fe70c346008247221d1fb642a92808fd7141483088fa8f8b0be411747b3864e548237ec68f0df902863d980a08f532e145de8caf10322c823cdc5490df10d6e1ad865a825704ac368408181020482085c10b118a268a315c2430c551be628e86f88f0325043c08ccc84c70bd4a65415f84c603cc0af478b865605823bec5ed06b11d6e6e194651e791c3e4e489c68e130b5c46146f98a960002142c6ad0509122e87d848b0e49132635b869d0da20a1c2e04035806a1322220c0350881130601a84c08def00d44ae46f3806a1ea2345c03513f1100601a84008d1300d44c0435f806a0d7a342c03513e1101601a8404896b00d425a4413806a104a33ec0350ef919ee01a86f68b8700d42e14657806a195a248c035092119de01a920a881f00d420740cd806a03321adc03506b519c601a9268845b00d41164227806a089a32cc03511e1194601a909a815300d405445f1806a1e2a095c035025517b601a92228bcb00d46394279806a09e22e6c035108907f601a81fc8b8300d497845af806a55aa2cfc0352921164e01a91208af700d4a6e4567806a4fc2297c035213114ae01a880c89c300d49fb44c3806a130a235c0352741119601a90aa81db00d407643cb806a4e8a14bc035052d0ede01a865081d300d407443ad806a4b92120c03525d9084e01a85cc83c300d48574085806a0212090c0350be1043601a868881c32c748848aee8003146c00040d789fa0d5a05dc60d266902ae12c8ac4809b0cf4a9140418bc617a432a40018a5213d40008041063e01340f087a2809b0c7c05d4041815618fc27a8041000214e49d980e10a4a149c45782690e82057433b81fb29f60e3c98683910d0a178c00f80250daa19741d694a701ae0904049848b2162234c090820504b635cc477812322ca070ca568455009a1c3c3f987290b5e0e7477993831c4102ae02080ab11f24b62055c4f500820004278852709e6119401a80dd03661d04261848b0d6a1b541e5930d0af60e242e085e5003e008c01281b501f6018408c80ab120d01060208001021a13d41db8035121a0c7c0aa8213012651944f98a04876f0374486831f076d119687d81e18126))) (q (q (ReplayFast.packedGroup 6 0xdb430683db001a1bdc5588405056608440fe8a470b524b521b6cab3060a1c6455a8295156e21f44358aaf144a0c2c53f8415295e4fbc3274305852a2adc55983650d6628941828a6d05ae43cc52c8a3906da2ad419186d905fe1a742618aa508fa1ac41b88ab1001a12fc53f89110fc10dc6512823b03ca0a5455b887d156621ac557860106ca0c943178625103622cc1ea8a7f0c1a04821b6ca25052a2adc3598ab321e628e411d81e514b200cc3bf8ab10566291a182ca5915660b2c18f80331562379c34c860b06360a5455b86b3144a3e9c3ca916909e2043433e82870b521394552883d0a6a2a3a17fc2950a662ada14ac29515650a960f68676852b289405d8295156a0a948614295852a29b45128de700662ac4353932b14fe1ebc279841714710a96420903f2afe296214ac295156a289417f8a5927b245b442690c301750a5634c9055017600cc558862105961c6418d817b0c16289436d8a7f01120a541eb8a8f0c6225ec10a82a5155e53ec6aa42a5a37200441c48299290643ea14ac6070ac20bfc0f3898b0bb61c8c51c87650f7218cca3e85fb046e4eb4557428fa07200120eec05300a2280c703836d1b42055c72a93911c51064e005907482530c141848a2882074bac3924005800a3d1a016c28f021900160bd80051da204a40168fcd029a3c147a3800501ca3b42016c02d000a3b4402284cf0a9a1be2072c0e5245900160028f46805b15247e540058a9a14e42a980051f9a15447e581931d1200b40818fc51f923c14292829506ba077420193da852b0f8c1f788bf1bbd040e7e483b9023e3c1406d810309260a949b8837111ba3f1c9e481dc805b3f24782802d03bb05446ef402d89523f1c782810301924f2471b896b11ba00b41f183eb27663f12016c4a91f8e129c1dc811f025e00f43e3842308623f1424981dd0f1e3f3c0168f93070a073c7dd8295059d0e1601e811f005e270a13dc01f11e9077603581bb07460dbc4554193800a3c140a68fcc800b09ec2a68fcd0326001474441938a4e15347e6827b1c6e0e140c98fc50aa63f2429c93a91f962d946ef83ef03ba3f1c292843084f7030c9758ddf046609ec7444385a1823a242a68fcd092a15447e5419386fe43040c995670aae24ea0c9d0c11d12064c9758ddf04f7055c2a68fcc8327154c7e490c11d12046c208827b076600bc01e853912d61144a2a87cb0f9206ec39887a7122e0e1413a81930ada3e4a208c42327be15347e6800582ae377c002908c84f70f8c1f692a31bbd09e621b8430833710f42a583c704f104a606e8e88800b00142a98fc8800b01a4033853902523b4409b8fcb025e3a2409a8119019238dc4b583b903363f1c44a84a9000a23742a692a31f9a0f8c20e419b9f963a240cd84952ace3f3420892ac83370ee44b58fbb1da209ec7c9842b122e09d40cd808e88571cd43f884e284f70364962827b0e65107624a81dc882f182c2c943958a261baa1bbd4a31a5d0c3667890f919d108c634182c883b3146c23382310aba07642dd860d07b6563418683772af90c362338231296a4f5c2ae4231a96a07642dd84670c1a13b436583db2b1a146c1bb82312682140c12080cb0792230a179c04511a10006000855c83b307642d184670bce146c20e860d082e195431982f3257250241c6801f27690bce065931c83b3168c23385e70a3610742ae84ed09d6076402a875e83b3168c233851b0aba13ac2f3841d0c1a105c06587df03b24ae41c6801f239d0ad63fe9218830b42240c290b7293d084631281ab0b1d03a6074811681c30bd491840bb81c2313c05d82b517222cc411d817b06160c34108831917850846603827505e6339405d82b517222cc411d81e504c20af4159821119be10b466e430d9e7a1c6412a4211860a2064877882881772cc405d82b504aa2e4411d817b1e8d02ee4cc82f319ca21ac66e83650c5e338c18680e1189e02ec424864f0a0a139c306852f10ce05f205dc2f319ca0d9454d8c07064a0ad45c8823b03ca1d843b6947d042226746448cbd19be116405d42f395360b0616082f32656338a179c2b5172244dc59842c185820f74179863119122cc404482b517220d340708c4f02f60c2c11d91370eb6338c305821502420b5c6e242f399c20ad45c8941d06162cc2160cc89056a2e443148cbd013e0f5c1608ce1089610ac3e0957a85831bec0708c4f05822f0c34e826906ce14da160cc89197a0f5c15a8b91013e0d3431486db282e0b0467182f310ae1f042178393115e337c2b0870d16610bce15a8b91069a43e40198cde858332241eb82b5172218a4615884910821f0481f842f21f20e4c4578cde856b0ad45e182c119ca2a6c1798ce3072a32246158841207e1eb415a8bc305e6338c1ca8c891856210481f8a9b05823394298915119ad0e561798ce3056a2a6c1608ce51786038462781ed0cee33845f18841207e115c60342f385e633846f3860b01c2313c279859285e72cc415a82c119ca23945e142c181c2448c62742b581c2313c59882b522460c6438c8ce5180e338454d86ab2aed0ad615a8ce501c2313c6718b3104d21a740f6836719ae2a6c35491512aee214c67087110cee139c41042b581c2313c134869d13320d3c8f192990d66203c33840e1980e0ad467280e119c24424429905b1f4e2cc215acc071536) (ReplayFast.packedGroup 6 0x6444780fb008a00540ee8876803302342a88549002a0144009801900ae410c501838d11ea2422046c08d09ea014c0288177002a1572046c04500a6014402a8057011a14a49d5408d808a023407dc52710e50236022804710f202744448877011a4fb4447956f097e1bf2046c04510ee280c0238879013a222400a8051002602444388515089612342a6825a808f149402281e5013a222450189b5002a14cc1bc8017011a14c427a8873089a26ea021c9e5138d0056028809d002a011c021805504ba08ac0028207112e238a047c70f07490056022809d111203ec029805500a2015c23c808f0a6a4eac00a8013028e0b9423d8325087655e432888530c2618444318711111e55cc44040fb88ce023c02980150026051c16c854b01f60e92047c08f0aa626d4047c053002a023c07d80fc811f011404e888900a2004c02a808f04ba218c12389a681fb004c0cb90fa808b0eac1fe823500a601441bb8179013a010c022805504ae03f411d81fe81fb0144009808f07fa0eac029837702f2005438382f309fa0b6426180fd02a90ff61d5805300a20ddc0bc809d0026010c022805500ae0bcc27a801708f210ec047825d07fa11a444b81ff05b22492234c04700861a5a1fec37700a2015c04e82f309ea005c23c85310276283c4df93dd125d0eae029805106ee05e400a8013008601141d5437788ce00540098043008a0ddc1d5c14711a10dde1bb854908ce010c02283ab102223421d5c467008601141d582f388ce0bca1bbc37708ce0124022920086ef119c021804511a211a4233809d00a200540098043008a015c0a384f50a4a149c2ca82d906ee27141fe90df08e90dde00a8013028e119c2348043008a13d41bb446988d214944e28517132d124e4ba88f305b205aa234c50508d20ff49f6846700a6014400a8013012203ec4ba43fd88ce027402880150026010c02281470a4a149c4bc89bf27da02444ac844b07fa0b644a544698a0a0274028801900ae410c29384750926184c1c6846889270274028805708ea148433c9060891b012402289ab2049077602480430a2e409c0ee9022858339940b28e5a813b119c04e424f83fa428204ec09d00a6014400a80130086011427a824f0a4e14940a382c103b20244246859505b203ec0aa448d809222bc43988792b7622121bbc595061e0dda160c48d0a32145c12781d912ad093e246824f0a220a2e28b80ba849f0274060c4f51f050276271848d00a60144021804500aa015c04e80c127562784127828b12e1093e27180c1013a07644f040c1813a093c06089208517146424b8d2e849f010c022809d051615bc192848d0092030445789d321f2214c388824f12b6146441088b0849f0274060828b091a0114021856f064a012445789d321f2214c82d817f127e138c89c853709021adc50182c10986236407988fc81830a2c06080450086123400c80570a4e125c6978517049e564c272838d09262692127c48d0086011414584971a5e146428b85250a4e0304024824f12a20e7445789a4892f0114021852500a2004c00c80570a92146c5018389012223646998d73092e171c242428b891a21b414584bf8a2e21da145c48d10c65624410409d89c6014c0288043008a015402b809d11a24eaa04ec507064a0274246851100860114353862115ce435442987111042218c06084bf0b160a2c2dd804e8a0f0274246851109c6014c0288043008a015402b856f2756453c42987111042218a04ec4e3091a01244578a01110a02744298711103a22f2272c525132e0e744bb44e380a6014402180450a52138c0bc88d10a52014c028817906ca0054009814705b213d40478a0311e5138e1b28529136a0c942468053008e011443692671e723b1c0db82ad100a15c40088880891b138c02484e5136a22bc4fd80470a0e144c27a84fd126a155c359823506ca130c24682d9137a3cca2abc88f0662277450a80170c42111c3ec850b135d144e02184e309ca223c02289b511a112fe0238043008a12fa283c4e3111e13944da8015002625340a3831f04c51396029805102ee138c272813b111e149c4c685250a52271450a86270ea624d2272c4e305e6223a271cde70026014428e851f136a0244501894289af18bc09044bf9d62385c0b28ee88477225c460823b11c508d61a7823485e7010c17944938092011c2d88562891b23a44fd81ab126908d611a86b90af511de31987c483bb10940ee446780a601440bb40c18092010c02280c088af1acc93b426f8d664a52075c0eb04de051a228c69d104e043221ec511061e443c90144378c5e14ba216c507243d0f0e1e192cf0d9910ae2a6879a882b0ce41958c4288230ce45f3440586561bfa201c331064e29ca1c2c48d0de10dc617a814129521e446bc436d8cd2130a17fc21d0cf50ace18c874083cb0acc0f282ff14da1acc31f90f31472090e1218210860b1acc34e84c30cd213f42788787052607d217fc2b30a662a9452c82ff0b520c1434c80bb0b962ad2182c2b30d66079403a86cc85ff079452c8327056614d4547861d13122892159ca5903ca2adc30d910710b61e941998a25113a40ea14ac63f048e084612a800483cb296455983050e322ad417f8aa503ca29b42e580ba83cb05ec559830505fe2a943588295156e0d9419286b3144a43cc51c81e50476)) (q (ReplayFast.packedGroup 6 0x4f3c7e8805f1ff2010c76d80251d2a046c0e38fef29c613743f387e90e6e1cbc45b82bf25d1012e02f8ff900863b6c0128e9501b2046c02583b9076a0ef41d884391fea3fbc7fe8ff3011e028c7e880ad021e1cfc3c680db106a0b0a06dd39f0816101c4c140ad80863b6c156818b1f59022e13c8ff480e7017c7fc80431db612a47f984a7004a073ca71405fa57e450a012cf5b004a0a7c7fa402581c63d6c0218edb099a3c3411980b3019e030c06480051c7e37ac0b2802907823fe408f83b9098a108c2128ff308623fbc01287390e7a1c9c3968d37011608e49c1402581c61334786823301663d6c0678005018638fc0648deb00520f047fc83b9098a108c03284251fe60e8c01280431db6059403180db00be02b49c18073040a06c47d640ad9eb608cc0648deb01c6133478680b3019e00140618e3f00520f047fc83b9098a108c2128ff308623fbc1f6806507460dbc0218edb02ca1cac3d380ad099613440f244c580863b6c0b280db27361cac39d871f272607340df8ff31ffa13147d643c19eb608cc03280e3078108ce1198f5a899b43047ad40e39eb64b84011801b01c60b3c35b838c899715340a88ffa84f309e47f741cf88622f2482292af269e2452072c9631e19010e0e780e50085073e02180dd1d2a3c344dc89630192160a0e3cfd1038e073c7cb404381ba010a263c0dd138d073e7e881c1039e3eb44418ffc88730ec41da8ff306e63fba204c1872b490f062a8887e83170dcc21c840925be16640c583c1024112fe73981591ea512de04384c6892f046c015803d076234b2246c0dd26f615ba245c6990255122619c84838662308223dc1410dfd0f4e2618354837b06f4084839d07a511e619c883a88eb3c543ff94710c66104a234c3770119119e244802688c7051401344518ab20dda225cc81059e00021d0c37909fe0e8217fd47b28950bce1ec85ec851b16ec146425d8b6a2e9c3e2406985e601a412e41838c160bfc0c1865a80b3022402c442ba3ca1424a4d441b81ba07f408080ff099a01a48f743fd9ec61254739414b9dde052c73943f381da058a197d17513650b460a082d10656132a10ac2151926106c003430997d6085464980070d5629ecabb8b14860309a434e8366842b001c2998075042a324422b869f190e29ec9948beb059b04247634215842a14e436f817b0a460052116c34f0151085629480ba834f1a7c7be4183818e08b2088c36d0ab9001e0888c8d17d6060c5bd8007034e31ec10a85330b91085619781ab0a5a0e74409881522e61c5ca098a7a834f14d4003c18316f6324c53d80071629060e0d38c910306323c10a8c93056b1c64891831a842b060c5d98215190e04446468a7b067243e442a8785199a2faa0d3c183176608540888c8d191e0c243488beb162a18140d38c930c420ccc15a41a7834e0b3461c41a7857a0c240d38a7a830729ec0c18c39042a2fac1b88c868307323c16681831922182c42f841709f20aca0c1cc8f059a324c10a8c8714f60ce40888c8d0c421ab4319830f2602060c11b93ac859b0d3c1b24215991e08541808c910d3a14cc1b38c9304d20b3461c430189921c6210ac3fd1766323c3198a7b17d614046488301082e182c35b85250d321c646f3800b0da208540bd84f909150c065f58c3906020fcc6458809162904460888c8e87fb14cc649411187fa324c2948033192222bc9d991b9191610ac61c843b176617f497b8111162910ee45786b50b6a1a744d686cf096e0ba483a82c710dd10ae1fe8c9306ca0c940198c91115e4ecc8dc8c8b0d1a448c5bd959516290ff60198c91115e2fac9d991b919161a3458a83330d56497460042cd859a323c180842b19150fce19683f3191a1a9c21d8c8f07fa435a21dcb1507e60c0421d8c910e320bc4646862103ce1e645f5443b865a0bdc0c143f387e6322c20d8c8f00663244215c59117d5106e1968beb2b4e0ff642d87a52b5a2c521f9c6b50b521a6c1f98c910c1e1ef21f9c301191e0b361668b1486030c04429832d21f2323435a941886030cb482d871107e632441808b1487e700cc646832d21f2214c82d82f5162a4f645f541a786560da40d3879e875705043c5420f85f2028cae641f99bda401410781f91c82464c7ff40eb8a520792009c01301d50e36009845086f3004c215400180260002182c01306090dde00986f886db004c3cd41278026049a179c0131289028e00980a281df004c07742d380261912100c01304010a0e00983f284bb004c16942578026106a082c0130209062600981888477004c4814235802616f2115c01310e9081e00985d283ff004c43541dd802621a20cbc01308c505f6009884e82f3004c41f4147802620aa07ec013104d03ee00993988153004c407409d8026120a046c0130fed01b600987d480af004c0be405580261eaa013c013004d014e009806c808f011c306862f06ca0b5c00c40518d3a02a2024c0130cd1011e00986b306d90116540876714a100661ed8120802f11343e740158a223e0a009c04500a6014400c8179002a004c024801709ea147c501809121f50116022888f0092011c022801903ca144443c809d1112014c028805500ae4eac141831710c5012602380450032079404e888900a601440bc8879002a0124adc88850a6a21cc226839d1ee10066022808d0a92) (q (ReplayFast.packedGroup 6 0x7cc11f86c50d7e17141e5826b0346088211fc4ed289607cc2a78745289607642828de700d6179c28192b70e8e25fc110c2772aa507ce28286c30a5606b20edc1db02a601f446186cb0ccd076e2a8815282d71254aa441538a4e01ac2828de703b21494aa888fb0a5211fc28b851517ea32b46418cbb0d5604242af86930c4e1d540ed875310aa2eec0a991750d3a12c44d6816a83b71b6c355857320fd01ae0ec80ad0a0a379c2dd82210daa076c3198b7100d5076e00881db23724eb40fd80d308da07cc1db8257110d01ae2dd82210daa46e43198663047e0f1c03595c9187d08fe2dd82210daa00448dc81d90712008c90a823f026a0ff211fc0110b761b540ed81470222512c61f422183b246e49d988af03fe08842828de70a4a153c0fd86170c6614541ae83ff047e320c6428b130d1e0d24a70423f815a32ec5fa8b83094632ca0b5c1d90a4a0d741ce8cb3195217f4294848f196902b628c8517061101f629485491bce13b40ec807d047e199ca25946506461a741ac80ad12ea1a1449940ad80fa08fc333852909da15246f3832306b2149491e869d063e0764a32944b275247fc0b580a911f619c435a86c3210a02b211fc07d0a5215246f384ed0d961afc2dd829706460c7c11f890b01ab02a4261407d8a9213ac27681d90a4a18cc0c493ad2982199c35f822b0b6a0a5c23788230a4e154496781c70f0e13f49bc824101aa01f4009423f863e0c8c13482a106b210244994239863e011c191416d867e09943558756829f095414740938b4e508c2d04087803e476c184406580ca149caa2408380b2053c02c9379119a0312032c0591902157200fc3e3003e022404380652a1e1e1a032c059119a374a00fc0830a2a0f8c02c801f26f201940bd956314422b84183852916760ce401289d5128d019600f805926da0f8c00f93792b8e020a00fc08307c60164821808712de503404a88cd01262414032801f07d60e2c274408787c6410c94f816c81073e0c04183e3010e410c0b6c17b28820e440b6423396d2275a0b6c5531131020e1f184b91f05016634e86f10c161bd418c808300b22c343508c410112410c63593bd071e314c1c085151eda4a7c6f8408380b2020c34e86f10c1605b4119852916bd08ce0b6805901061a74378860b0d4214a465c8cef158e14541d5416d80b2020c34e86f10c161a840b68b1d0a4a0d741cb8a8482db020c29280590d3a1bc430586f506321a84821816d009e4ef41c79571166d05b602c869d0de2182c82182331576157c0f386f501060cb402c869d0de2182c2f982f1046619bc0b64233865a05041cb81610a2a33620b6c527152501660b6869d0de2182c35080590dea0c649de823302da0bc43509043009e0e3cab88af3160a28840a088028467020c37a8319046614a42928a2b16222d141b88b00846705b434e86f10c161a8402cc247047201640029379205a512c95b95c682db1a84041816d0a4a0d72108c1e705a105b610882330d42029434e86f10c16178c2ee86f505e20c641aa816d0c361aa411c9301027629944018a5082db310c5908a8917ee10540a08fa702121ac43cb82b90ea20694a8c816c84231a84052869d0de2182c1084239800a40b4a32944b12dd08ce2948083846608e4041869d0de2182c37a83190d4205ec1aa843f1f06143c2998c4101620dc4542423384721a74378860b0dea0c641198c1d18c607941b88cf28473020c37a83190d3a05ec1aa89db03ea09bc14382930b8613f43c3423389921bd2041c69d0de2182c041902d21661a84a32896f02174adc484408384661a74378860b0dea0c643508005010617fca6790090a1e042a041c69d0de2177437a83190d4216cc0bd896f1212020cac342338d3a1bc42ee9426842719cc5d5420da61a534432e41d1815e18c410941cf86fa009a0d4c1a90dcd071e243837c80d31a7403441bb8dba1fd20c5c3390fb1061617b91a88297052c7a94149897e3d9208dc9a111e5043e165898681c70b5c07140f5814625ca070c32b01c103c60e8818481df1554228406b89d60194035846881cb49ec4c840e385ca03ba06dc26b0b761d1a056c595015a083451740d981b20c0cac240d995da0c5c5f240ad855202b2068c2a71869032e78a8412817b259435d40a3a5d6028a05ac37304f502b67d882a91dba0ab47ea40a391da359c4b7408b8d6e002c36840739bb20524742405f8382537c780404b810e03c44764043819611d201ec2c902ed00967ad8025007a38fc05c80b5016e3fd46f58fbd0aa6010c066911701a1010e325840e807b4bac0128deb017a33147fa4025804a14e48a1402580be3fe40218edb009612a47f98073007a3d6c0128e9527921ba4072407380be3fe40218edb09523fcc25383b9076a022a01ec04b00be010c7ad8e3f1ff23b6c03980251d2a046c015803d01463f4406c81651e1a4f1405640d9804a3a540218edb0236012c039805f1eb6028c7e88ff9005600f40f28379137202b64c19403000a072c39040a3804a08fc9e289828097017c7fc80431db6009474a80d90236012c05180ad0376036c26e87e90e5e03d413a93c71eb5036e0518f5b00be3fe40128e95092a3fec2a694f509ea0392056c04b00be3fe40218edb004a3a5408d802b007a4f3a051c04b00be3fe40218edb004a3a5408d802b007a) (ReplayFast.packedGroup 6 0x7c9f6852700320d72089d337261e1d1200cc51d003e321428e801f16422a2402c8bbd23be04d400c8cb502261a8c65c413596422e143d48769251500660f6863900322a245fb8781177900663098018824f186c052835d0d524c02091c2f5048e084208cc3391019044e68387db0b55024e85c8e1d05b2386a011c115022e019c01180210362024a081c90d020504160f2850b0a222a82058c0b102c22d0207bc63b219d00769da929f003a48ec235402d8d3a00b206bc69d050e0432069c7a3081a26ea04ec44f100102360a0815e80b72104838903f0309010652d805b17be010460d808d106e30a2046c08d01a5016e1878a5b0082306c0468c1100b63094604850924c22104425903f0e2a14cc614927d013a2db41528bf0813b0234608906f0139023660480d7011a4294613408d80b630946f38a5b0a3e2fc406b803318461ab42828c0909a202345388bff0a6a30a206bcc1b0083296c02d8c25008214a4614405b80b630a431f85290a6a306c5ff844d01ae1a6482a8471034d035e02d8c290a52306c2998c11184e10ac60440d38a66304202dc05b207e161c52d409d8a622ffa02dc79d14b60ce43b8804e808314940ec8bf10d46309c19c8c11009e0c5c2938bff15aa214c38883951811000602d800104d2197402086bf0d96093a020c30100b6000417c90ad04d20bb4088869d01ae034a000c0f704d2016c00082ed0bd201040fd8375044a0a72000c0f7013a09a4089877f00b61a749d48001256e51ac03084a503ea2184324810503ba42b204ec2690d3a1adc086809d0b9a281a07bc0f70c5e046409190ad0d3a035a091c2e506c90466134909100b6046417640f784d2424402d80f702460bb207bc2692122016c07b90ad024717a408cc1fb06e903de07b81190d6e0d641288068823303dc13490a10d3a120408c40f784d2428407b869d00920466361810c81ef016c08880d389ea05ec08240c7886a031c2c981d0810b0124086405b80b60b1c2bf80f704d20a7403384a50c9a191c2dd819d26920214971405b81a6171402d82c50da9034e134869d06ce051c134869d0232014c22e80d2823309a434e846101a7012408686b30a6d016e134869d00b6428409386c30d960434ae684fd05d9016e134813301a6016a01cc1e30071034e089823480b707f413486c3053a0d4c35f86b301a6573433183592aba016c11740d384d242b4a1781fd0d861afc14e80d32b99044e0ef857881a7034c98e4103863e009207dc10311a1033e115865c81874bac46840b381ba1e1a01ec1350079028642387d3020d023623f8831073a134483d407d80561b52039c151029a36a2031c10128824f3407d817b00c60de44c14063807a05ec0bb93c106461a6436886d50d6a147434c94e52086579202fc0a1072100be017803f82d653da017d0291d4a055c0a68dfb27ae3c7a007c3790a4a00ac36a91310b6a512c09781d70ad642842dd82a108121a2c007803f019e076404a811902ba01ac31f8de7063e13fca5384ff0a720e8449880f5130a0ebc05c842508aa0704039805e8057149c1bc802b00fa01ac0ec85250a7200bc031846f019e032432e85b5011a20942e184fd11d902360678c3f0cba1b1c3608cb10b6a4b3c2d48823018603246f3863f08ee023405984fd0462170c1be8365033e004c0fc8145121a074c4c98112816724c407a898513a210945c38b7907022e32046c5650186032406780b303d208c46ee808d00e63c02046c1bf041239447248e05092e3832017d097005701f403581d90a4a0444237846d08be0ddc01585b50b8a1b1c360864d0c8e194c96793a7012a00bca0380ed010a08642ca951d03d23dfc4ef8ec3095228da015c11108de11b412b807d00560ddc6f38323035900be03e811108de0ddc0ec809512e900ae08883770056501c03580a2805701f41bb802b02460232015c06b03b200ac017815d1d364ecc45741238a4a4ca2046c37700d640ac1bb806b011a07340e481c31f220d4c7d0408d80d60ddc0ec853902463dfc1f48f451c4a0ef405b93cf0e420a8c9d98d6e80fb01f4088846f08da095c9ad407d82624d6c11282c5028e068a035c1d9015a01f445783930b6a01ac2828de70a5233c4046865d08be33043138152811b01f4214818903aa01ac2828de70a5233c445783930286149c660862702a6044406781350119050e03e84290a0a379c035852519b614a467886a9034a13b42758142831314146f3806b00fa149466d852919e21aa421481a50b6a1b5427684eb0cce050e0c48b3910722e5203ec06b0a0a379c03e81430a5233c20a1c5270a0a379c035807d19d2149466d8cc1112614146f3852500d601f466d81d906120f5c36d81db028633a435685610cba1b5427684eb03122e5459c94ff0c0e1c3442b41db828614146f3852500d601f466d8ce90d5a0764184844708be33041eb839d0c4614a414284270b521efc3e086d522ea432c42b84cf218e0c3425782b118190236282808d0456068ea25865c828701f403585051bce14a46788527198233a4310852519b60e740a981d906120f5c606814306661d5430c8857034a1f04217809708ee09440ef90970119054e0ec806b06120f5c2828de70a4a336c22384270f82303442b875480fb0764056406b82a6076c03e84ed289607642828de700d6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c29b8065265611c43598699006605ec2cf809d0236015414489750326025204ec05900321a6400f80130a6e1acc2cf8091015205ec0328f69069e03a4995847109ea096404182950139004e00c80590d3205ec054809106ce1adc05880e30016004c24582dd01fd038e34c801f00324c8c38c80e2802702c402c86b70d320d9c24080a90122002c245856904e6004c07fc6b70d3200640bd856f0b3e4baca3a40b18a660d5400c80590d320d9c019817b0152007c16a82e304e24c8c38c805501fe11c412c89bb11aa113c5df83088067006405880bb00b2019401987191bce1a640bd8091003e14dc27883670d6e002c20d848b0d9a16a408380f3240e39ca083cbcf207a2f2a058c019003e02c429b81070162006400f932b08e21a640bd805901521acc07480bb0b3e020c46a80f311b24bac87d4107820e02c434c8059003e046435984fd09ea19c44454107820e13d49f441078162006400f932b08e21a640bd8059015202ec29b86b301d2167c09080828163006400f932b08e21a640bd805901221adc05880e3020e167c05d89bb02432efc46a41078d320d9c299875881c711c47a989131ec102c600c869906ce024405882d5175502c600c853306aa084a04ec53b013a2c4c2268b1c80b3006400f80590a6e120435b820707a60484136826901c602a4048817b0162140c0b18dc5096e00b46de40b1803e006428f84f508e23bbc23d8f6080b3038c34e80a90122007c00c85330d661a7c995805901d211c428284f509e214fc086826d020e051c03a9075087e025404184850dfe04240a080b0828f1acc34e810d04da041c29f801908e21a7c22b80d704c61bfc4dd41078d664e3c295845681c7007c00c8719099214dc00c817b0e3213246f3869d015218bc359836501d2060c47540a9803e006408386990d661a7c99585330152016427980e30c1618bc0ff80330efe53ec26b83c309e2471c0f781c70719038e238829b1ef902a6083806500324cac00f80a880cb14cc34c86b301d24cac00f860b06ca18bc0ff80331bce53ec1e184f30b3e13c40e3806501c6135a083c01f028e2a5c083801903ca1a6438c9323158e2a24287882d1455051e083801902f6024400f86990e324c8c238829b1eaa3d841838019003e0a6c0f280910a6e120435b83d30fa2290428787d8820f041c00c817b0122007c7b482d50232048634c83668233006429b41178c3a113441790d2820f00640bd950d01230244052853301220c9400f86990d661a7c1b2932b01d20e1427a8117003211c41928107124d045e00c832506ca02a6238829b034d02460488319003205ec19286990152448c3598365265609541c2859f12ce0b2404a894281530c940548699003202440bd8319003e14dc35b83670ce209c407f81170a3e022c16489f6822f024419280a90d32006400f85370d6e19c4ab4801f0032178437793e681230c9400f801901221a7408b8537014a0acc35b8178822f1acc446410780321012048c01f0122415c00c871908e205ec08389bb0f460a6c46a92eb060e05a470d41078d320c942cf951f0d660292048c01909ea05ec34c84bd26da0552043c403087d007e00f84f501220f7429a801f02321bbc08b801902f6021c4a48f6911ce0c642f68a4d020e28b208bc77d06a9024600f81190dda16bc030851f0a62045c00d809126a200644f34119803e13d400c801f0232147c1fa89e8823300640bd81550232007c28f80190a6241d404a41198032007c0bd85350a3e1a6408c84f502420d543a0849f0d021b441058154824316cc0aa41198a6a0d6400f851f023217fc9908120824f0b241884121803205ec0aa41198032007c0bd84f50295044e23f8693037502962c688e70656104200fcde70a6a14c4043805923b64fa4178801f024e2ef2043c087014a09d418d8718810f14c429a83dd014a182c3188121003209d420b86991bce1c64019808707ee13d427882f105ae0b6c2209511034204340dc86a5022607942448baa822700640bd811302320bf420f8a2e82332dcc5cb8a3f09422e6a089c01902f6041c0898dc51e523cd408e8195011232ba089c3352871041e19b8f68814b14d405281130a6233fc00c8d0b19de041c3e987f88227029418382fd087d029613a80a506360c1c01240a5860e1a6431f83dd022607b42f6861302320014052801f0dde009208cc6130c1e00640bd8275205a51948f5914702a6051c33f859f0231054e00c817b04ea1bbc9588276828f09d428180f90233571c32041138a6a18fc00c869902f609d41ac814701e604644d481130be104661ac863f04aa39b4739824702323a2a0a3c63f04aa18ac1198f3e828b1e5c084814102dd050e3628464826f14443734135840a0a5208dc01902f613f433884bd11e5044e0d980ff004222e2043c011275a061ca08408384b64bac0fb406586ca0ad41a840198a52006201fc03f29ee12cc80a402f8c660d6a00cc6a30032477c9f681350a3a0164017808300ca0402041c51d00b2020c18d808701e6007c09b8a85163a32ac19c8195023639a40899512826f147400f8059014a5584484402fa3be4fb428e805928820b3c1c88059010e018c09b802e826b4fb428e805927d2379c1788525003e049e52081271771006628e80590e16477c28e801f27da32bc04385250a3a) (ReplayFast.packedGroup 6 0x2c9207bc11d167900ee19c884d0f4a212c38a88410e9240fc42387d30d1e0c3c28487b50b0e49f407b836906d6136c26c8701017e072c335824d292e1dcc01d871c823b14c459340f78a12150a01dc71f007605ca071c4c30379025604a81f6805f0d9430683db005d030e781834f01ee4f7c09391d6812b130c06c40938082008c515809303ca1aac1998527143e189c3b18a2081270c3c0418a2b00821a74187851102da286c13483671251008e011809c811b1604886926c80470c3c04180230a7205ec35984c30a2213c47c14023811a0c3c01181f706a20252011c08d061e14a429a81e515a20cd42998b3d102e05ec3598041164e40bc0d5809f0e9a2d2404987850c6a008c6668eb700ca2b8a04ac52915a207940bd83351ea50236187852903ca05ec020853306620234359834f01aa03647a9408d967a042458381f704c6442c75b408381b20092007d4d1041a5304007855c80cb019405d808d0a2e1a3c34e826906ce05ec06184c30d4a1acc244853717560f7416b83590106140c2f684e10be6096492f87f3169d0236032869d04d20d9c0a981b3011a4a6429a81a3034e4a2c0e1959f0edd02360d984890a6e07041ee86a92aee075404184e105ae2eaa041c17b045e05ac061850280cb023428880830d3a09a41b3817b05e2030c26186b30d6a14dc1ee850302d6025417781ed2a9a50ec79a811d00ca44448fb8b96812b14dc1ee832505ae09ac1ac82590c7a10f41d68247012a038c0848b44818719fc27880e901a50236041869d04d20d9c0bd808d016502462878264811b141427884c30d4a1acc0e6819f01221ec2041c69d04d20d9c0bd82f10df6020c19c853717560b5c12784e1011a18f40598259075a11e41198094816725bc05980c2849f05ac47040838a221bec134869d067218541278251166e0d9c59786a92252016442982370e22039404185bb0dae14da128d227108240fcabf8040849f144494987150a82133c19c82690d3a2074420884d207e1e9438091f30d4a0aec9f5810c8227157c089406d82f63d62015c02b0d960b14275855b00da197200bc5f7002d00b61b285330a52004c0f286b3005a03541288119049e19d40d081c903be05bc2268546849f211c425877b0e2a150c22685ea8233077454591f7151900b6294801303ca531408c824f04ea00b419381dd15163e6c546424f887e068454f8aa9010e3e6a016d4c50a5205ec00981e504ea11341938f531f063df408d84f509e2093c016947484eb29545298a570a7a075a139c41f2262059a0dec0a52a2906ae0d58625037909c6051827112e904e602d929f0f0d016e02d88ec80a70f4409c805284e30374697426f819e08ac8f586d480ff0f9c03f93c284d70d542f2835884cb142c184420788ce0e32082c4fb040d004e009810480e3004c03840d180260342094c0130251096e00987ea84a3004c2ba40ab802602aa127c013127108fe00989bc8473004c4db4235802616fa087c013021d08ce009839a8463004c1f8422f8026139a112c0130865088600988fa8433004c499421580261de2109c0131215084600995828417004ca534209802651b20fdc01316e107e6009903883ef004c18f41f380262f920f4c013182d077e0098aaa83bb004c54a41db802628f20ebc01314c107560098d0883a7004c62e41d180262f520e6c01319e107260098aa08387004c60f41c1802634320dfc013159106ee0098c028373004c61a41b3802633d20d8c01314e906a60098ac2834f004c66741a380262e7a0d0c0131589067e0098d00833b004c63c4195802633f20c9c0131861062e0098d128313004c669418780262e920c2c0131975060e0098d1a82f3004c63a41778026345a0b7c013149505ae009852282d3004c641416180262a1a0afc01315ad05760098a2882a7004c5a6414f80262d720a5c0131579051e0098cec82430b246a384728237004c18e4119802629a453a8a7314ce14f4535402780ae568c16982ef07be0f841388026820f03141f988f28207004c48640a18142498203cc2f900f2473a07fc0131d0d0366009832281a7028c69740b18026112c970869d03c102660518098815336bc0b28dba80e739740b28e0680b701cc73381571b7501060098aff0082145c579404180b62bc4020852715ed016e0098aff00b62c0450c80ff1815016e020852915ed0106020801315fe02a4288805a8153004c05480d880b7004c58080a915da2bfc02d80d28153286400980a915ea120457f80b110a61c442c08adb0d6e130a058c01301522bd42408b0115fe49f48a78acb15f607b435e853109862bc456d80b115fa0c5433b82e715dd02a625380e28083010457e853501510106020853515e10106009853915fe0104577817b0472499a020c01315fe07fc370804081ff214c388830f01a5038e5808af515e6004c1408afe81a70fe493d8af281632c04226861d0316004c2888afe8153004c578844d15fe45ec00992f515fd02760098102812b27f4763409180262b240848c34811b004c0a74083861e06a2032ccfb173606ac60c405999a21c02019c6950cbd007e06980c480330a1c2b54013806600640bd80590152024400f8699002614dc99580650d6611c4074809512c2222c2cf850509ea020c46a86ff011a0854224844f197d025600c801f00b2)) (q (ReplayFast.packedGroup 6 0x10fa08ed2a7114504660188529004e2b1c089d2271082030e81f957f087d02ae2928030812f39f49b6907701a500c60138b4b2186210481f907100622e740f280971a1655fc60e4097804e2d2c18b86b302f602ac631822d012e14d4261809504b24db40d680c28157079ca6c403183ca009c5a586050682318c102803102f60954a6782591e89025e1a781128063145c013c031004e13d429281d504624512013c0310a62062429281d50232060c0d0811d0156009c9f3805512da0c941ea845b05e208d421f86ab0e0a025c17e89530982074208ec119030606840bc8345023a0d54789411d834205040bc41198a6600c2089c259004d027e1bc89088063064c0d081950062060c08481192246061c1a381130312027c0b9874f0eda4a2c0a74113806214d40c14031806205e43f69175022500c60ca81090d6200c40a381d504621ec2018d281032a051c23f81090d6221548ba84b10a4e1bec0ca818900620e740bb40318312060c92a885522ea051c35a819502120624358847f006212c41c9924d0b4e062c2af8693023900c60d081950312051c23f843f02121ac40d2812702ee04940c5803103060d2c92a862710aa15dc3c284cf056e0aec4324031824a062c0ca81a1087e04240a3847f0312069409381770d663fac018834f01a904960d0843f066206540a381890d26157c0d0843f021211fc0d2812702ee1ac409291490f061e2441987e30db649040c1852903a9049e1ce86230789049621f826103a21a7412f81250306424c0d08529009213f40324125887e09840e8869d034a06840ca8189028e11fc08486b124aa189c42a85770f0a133c15b86b505761b4208ec1a108fe10fc08486b10bd218e431a8211030649fc1a6809f0db6214c42c88330ea2097c0ba813b28c5044e0d0843f028e065492081d50a4e06243c29243034a45d408486b108fe210c08984b102ee062c1c985a4823306840ca843f06e205e207bc269053903ae6108c0f183210ac0dc40e5830a14540e640e38d3a01a436783cd04ad02fe00681be80b317bca98404f80d614940018821109221043db903f0a52016454c8a55009e2a8a02cc52503b214a402c835d15122944027c755009d016629480030c0a01ac29280890a4e002c1eb85fb07f60dfc8dc8aa721c62afa027c527001500b61878024801b14a40f28059001a00b4104804f100e06840ed861f2a7e0584308876102ba08f42d492b9032201c40c04059801a00b4104804f100e1db40d081db0c3e052c2fa839f0c8606a42d49485034a05740fd881e809f03ac00681a100b2113402740598ff6150c29c8012805b01641a78535005901660d8815d001a06842cd81d6801b016429481e50a6607fc29a912303be052c00581db03ae07245f08161008e00340b7891b0351016629481e5039214cc0ef84d100b206c40ae81d7001a3e9c29a81a90f260cbc00540b783d607bc103405982c214a40f2853303be072429a800b17c207fc0a5404f8a6a002e0058059152d002e0ee804f03ca002c54591e5108240fc2ef40598a66077402781e5061e0462005c1dd001600ec02c400b9526013c29b804f03ca07745458509151a002c1878023108e1f4c0ff8365152200948f082d7086e29e2005c00b152e077402781e5151614245338a530f6614cc54640598a662a5a005ca67065a0774187804f03ca2a2c0059261151a2104354937c809f2a2c52981dd061e013c549868f276e210481f91090a522a5a027ca8b0a4a2a340ec8a7900d6077434791ad08fe211c3e9804f00fa133c3eb849b0f762a42027c1dd0b5216ec8d38a9080771494005c00b0a620794009802310961c54420903f229e55fc336854314ba28bc529844d089207b431c843f0a5e2942011c30f24c22084510400b83ca0c3c005885320b61c449308a69065a214409d848104b605b452a400b8df6239c187911300161a3c2988a67243a294a005c5311515000e049802306720c3c005800306d1002e049802306720c3c3cf879d0e2240fc82f400380b2024c011833900760c3c15d800b009e1b8c4248841109a462c81f87490f4a000c889915106d603dcabc928124fa02fc09280e309be1fbc3f387750e6e093405b8171281605ca071c3bd076a17e205fc6e310961c540718545017e09343bb87cd08a60eec1d985f88017039408e84cf0015047634d86d080170c3c08e800b0049047602c803b0176008c0498b2f0d52144453840598126008c2928539067200ec187811d08fa22a44568b2f0d52454402c885510a6216c8ba87110f4a1b8c4cd836910ba013c18481cb0a4e07641c38b23166e4604125924d166a1d0c1ce85ad0e4212aa08ec0e5061e025401240e5861e0094352867f0126008c19c830f023a049c638870110a61c4405680e4824f0474292813b0126008c01d804127ba2cba08ec1f70126008c19c817b023a04ec932411d81b207dc0328092804700ec0118b3a81c7180c2868d748077489c0118841109641c438a803b023a142448f8b450d6e1204049853900460c3c0bd809501c62bac17d8bbf16224ac42cf951f06764db4298889b1145038e0bd80e2823b00ec0118b4f0a4a00ec0118b4f06f2024c011803b0a4e2cb45a2847f10821d2442391750a2e3e0c2a990271476010201dc841207e024c19c911322a200ec07b85250a4e) (ReplayFast.packedGroup 6 0x3c47b400b8022001c1878027004a051c09280ab009e079489182d70a6614d40a0800b0442008c424884710961d8438a8047008a014a023c007004e013c0f282210046212c38a800f148629148d98a40808b011c0228a9d103228d2022c0070db246cc23f8044808f001c1ae8aa70baa2a62013c007001e004402b8027149a2f8c423877b14c625045514027800e003c187803b004e09f49db4027800e1a443478a428023001c00781c6801b0044420903f001a55fc5274011800e013c0f2800d061e4984534400f801e001c00881e502f60052008c007009e003c029824700220014049802712de43343c34027a806042a007c69d001e0924007869d000e0c3c012802700a20a1c0454027804e0d540528baa804f1494007c379013a009c007816a804f001c187850500a60fe442687a5004e1dc414a832503da13d41054027800e0c3c02981e5004e2ab48fb8aa2804f001c187850507f244dc4258715108240fc0f285050a8255fc0b583db14aa05b42688a368023091c0d18004801f015c023400d85960272003c071000e052c0e481d70362157c0068693004e077c02f8161070211fc008816f04420574044800f06da4a7ca2083911be5003e007901680e3075c0d880070296157c00681c90d26009c0ef805f02c202fc199842d03c9017e23f80bf06661aac36d809b0232215c42a916922ea466c0c881e509a242fc2568393055e055c0d486190f86002c2d480c301220f6417981730ace1112013c1b1060207340eb4011817e1aac36d802700a500360e481d7017e1aac19990d7001a227c0b7400d817e075c355833321ae215c4038007029600440d4800d0b52366c0294011a63e014a006c05f036209a434e80bf03ae001c00686b50c720044a2d849f05e205748518d9905760a8436981e1271d017e0ed813502b9004635a869d01da09a40868639131e516c1bd81af08c5001e0eb800702ba02fc355833321ae216c3d2824700e20daa003c15d0362075c05f8333012e031c0b7869d04d2046442d87a5024e0044084819901fe051403883690576001c87880f110ca16741df84b5213e017a003c1d70362025c08c801102ba03fc0a2807101e607b442d87a5017e0ccc1b58237034210d400340ff817e075c35581db257603fc41c4119817e0ccc35591070e96189c0ed800b07ba0512063c15d017e0ccc35582bd0bae04a40ed80c7034a46fc3c281ca818f03cc0f68097017e04640d48621272e08dc00380c7034107360b782bd060e072c3bd89410391072e05f83330f4106c60eb81b1298a02fc8bb815c81ff046407f41c7823600b2003d537000d015e31f8056805f00bc00340e381c6001a027c04f000d07061378006819f033c00341bf84d6001a007c00f000d00ae015800680f301e400341bd841e001a035c06b000d06ce21b80068357135c00340018002001a03ec07d000d031e0638006834f52d400340db81b6001a0d1c63f289901a6034800683430a34003419584ba001a0c9c43b000d011e023800683230764003418ba38e001a0c4c477000d00d601a8006830f1bcc00341858d16001a0c1c401000d0606344800682ff18fc31640cb8196001a0bec491000d05e6100800682ef208c00341758506001a01bc037000d05ce36b80068023004400341718cc6001a0b6c5e5000d057e115800682af22bc0034153aaba001a0a7d133000d051e0ff8006828b164c0034143a8fe001a0a0c52f000d04fe0be8006827b4eb40034127a372001a092c365000d04662148006822742a400341098b76001a079c633000d030e3188006815718bc003409b8c1a001a04bc609000d024e31f902c81231164003408d8cba001a02bd12300ae02340488093000e17dc29a8533061e480c42587cf0e2a11345c48540812714a40bd8057012202340038533017601d490188470ef60c145b0894116d5024602b80910a52068a048c08d0a7205ec02b86fb017e1acc12a815f03f20c2c7a28f3d012a036427b8048811b015c8918529044a0a2c0d14087812208ba02bc007040a090a024c6b30986019402440558d7e050a025c157009500c6363803080a7024c0ae404d83c6014a019c3df038d00c63608584804f157c0194009867a0152003c031087e002402b808719b200241988027000e02ec0bd808d24ce3da45e282d900c9001e0048331004e04242948cef22524f7442a885302761c44026899b1802001c984867f18e1021e0048a9e80af0024629843f010e00c4004802719b22a7c02ac14502fd00c621f8009153e14cc0138009061e33bc280802509922f12004c027061e00c401380090a1219d442080c3158e14cc8fb8aa88063009c00485090a7200c402a914504b20d5202ac0090a7205ec013830f1eb6002429c8031004e14240bd8f830d1e0c3c372884b0e2a150442687a5064a0da415d84cf03ea1a7412c811a8063002429c929b1755002601880090226009a026c003004d00c62948030801300c41bc80270062013404b81190006430c4208749108e45d428b869d015633fc23f8a09141a1a3c36c843f06621ac408482671af205cc25684b1027604fc09e84d309aa0e4c02b80550a4e086466a83591086026c1cc8d1900121ad438d80e9043e0914767409797ae03cc0138517023200c41bc8097059e3a9a026c119015633fc0138c77009a))) (q (q (ReplayFast.packedGroup 6 0x7e0fb821300ae30841988baa80270ca4003400982f60302001c0090006007c02b813128d6004c080401f82060092001c009003e03740bd8ec71ea2000c0db82ab1ed20d6410d88c2803f002402b800f0d3a1acc0fe81f4801305ec4f280c502d60314004801e8087036403281f68027001c0328740801313d40bd80090017131c00940098012001c27a817b0016019401cc0a52a1900d63608043011900662b586d5054204241ba8184801314cc22380090a6a00bc02b8075000e006433c867f09fa13c424380390d9a015401a92a700b203a4a8088a280b3111c004801909e2121c33c867f005e01d401c86cd006a015405d805726f60164a8084ba80b3111c004801909e2121c33c867f005e01d4366803526f61a1c02a8057256a42440074055805e015c0fb4039805e00642788075088e05ec1444019805e01d40048057088e003c34e86b30d9a0434136801909ea520c0b18035883224649dd4019805e015c00786b30cae1a740868075003205ec009c0fb000d002629a8009005e015c02e80070a66235c1b88012801300bc299817f000e113c226816900ae017400480348027330c1ae40118022004c2ca403180be015402f854f0aa60de402c8031094a1b5407c82c5032e0f9421040318a9e154c02f805909fe019c03483cf00da0b8c038803901be13fc292852709fa446401884c301ee1ad41d48bad033215f40e740718aa6017c02c8067256101b63ae805e80d3061c03e406785ca0d7a02fc007280e154c02f80dd0b71017ea288553013d0166047805585b21d72029d3a90ab90146120855c80430034010404f804a000411f402186f201ac7c1400d801a0082024c2a100150086023854d0aa6001c2928529279a44c409c812f117e4b8405893db1ace512c010816706b201640da85970641011e00685530a9a04e409793db289605da006c54d001a4a8c8608982801b149c29485250a9a4a8c46590c127be001c10988c7128e0ce4006404191921c4c046403f86720cc40dc40378146001c1388db91b3e44c40b28dac805b001c27a8064802f02a46d04003800e000c01981b9067255e442d87a50ee20102001c0030066001c187802d002e0ce4293817b007d005e00185270066000c29880ea800700cc0018037061e011c6028c210a22005a023c02d061e05ec0038339007f2eac90986150a0a02ca01bc033000e06e40e18215047209fa001c033000e149400181b903d21aa4abb80408007001c18780370672173c33080072aee000a01bc5250066301460c80371092201c60780d1007e2fdc8928002807f149428d83db1f06154489893db093a10c401f403781a2480a019c02f00ae00cc007403593622fba019c6b30d3a14d401780330a520c3c02b8007006e08e401a801704be2fe42e090a517f500de02b8bdd0246010201ac30f0bee144409b801710822f6c83880e0806714a4017805703e600bc29a8007065606ec0e18117008100be294817b006600bc27a84fd006e003c34e81f50d66035ca358106806700bc27e80ab0d66130c9b6817b01b20554092813f26f100be0199123000e0124359802f0a6a14cc01b817b0ad64fac01a8047299a05ec00380d9114624f408a4035812a50b2019c02f006e003c34e81f4805f00cc1ed81b3013614cc99485350156013401792a7010200d403f819b02f1013692b81bc806714cc99480070a6a00dc019804902420b240e0908b224604c4057804c806705ec35980370a6614d40928351009e1a740a38cb103260f0c01980692652001c2958053008e54040284053816e1f9445a80a70f46081c07e8291031d01460fb88a2809f4ca409082c9211607040988050809b00bc00388d9008e051c09280bb0a6a0d3c02481210592351c1c88d33093234bc27894cd28e2228c04682d50b8500be0238125000e06cc017804905ae5334451402f824a0d440178175001d011e00388d10a6a14cc01b85d1022a011c1b18288808f14cc08a86b3006e04ac092932900c2019c34e816b0366003c4308708806f02ac29982e920ea1acc01b81b3008e054c0a7886101c6003a023c03703661acc09286c5008e0b5c1708084808f14cc17490751f0e00dc02a804d0d8a057c099818b0a6a1acc0a38125069e05f4ad28047021a0a8427e8050808f04941a7853501361acc343804700a2025406d404781561acc32c4037815614cc29a90752ab2011c027808d006e13f48eb8241031206340ca40378a6641d429a9559009e033c099803709de04940238343069e3e1c174805103ee036a028c00712c2046c08e87a2809f0494023834f0d66085c0278185020a003a027c5330a6a41d47c38007024a011c1a7834300a21acc02784ef0d92351c113867d0b6e13d40d6405189fa16da027c6cf0d3a003a023c53320ea14d40579559000e3e1c0928047019e023409686c5009e062c1ab88d0809f13f446840478a6641d41748252808b1494898403b87920432013c14d00e5008e96483828027056446d4011a6663ada007c11b12c20092006c0ad01c9002e11f8082800f009c005800d001600440138007009e079400783db02da014c89b8a35050228da007c007004e013c009800f061e05ac06c806c80170044005800f004e001c02781e5061e293455180a115590046003830f004e013c0f2800b00762a8c93088470ef6) (ReplayFast.packedGroup 5 0x13b427e87dd00a20232004c00f0d3a00141aa80a5006205246de84fd002a006c01d40058012002c00280d903ee004c0bd802d12e9004e0048005000601ac292837912ea011400c40098016004c001801d01b2086434e8171019601842d78017032201ac1b68008802f005c005401d80064a7c0c8817a8037000c01a4019800e001401b80f500960b02005c013003a4944002800b0f4605ec08180188017004c001800b253e026c9da807b0356006c91692eb000e00749288103037e02944f1401d8026001400782eb003a271c00180c902e2032a00ec0050f4608fc0bd801986f202f200bc043000d004e2f480030026033403c40138026001487d4013800a17bc2f485e30032004c00b81f70bd2000c0f881ed04d248dc630813d037a233a00cc5e90bc6000c00781ed05fe044c0bd40178bde17a42f1800300260134001923701b5004e00181130056154400c400580260de4002401382f603740038949000a000c009801706b208741148223030605aa00bc00701ba27aa002c01716ca001200bc003002e001c06e806b01a5005e00e80050026005c9a88003000e4e2c24680d309f606fc043401da5d6001200bc00701ba034c4b680868027000c0174005800600140a180130006069a009c003005e27b2002c005010e001406e800702f6034a004c003000e011c06940058042000e001801306f2001c0048529000a044400b83a512124bac01140178006004c002811127520022002c00521820022002c00927ae001200ac077001e520c0fb823a800b02740d1800306f200244c182d9128e004c002880b002a0d844e5401580120b6401e86c101a90026001800706f2149400985390166154489894410012359c221801480130de400380b328824f3429291310132154429c827301ce254c00b8ead1e3e385408f83b9001226e402d8015019202d41d383a30626425c31b8355003a0b540244009817204bc5b2944b00c636ec002802902b601bc1f7802505323bfc0e28008802f001c013815116ca005a00ac007013204e44af805b07c64bac0138ead1cce3c7c78c841d1c29004e00985530005004e003800301de00c405940099fc2080a001c009000e010c00140098006002437d92130025002600a853300110056001801f0066001c0bd8015090500ce02a8002803f00fc02a40098006002400f8033033a015c01fc03f000d015e16c8baa8067002400f81b9033e04ec00182f1021e52243cb875119f2001a00fc009221605ec00380570066007c16681d2803f001c00180570066276c007869d259a0aec0fa4009803e1444004401589ea005200fc003003e079202ad2131755)) (q (ReplayFast.packedGroup 2 0x47ec36a84ff00060b7c0c28966800f036400388f302924bac008400980024db4002400180160014001800105be09a434e8367000600240c0809b010e3e0a005c4f5000900261b68005001200c40294009800a000c00481910a4a001c885800b26f2124a005c00500064bac47982dd00620364088804109d6) (q (ReplayFast.packedGroup 1 0xc0178000800b05ec00181910019000601c8003000a000416c804e8003002c00080050012001c8648061001e4734479400f8002001400480072592) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30990 : (runProg 6 (evenMask 217) (s30990,get4 s30990 0) p30990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h79 h86 h91 h96 h106 h109 h111 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s30990 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R (R Z7775 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z1101,Z4708,Z1101,Z1101⟩,⟨Z1952,(R Z5460 u91 91),Z1952,Z1952⟩,⟨(R u53 Z2760 53),(R Z6886 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4100 u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1311,(R Z4996 u79 79),Z1311,Z1311⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5659,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2938 121),(R (R (R Z7081 u16 16) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4291,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1509,(R (R Z5101 u86 86) u91 91),Z1509,Z1509⟩,⟨(R u109 Z2339 109),Z5816,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7328,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4530,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1729,Z5254,Z1729,Z1729⟩,⟨Z2608,Z6494,Z2608,Z2608⟩,⟨Z3572,(R (R (R Z7482 u16 16) u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,(R (R Z7826 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1165,(R (R (R Z4911 u79 79) u86 86) u106 106),Z1165,Z1165⟩,⟨Z1976,(R Z5493 u91 91),Z1976,Z1976⟩,⟨(R u53 Z2817 53),(R Z6939 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z302,(R Z4141 u86 86),Z302,Z302⟩,⟨Z1338,(R (R Z5019 u79 79) u106 106),Z1338,Z1338⟩,⟨Z2160,Z5687,Z2160,Z2160⟩,⟨(R u121 Z2979 121),Z7159,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4344 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5137 u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2388,(R Z6042 u16 16),Z2388,Z2388⟩,⟨Z3355,(R (R Z7394 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z915 u86 86),(R Z4569 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1808,Z5302,Z1808,Z1808⟩,⟨Z2661,(R (R Z6730 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3616,Z7574,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1190 32),(R Z4940 u79 79),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u111 Z2018 111),Z5528,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2878,Z7005,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z361 68),(R Z4176 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1400 32),(R Z5047 u79 79),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u111 Z2228 111),(R Z5715 u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 Z3087 124),(R Z7197 u16 16),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u14 Z602 14),Z4397,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1567,(R Z5161 u86 86),Z1567,Z1567⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R Z6230 u64 64) u128 128),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨Z3451,(R Z7426 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z978 4),Z4613,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z5369,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2707 124),(R Z6781 u16 16),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3684,Z7656,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4050 u79 79) u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1239 57),(R (R Z4964 u79 79) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2066,Z5567,Z2066,Z2066⟩,⟨(R u57 Z2914 57),Z7057,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4238,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1484,(R (R Z5078 u86 86) u106 106),Z1484,Z1484⟩,⟨(R Z2267 u60 60),(R Z5770 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3179 u64 64),Z7279,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u14 Z676 14) u16 16),Z4493,(R (R u14 Z676 14) u16 16),(R (R u14 Z676 14) u16 16)⟩,⟨(R u32 Z1611 32),Z5201,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6358,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,(R Z7455 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z1015 68),Z4672,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5426 u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2740 117),Z6835,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3721,(R (R Z7732 u64 64) u128 128),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R (R Z7793 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1135,Z4717,Z1135,Z1135⟩,⟨Z1962,(R (R Z5467 u91 91) u106 106),Z1962,Z1962⟩,⟨(R u117 Z2780 117),(R Z6902 u16 16),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4108 u79 79),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1316,(R Z5001 u79 79),Z1316,Z1316⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5665 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7117 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z512,Z4300,Z512,Z512⟩,⟨(R u32 Z1513 32),(R Z5109 u86 86),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2360,Z5848,Z2360,Z2360⟩,⟨(R u111 Z3257 111),Z7353,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u65 Z845 65),Z4545,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u106 106),Z5259,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2613,Z6550,Z2613,Z2613⟩,⟨Z3578,Z7492,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3829,(R (R Z7845 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1175,(R (R Z4919 u79 79) u86 86),Z1175,Z1175⟩,⟨Z2000,(R Z5498 u91 91),Z2000,Z2000⟩,⟨(R u53 Z2821 53),(R (R (R Z6945 u16 16) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4149 u86 86) u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1346,(R Z5025 u79 79),Z1346,Z1346⟩,⟨Z2198,Z5693,Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R (R Z7172 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4350 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1555 32),(R Z5142 u86 86),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 (R u109 Z2430 109) 111),(R (R Z6098 u64 64) u128 128),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3382,(R Z7402 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z930,(R Z4574 u106 106),Z930,Z930⟩,⟨Z1816,Z5312,Z1816,Z1816⟩,⟨Z2666,(R (R Z6747 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3633,Z7584,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3877,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1200 32),(R Z4948 u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2032,Z5538,Z2032,Z2032⟩,⟨Z2892,Z7018,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z371 68),(R Z4186 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5056 u79 79),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2234 111),Z5723,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u124 Z3094 124),Z7220,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u14 Z657 14),Z4406,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1571,(R Z5173 u86 86),Z1571,Z1571⟩,⟨(R u111 Z2481 111),(R Z6302 u16 16),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3460,(R Z7434 u16 16),Z3460,Z3460⟩⟩,⟨⟨(R u4 Z986 4),Z4620,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),Z5386,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),(R Z6786 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3690,(R (R Z7677 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4058 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1268 121),(R (R Z4969 u79 79) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2071,Z5572,Z2071,Z2071⟩,⟨(R u57 Z2920 57),(R Z7068 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u125 125),(R Z5086 u86 86),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u124 Z2278 124),(R Z5781 u106 106),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3183,(R Z7294 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z719,Z4500,Z719,Z719⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5212 u91 91) u106 106),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6406,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3538,(R (R (R Z7460 u16 16) u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u53 Z1038 53),Z4678,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1933,(R Z5443 u91 91),Z1933,Z1933⟩,⟨(R u117 Z2745 117),Z6844,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3726,(R (R Z7740 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,Z7804,(R u65 Z23 65)⟩,⟨Z1153,Z4729,Z1153,Z1153⟩,⟨Z1968,(R Z5475 u91 91),Z1968,Z1968⟩,⟨(R u117 Z2785 117),(R Z6917 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4118 u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1325,(R Z5006 u79 79),Z1325,Z1325⟩,⟨Z2145,(R Z5670 u106 106),Z2145,Z2145⟩,⟨(R u57 Z2953 57),Z7132,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4314 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u14 Z1517 14),(R Z5114 u86 86),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u14 Z2364 14),Z5856,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3331,Z7364,Z3331,Z3331⟩⟩,⟨⟨Z864,Z4552,Z864,Z864⟩,⟨(R Z1764 u106 106),(R Z5270 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2639,(R (R Z6626 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3591,Z7508,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1179,(R Z4923 u79 79),Z1179,Z1179⟩,⟨Z2004,(R Z5504 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2835 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4164 u86 86),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1358,(R Z5037 u79 79),Z1358,Z1358⟩,⟨(R Z2215 u47 47),Z5698,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3015 57),(R Z7189 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4361 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1559 32),(R (R Z5150 u86 86) u106 106),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6138,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3415,(R Z7412 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R Z964 u91 91),(R Z4585 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1827 4),Z5352,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R Z6764 u16 16),Z2693,Z2693⟩,⟨Z3647,Z7601,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1218,(R (R Z4954 u79 79) u91 91),Z1218,Z1218⟩,⟨Z2052,(R Z5546 u106 106),Z2052,Z2052⟩,⟨Z2901,Z7027,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z378 68),Z4198,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1471,(R Z5066 u86 86),Z1471,Z1471⟩,⟨Z2243,Z5743,Z2243,Z2243⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7237 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u14 Z661 14),Z4472,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5178 u86 86),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2487 111),(R Z6318 u16 16),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3465,(R (R (R Z7443 u16 16) u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z999 68),Z4654,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z5408,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),(R Z6791 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3708,(R (R Z7696 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4076 u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1280 121),(R Z4974 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2077,Z5579,Z2077,Z2077⟩,⟨(R u57 Z2928 57),(R Z7072 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,Z4258,Z440,Z440⟩,⟨Z1500,(R (R Z5091 u86 86) u91 91),Z1500,Z1500⟩,⟨(R u111 (R u109 Z2322 109) 111),(R Z5788 u106 106),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7299 u16 16),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z4512,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R u1 Z1663 1),(R Z5220 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2580,Z6422,Z2580,Z2580⟩,⟨Z3543,(R Z7468 u16 16),Z3543,Z3543⟩⟩,⟨⟨(R u117 Z1067 117),Z4692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1942,(R Z5448 u91 91),Z1942,Z1942⟩,⟨(R (R u117 Z2752 117) u125 125),Z6859,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3732,Z7750,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3801,Z7819,(R u65 Z27 65)⟩,⟨Z1158,(R (R (R Z4906 u79 79) u86 86) u91 91),Z1158,Z1158⟩,⟨Z1972,(R Z5480 u91 91),Z1972,Z1972⟩,⟨(R u53 Z2807 53),(R Z6934 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z289,(R Z4126 u86 86),Z289,Z289⟩,⟨Z1331,(R (R Z5012 u79 79) u106 106),Z1331,Z1331⟩,⟨Z2154,Z5675,Z2154,Z2154⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7146,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z546,(R (R Z4330 u91 91) u106 106),Z546,Z546⟩,⟨Z1533,(R Z5131 u86 86),Z1533,Z1533⟩,⟨(R u14 Z2368 14),Z5865,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3341,(R (R Z7382 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z899,(R Z4564 u106 106),Z899,Z899⟩,⟨Z1776,Z5281,Z1776,Z1776⟩,⟨Z2649,(R (R Z6698 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3596,Z7535,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1183,(R Z4930 u79 79),Z1183,Z1183⟩,⟨Z2009,(R Z5522 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2845 117),Z6986,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4169 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1367,(R Z5042 u79 79),Z1367,Z1367⟩,⟨(R u111 Z2221 111),Z5704,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3036 121),(R Z7193 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4368 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1563 32),(R (R Z5155 u86 86) u106 106),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2454,Z6182,Z2454,Z2454⟩,⟨Z3424,(R (R (R Z7422 u16 16) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R Z969 u91 91),Z4596,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),Z5359,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2699,Z6775,Z2699,Z2699⟩,⟨Z3677,Z7634,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z4959 u79 79) u91 91),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2059,Z5552,Z2059,Z2059⟩,⟨Z2908,(R Z7038 u16 16),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),Z4230,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1476,(R Z5072 u86 86),Z1476,Z1476⟩,⟨Z2253,(R Z5757 u106 106),Z2253,Z2253⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7250,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z671 14),Z4480,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5183 u86 86),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2495,(R Z6334 u16 16),Z2495,Z2495⟩,⟨Z3503,(R Z7449 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z1008 68),Z4659,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1900 117),(R Z5419 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z6814,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3715,(R (R Z7704 u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4088 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1300,(R Z4991 u79 79),Z1300,Z1300⟩,⟨Z2081,Z5586,Z2081,Z2081⟩,⟨(R u121 Z2933 121),(R Z7076 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4274 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1505,(R (R Z5096 u86 86) u91 91),Z1505,Z1505⟩,⟨(R u109 Z2330 109),Z5807,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R Z3209 u125 125),(R Z7303 u16 16),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4520,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),Z5247,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z6470,Z2585,Z2585⟩,⟨Z3563,(R Z7474 u16 16),Z3563,Z3563⟩⟩,⟨⟨Z1088,Z4702,Z1088,Z1088⟩,⟨Z1948,(R (R Z5454 u91 91) u106 106),Z1948,Z1948⟩,⟨(R u53 Z2756 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3760,(R (R Z7762 u64 64) u128 128),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7778,(R u1 Z13 1)⟩,⟨Z1102,Z4713,Z1102,Z1102⟩,⟨Z1957,(R Z5462 u91 91),Z1957,Z1957⟩,⟨(R u53 Z2761 53),Z6895,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4101 u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1312,(R Z4997 u79 79),Z1312,Z1312⟩,⟨(R u121 Z2123 121),Z5661,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,Z4294,Z493,Z493⟩,⟨(R u14 Z1510 14),(R Z5103 u86 86),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5839,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7339,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4532,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,Z5256,Z1734,Z1734⟩,⟨Z2609,Z6498,Z2609,Z2609⟩,⟨Z3574,(R (R (R Z7485 u16 16) u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R Z7829 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1169,(R (R Z4912 u79 79) u86 86),Z1169,Z1169⟩,⟨Z1977,(R Z5494 u91 91),Z1977,Z1977⟩,⟨(R u53 Z2818 53),(R Z6940 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z303,(R Z4142 u86 86),Z303,Z303⟩,⟨Z1339,(R (R Z5020 u79 79) u106 106),Z1339,Z1339⟩,⟨Z2161,Z5689,Z2161,Z2161⟩,⟨(R u121 Z2981 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4345 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5138 u86 86) u106 106),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6054,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3357,(R (R Z7397 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z916 u86 86),(R Z4570 u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1813,Z5306,Z1813,Z1813⟩,⟨Z2662,(R Z6733 u16 16),Z2662,Z2662⟩,⟨Z3617,Z7576,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3874,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1191 32),(R (R Z4942 u79 79) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 Z2021 111),Z5531,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2881 u64 64),(R (R Z7008 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4181 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1418 u60 60),(R Z5049 u79 79),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2230,Z5718,Z2230,Z2230⟩,⟨(R u124 Z3088 124),(R Z7198 u16 16),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u109 Z644 109),Z4398,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1568,(R Z5163 u86 86),Z1568,Z1568⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),(R Z6234 u16 16),(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨Z3455,(R Z7428 u16 16),Z3455,Z3455⟩⟩,⟨⟨(R u4 Z980 4),Z4614,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R Z5375 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2709 124),(R Z6783 u16 16),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3686,(R (R Z7659 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4052 u79 79) u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1242 57),(R (R Z4965 u79 79) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,Z5568,Z2067,Z2067⟩,⟨(R u57 Z2916 57),Z7058,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4240,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,(R Z5081 u86 86),Z1485,Z1485⟩,⟨(R Z2268 u60 60),(R Z5772 u106 106),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3180 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u14 Z678 14) u16 16),Z4496,(R (R u14 Z678 14) u16 16),(R (R u14 Z678 14) u16 16)⟩,⟨(R u32 Z1617 32),Z5207,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6362,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3533,(R Z7456 u16 16),Z3533,Z3533⟩⟩,⟨⟨(R u68 Z1016 68),Z4673,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,(R Z5427 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2741 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3722,Z7733,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R (R Z7796 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1137,Z4718,Z1137,Z1137⟩,⟨Z1963,(R (R Z5469 u91 91) u106 106),Z1963,Z1963⟩,⟨(R u117 Z2781 117),Z6910,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z251,(R Z4113 u79 79),Z251,Z251⟩,⟨Z1317,(R (R Z5002 u79 79) u106 106),Z1317,Z1317⟩,⟨Z2138,(R Z5666 u106 106),Z2138,Z2138⟩,⟨Z2946,Z7124,Z2946,Z2946⟩⟩,⟨⟨Z514,Z4305,Z514,Z514⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5110 u86 86),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u14 Z2361 14),Z5849,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7358,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4546,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z5261,Z1761,Z1761⟩,⟨Z2623,(R (R Z6566 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3579,(R (R Z7500 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3830,(R (R Z7851 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1176,(R (R Z4920 u79 79) u86 86),Z1176,Z1176⟩,⟨(R Z2001 u47 47),(R Z5499 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2822 53),Z6953,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4150 u86 86) u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1347,(R Z5027 u79 79),Z1347,Z1347⟩,⟨(R Z2210 u47 47),Z5694,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3012 57),(R Z7173 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4352 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1556 32),(R Z5144 u86 86),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u111 Z2432 111),(R Z6110 u16 16),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3385,(R Z7407 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z935,(R Z4581 u106 106),Z935,Z935⟩,⟨Z1817,(R Z5323 u91 91),Z1817,Z1817⟩,⟨Z2667,(R Z6749 u16 16),Z2667,Z2667⟩,⟨Z3635,Z7586,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3878,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 Z1202 32),(R Z4950 u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2033,Z5541,Z2033,Z2033⟩,⟨Z2895,(R (R Z7021 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z372 68),(R Z4188 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1447,(R (R Z5058 u86 86) u91 91),Z1447,Z1447⟩,⟨Z2235,Z5732,Z2235,Z2235⟩,⟨(R u124 Z3098 124),Z7223,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u14 Z658 14),Z4414,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1572,(R Z5174 u86 86),Z1572,Z1572⟩,⟨(R u111 Z2482 111),(R Z6306 u16 16),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3462,(R Z7435 u16 16),Z3462,Z3462⟩⟩,⟨⟨(R u4 Z987 4),Z4650,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z5398,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),(R Z6787 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3691,(R (R Z7681 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4062 u79 79) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1270 121),(R Z4970 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,Z5573,Z2072,Z2072⟩,⟨(R u57 Z2921 57),(R Z7069 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4250,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u125 125),(R Z5087 u86 86),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u124 Z2285 124),(R Z5782 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3184 u64 64),(R Z7295 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z722,Z4506,Z722,Z722⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5215 u91 91),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6410,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3539,(R Z7462 u16 16),Z3539,Z3539⟩⟩,⟨⟨(R u117 Z1062 117),Z4685,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1935,(R (R Z5444 u91 91) u106 106),Z1935,Z1935⟩,⟨(R u117 Z2747 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3727,Z7743,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3791,(R (R Z7807 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1155,Z4730,Z1155,Z1155⟩,⟨Z1969,(R Z5476 u91 91),Z1969,Z1969⟩,⟨(R u117 Z2787 117),Z6928,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4120 u79 79),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1326,(R Z5008 u79 79),Z1326,Z1326⟩,⟨Z2147,(R Z5671 u106 106),Z2147,Z2147⟩,⟨(R u57 Z2954 57),Z7133,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4322 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1518,(R Z5127 u86 86),Z1518,Z1518⟩,⟨Z2365,Z5858,Z2365,Z2365⟩,⟨Z3333,(R (R Z7369 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z879,(R Z4553 u106 106),Z879,Z879⟩,⟨Z1765,(R Z5273 u106 106),Z1765,Z1765⟩,⟨Z2645,(R (R Z6650 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3593,(R (R Z7511 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1180,(R Z4925 u79 79),Z1180,Z1180⟩,⟨(R u111 Z2005 111),(R Z5505 u91 91),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2836 117),Z6976,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z334,(R Z4165 u86 86),Z334,Z334⟩,⟨Z1363,(R Z5038 u79 79),Z1363,Z1363⟩,⟨(R u111 Z2216 111),Z5700,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7190 u16 16),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4362 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1560 32),(R (R Z5151 u86 86) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6150,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3417,(R Z7413 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z966,(R Z4586 u106 106),Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z5353 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2694 124),Z6768,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3671,(R (R Z7604 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z4955 u79 79) u91 91),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2053,(R Z5547 u106 106),Z2053,Z2053⟩,⟨Z2904,(R (R Z7030 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z379 68),Z4206,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1472,(R Z5067 u86 86),Z1472,Z1472⟩,⟨Z2244,Z5748,Z2244,Z2244⟩,⟨(R u124 Z3102 124),Z7244,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4473 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5179 u86 86),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 Z2489 111),(R Z6322 u16 16),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3467,(R Z7444 u16 16),Z3467,Z3467⟩⟩,⟨⟨(R u68 Z1002 68),Z4656,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,Z5411,Z1865,Z1865⟩,⟨(R u53 Z2726 53),(R (R (R Z6792 u16 16) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3710,Z7699,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4080 u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1282 u91 91),(R Z4975 u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2078,Z5580,Z2078,Z2078⟩,⟨(R u57 Z2929 57),(R Z7073 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z459 14),Z4266,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u32 Z1502 32),(R (R (R Z5092 u86 86) u91 91) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5798,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7300 u16 16),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4513 u106 106),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u65 Z1689 65),(R Z5221 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z6430,Z2581,Z2581⟩,⟨Z3547,(R Z7469 u16 16),Z3547,Z3547⟩⟩,⟨⟨(R u117 Z1069 117),Z4693,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1945,(R Z5450 u91 91),Z1945,Z1945⟩,⟨Z2753,(R (R Z6862 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3756,(R (R Z7753 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3803,Z7821,(R u65 Z28 65)⟩,⟨Z1160,(R (R Z4907 u79 79) u86 86),Z1160,Z1160⟩,⟨Z1973,(R Z5488 u91 91),Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R Z6936 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z290,(R Z4128 u86 86),Z290,Z290⟩,⟨Z1335,(R (R Z5014 u79 79) u106 106),Z1335,Z1335⟩,⟨Z2157,Z5676,Z2157,Z2157⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7148,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4332 u91 91) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5132 u86 86),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2376 109),Z5871,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3351,Z7384,Z3351,Z3351⟩⟩,⟨⟨(R Z911 u86 86),(R Z4565 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1779,Z5284,Z1779,Z1779⟩,⟨Z2658,(R (R Z6710 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3613,(R (R Z7538 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1184 32),(R Z4933 u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2011 111),Z5523,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2847 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4170 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,(R Z5043 u79 79),Z1394,Z1394⟩,⟨(R u111 Z2222 111),Z5707,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3037 121),(R Z7194 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z599,Z4374,Z599,Z599⟩,⟨Z1564,(R (R Z5156 u86 86) u106 106),Z1564,Z1564⟩,⟨Z2465,Z6190,Z2465,Z2465⟩,⟨Z3425,(R Z7423 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z970,Z4601,Z970,Z970⟩,⟨(R u4 Z1837 4),Z5361,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2703 124),(R (R Z6778 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3679,(R (R Z7642 u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1233 u96 96),(R (R Z4960 u79 79) u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2060,Z5554,Z2060,Z2060⟩,⟨(R Z2909 u128 128),Z7049,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4233,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1478,(R (R Z5073 u86 86) u91 91),Z1478,Z1478⟩,⟨Z2255,(R Z5759 u106 106),Z2255,Z2255⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7256 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z672 14),Z4488,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5186 u86 86),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2498,(R Z6342 u16 16),Z2498,Z2498⟩,⟨Z3527,(R (R (R Z7452 u16 16) u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z1010 68),Z4666,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5420 u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2736 53),Z6821,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3716,Z7708,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4094 u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1302,(R (R Z4992 u79 79) u106 106),Z1302,Z1302⟩,⟨Z2082,(R Z5653 u106 106),Z2082,Z2082⟩,⟨(R u121 Z2934 121),(R Z7077 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4276 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u14 Z1506 14),(R (R Z5097 u86 86) u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 (R u109 Z2332 109) 111),Z5810,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨Z3211,(R Z7305 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4526,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5248 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,Z6486,Z2598,Z2598⟩,⟨Z3566,(R Z7475 u16 16),Z3566,Z3566⟩⟩,⟨⟨Z1097,Z4704,Z1097,Z1097⟩,⟨Z1949,(R Z5455 u91 91),Z1949,Z1949⟩,⟨(R u53 Z2757 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3761,(R (R Z7765 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7783,(R u1 Z14 1)⟩,⟨Z1129,Z4714,Z1129,Z1129⟩,⟨Z1959,(R Z5463 u91 91),Z1959,Z1959⟩,⟨(R u53 Z2762 53),Z6897,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4104 u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1313,(R Z4998 u79 79),Z1313,Z1313⟩,⟨(R u121 Z2125 121),Z5662,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z7103,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z500,Z4296,Z500,Z500⟩,⟨(R u32 Z1511 32),(R (R Z5105 u86 86) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2348,Z5842,Z2348,Z2348⟩,⟨(R Z3237 u47 47),(R (R Z7342 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z840 65),Z4533,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,Z5257,Z1738,Z1738⟩,⟨Z2610,Z6534,Z2610,Z2610⟩,⟨Z3575,(R (R (R Z7488 u16 16) u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,Z7833,(R u65 Z33 65)⟩,⟨Z1172,(R (R Z4914 u79 79) u86 86),Z1172,Z1172⟩,⟨Z1984,(R Z5495 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2819 53),(R Z6942 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z304,(R Z4143 u86 86),Z304,Z304⟩,⟨Z1340,(R Z5022 u79 79),Z1340,Z1340⟩,⟨Z2162,Z5691,Z2162,Z2162⟩,⟨Z2999,(R (R Z7166 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),(R Z4346 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,(R Z5139 u86 86),Z1553,Z1553⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6066,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3359,(R Z7400 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z917,(R Z4572 u106 106),Z917,Z917⟩,⟨Z1814,Z5308,Z1814,Z1814⟩,⟨Z2663,Z6737,Z2663,Z2663⟩,⟨Z3619,(R (R Z7577 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3875,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1193 32),(R Z4943 u79 79),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2026,Z5535,Z2026,Z2026⟩,⟨(R Z2883 u64 64),Z7012,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4182 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u124 Z1435 124),(R Z5052 u79 79),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u111 Z2232 111),Z5720,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u124 Z3092 124),(R Z7200 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u109 Z645 109),Z4402,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1569,(R Z5164 u86 86),Z1569,Z1569⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R Z6294 u16 16),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3456,(R Z7430 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z982 4),Z4616,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R Z5378 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2710 124),(R Z6784 u16 16),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3688,(R (R Z7666 u64 64) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4054 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1248 57),(R Z4967 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2068,Z5570,Z2068,Z2068⟩,⟨(R u57 Z2917 57),Z7064,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4245,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z5082 u86 86),Z1487,Z1487⟩,⟨(R u124 Z2274 124),(R Z5773 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3181 u64 64),(R (R Z7289 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z716,Z4497,Z716,Z716⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5208 u91 91),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3534,(R Z7457 u16 16),Z3534,Z3534⟩⟩,⟨⟨(R u53 Z1027 53),Z4674,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1928,(R Z5429 u91 91),Z1928,Z1928⟩,⟨(R u117 Z2742 117),Z6839,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3724,Z7736,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,Z7797,(R u65 Z21 65)⟩,⟨Z1146,Z4719,Z1146,Z1146⟩,⟨Z1965,(R (R Z5471 u91 91) u106 106),Z1965,Z1965⟩,⟨(R u117 Z2782 117),Z6913,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z258,(R Z4114 u79 79),Z258,Z258⟩,⟨Z1319,(R Z5003 u79 79),Z1319,Z1319⟩,⟨Z2141,(R Z5667 u106 106),Z2141,Z2141⟩,⟨(R u57 Z2951 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z515,Z4306,Z515,Z515⟩,⟨(R u32 Z1515 32),(R Z5111 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2362,Z5852,Z2362,Z2362⟩,⟨Z3317,(R (R Z7361 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z851 65),Z4548,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),Z5262,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2634,Z6594,Z2634,Z2634⟩,⟨Z3586,Z7502,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3831,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1177,(R Z4921 u79 79),Z1177,Z1177⟩,⟨(R Z2002 u47 47),(R Z5501 u91 91),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2833 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z330,(R (R Z4151 u86 86) u106 106),Z330,Z330⟩,⟨Z1349,(R Z5028 u79 79),Z1349,Z1349⟩,⟨(R Z2212 u47 47),Z5696,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3013 57),(R (R Z7187 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4354 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1557 32),(R Z5147 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2433 111),Z6118,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3386,(R (R (R Z7410 u16 16) u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z938,(R Z4582 u106 106),Z938,Z938⟩,⟨Z1818,(R Z5326 u91 91),Z1818,Z1818⟩,⟨Z2672,Z6760,Z2672,Z2672⟩,⟨Z3637,(R (R Z7596 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1205,(R Z4951 u79 79),Z1205,Z1205⟩,⟨Z2038,(R Z5542 u106 106),Z2038,Z2038⟩,⟨Z2897,Z7023,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z373 68),Z4190,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1469,(R Z5061 u86 86),Z1469,Z1469⟩,⟨Z2239,Z5734,Z2239,Z2239⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7226 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u14 Z659 14),Z4416,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1573,(R Z5176 u86 86),Z1573,Z1573⟩,⟨(R u111 Z2484 111),(R Z6310 u16 16),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3463,(R Z7438 u16 16),Z3463,Z3463⟩⟩,⟨⟨(R u4 Z989 4),Z4652,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),Z5399,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2723 53),(R Z6788 u16 16),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3696,(R (R Z7684 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4064 u79 79) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1271 121),(R Z4972 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2073,Z5576,Z2073,Z2073⟩,⟨(R u57 Z2922 57),(R Z7070 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4252,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u125 125),(R (R Z5088 u86 86) u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u124 Z2287 124),(R Z5784 u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3203,(R Z7297 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R Z726 u16 16),Z4508,(R Z726 u16 16),(R Z726 u16 16)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5216 u91 91),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2560,Z6414,Z2560,Z2560⟩,⟨Z3540,(R Z7464 u16 16),Z3540,Z3540⟩⟩,⟨⟨(R u117 Z1064 117),Z4686,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R Z5445 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z6852,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3729,Z7744,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R (R Z7811 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1156,Z4732,Z1156,Z1156⟩,⟨Z1970,(R Z5477 u91 91),Z1970,Z1970⟩,⟨(R Z2805 u86 86),(R (R Z6931 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4122 u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1328,(R Z5010 u79 79),Z1328,Z1328⟩,⟨Z2149,Z5673,Z2149,Z2149⟩,⟨(R u57 Z2955 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4326 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u14 Z1519 14),(R (R Z5128 u86 86) u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u14 Z2366 14),Z5859,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3337,Z7373,Z3337,Z3337⟩⟩,⟨⟨Z882,(R Z4554 u106 106),Z882,Z882⟩,⟨Z1770,(R Z5275 u106 106),Z1770,Z1770⟩,⟨Z2646,(R (R Z6670 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3594,(R (R Z7521 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1181,(R (R Z4927 u79 79) u106 106),Z1181,Z1181⟩,⟨Z2007,(R Z5508 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2843 117),Z6978,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4166 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1364,(R Z5040 u79 79),Z1364,Z1364⟩,⟨Z2217,Z5701,Z2217,Z2217⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7191 u16 16),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4364 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1561 32),(R (R Z5152 u86 86) u106 106),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R (R Z6166 u64 64) u128 128),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3420,(R Z7414 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R Z967 u91 91),(R Z4588 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),Z5354,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2697 124),Z6769,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3674,(R (R Z7611 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R (R Z4956 u79 79) u91 91) u106 106),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2055,(R Z5549 u106 106),Z2055,Z2055⟩,⟨(R Z2906 u128 128),(R (R Z7033 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z384,Z4210,Z384,Z384⟩,⟨Z1474,(R Z5069 u86 86),Z1474,Z1474⟩,⟨Z2246,Z5749,Z2246,Z2246⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7247 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4474 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5181 u86 86),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2491,(R Z6326 u16 16),Z2491,Z2491⟩,⟨Z3489,(R Z7447 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z1004 68),Z4657,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5413,Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6796,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3712,Z7701,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4082 u79 79) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1288,(R Z4977 u79 79),Z1288,Z1288⟩,⟨Z2079,Z5582,Z2079,Z2079⟩,⟨(R u121 Z2930 121),(R Z7074 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z464,Z4270,Z464,Z464⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R Z5093 u86 86) u91 91),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5800,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7301 u16 16),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z731 u47 47),(R Z4514 u106 106),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u65 Z1692 65),Z5230,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R (R Z6446 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3550,(R Z7470 u16 16),Z3550,Z3550⟩⟩,⟨⟨(R Z1070 u86 86),Z4694,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1946,(R Z5452 u91 91),Z1946,Z1946⟩,⟨(R u53 Z2754 53),Z6865,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3758,(R (R Z7758 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3806,(R (R Z7822 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1163,(R (R Z4909 u79 79) u86 86),Z1163,Z1163⟩,⟨Z1974,(R Z5490 u91 91),Z1974,Z1974⟩,⟨(R u53 Z2809 53),(R Z6937 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z295,(R (R Z4130 u86 86) u91 91),Z295,Z295⟩,⟨Z1336,(R (R Z5015 u79 79) u106 106),Z1336,Z1336⟩,⟨Z2158,Z5678,Z2158,Z2158⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7151 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4334 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5134 u86 86),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u109 Z2377 109),(R Z5970 u16 16),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3352,(R (R Z7387 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z913 u86 86),(R Z4566 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1782,Z5294,Z1782,Z1782⟩,⟨Z2659,(R Z6716 u16 16),Z2659,Z2659⟩,⟨Z3614,Z7548,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1186,(R Z4935 u79 79),Z1186,Z1186⟩,⟨(R u111 Z2012 111),Z5525,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2848 117),Z6992,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4172 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1395 32),(R Z5045 u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2223,(R Z5710 u106 106),Z2223,Z2223⟩,⟨(R u121 Z3039 121),(R Z7195 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z600 14),(R Z4382 u106 106),(R u14 Z600 14),(R u14 Z600 14)⟩,⟨Z1565,(R Z5158 u86 86),Z1565,Z1565⟩,⟨(R (R Z2475 u47 47) u64 64),Z6194,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3427,(R Z7424 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z973 4),Z4604,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z5362,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2704,(R Z6779 u16 16),Z2704,Z2704⟩,⟨Z3680,(R (R Z7651 u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3966,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z4961 u79 79) u91 91),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2062,Z5557,Z2062,Z2062⟩,⟨(R Z2910 u128 128),(R (R Z7052 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4234,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1479,(R Z5074 u86 86),Z1479,Z1479⟩,⟨Z2264,(R Z5768 u106 106),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7261,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u14 Z674 14) u16 16),Z4489,(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,⟨(R u32 Z1607 32),(R Z5188 u86 86),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2506 u128 128),(R (R (R Z6346 u16 16) u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3528,(R Z7453 u16 16),Z3528,Z3528⟩⟩,⟨⟨(R u68 Z1012 68),Z4668,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5424 u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2737 117),Z6825,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3718,(R (R Z7711 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4096 u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1305,(R Z4993 u79 79),Z1305,Z1305⟩,⟨Z2083,Z5654,Z2083,Z2083⟩,⟨(R u121 Z2936 121),(R Z7078 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4288,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1507,(R (R Z5098 u86 86) u91 91),Z1507,Z1507⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5812,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4528,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1706,Z5249,Z1706,Z1706⟩,⟨Z2602,(R (R Z6489 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3568,(R (R (R Z7478 u16 16) u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z1098,Z4705,Z1098,Z1098⟩,⟨Z1950,(R Z5457 u91 91),Z1950,Z1950⟩,⟨(R u53 Z2758 53),(R (R Z6880 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3762,(R (R Z7768 u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R (R Z7786 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z1134,Z4716,Z1134,Z1134⟩,⟨Z1961,(R (R Z5466 u91 91) u106 106),Z1961,Z1961⟩,⟨(R u53 Z2763 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z228,(R Z4106 u79 79),Z228,Z228⟩,⟨Z1315,(R Z5000 u79 79),Z1315,Z1315⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5663 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2944 121),Z7114,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z506,Z4298,Z506,Z506⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5108 u86 86),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2359,Z5843,Z2359,Z2359⟩,⟨(R u111 Z3256 111),Z7349,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u65 Z843 65),Z4538,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R Z5258 u106 106),Z1750,Z1750⟩,⟨Z2611,Z6542,Z2611,Z2611⟩,⟨Z3577,Z7490,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R (R Z7839 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1174,(R (R Z4915 u79 79) u86 86),Z1174,Z1174⟩,⟨(R Z1998 u47 47),(R Z5497 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2820 53),(R Z6944 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z310,(R Z4146 u86 86),Z310,Z310⟩,⟨Z1343,(R Z5023 u79 79),Z1343,Z1343⟩,⟨Z2189,Z5692,Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R (R Z7169 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4349 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1554 32),(R Z5141 u86 86),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6078,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3373,(R Z7401 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z924,(R Z4573 u106 106),Z924,Z924⟩,⟨Z1815,Z5309,Z1815,Z1815⟩,⟨Z2665,Z6738,Z2665,Z2665⟩,⟨Z3620,Z7580,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3876,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1197 32),(R Z4945 u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2030,Z5537,Z2030,Z2030⟩,⟨Z2891,(R (R Z7015 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z367 68),(R Z4185 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u124 Z1436 124),(R Z5053 u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u111 Z2233 111),Z5721,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u124 Z3093 124),(R (R (R Z7201 u16 16) u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4404,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1570,(R Z5172 u86 86),Z1570,Z1570⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6298 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3458,(R (R (R Z7433 u16 16) u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u4 Z984 4),Z4618,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R Z5381 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,(R Z6785 u16 16),Z2715,Z2715⟩,⟨Z3689,(R (R Z7672 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4056 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1250 57),(R Z4968 u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2070,Z5571,Z2070,Z2070⟩,⟨(R u57 Z2918 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u125 125),(R Z5084 u86 86),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u124 Z2276 124),(R Z5778 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3182 u64 64),(R Z7293 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z717,Z4498,Z717,Z717⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5210 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6402,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3536,(R Z7459 u16 16),Z3536,Z3536⟩⟩,⟨⟨(R u53 Z1032 53),Z4677,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,(R Z5430 u91 91),Z1931,Z1931⟩,⟨(R u117 Z2744 117),Z6840,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3725,Z7737,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,Z7799,(R u65 Z22 65)⟩,⟨Z1151,Z4720,Z1151,Z1151⟩,⟨Z1966,(R (R Z5472 u91 91) u106 106),Z1966,Z1966⟩,⟨(R u117 Z2784 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4116 u79 79),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1320,(R Z5005 u79 79),Z1320,Z1320⟩,⟨Z2143,(R Z5668 u106 106),Z2143,Z2143⟩,⟨(R u57 Z2952 57),Z7129,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z517,Z4310,Z517,Z517⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5113 u86 86),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u14 Z2363 14),Z5853,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3319,Z7362,Z3319,Z3319⟩⟩,⟨⟨Z859,Z4550,Z859,Z859⟩,⟨(R Z1763 u106 106),Z5264,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2635,(R (R Z6598 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3589,Z7503,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3832,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1178,(R (R Z4922 u79 79) u91 91),Z1178,Z1178⟩,⟨(R Z2003 u47 47),(R Z5502 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2834 117),Z6967,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4154 u86 86),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1355,(R Z5036 u79 79),Z1355,Z1355⟩,⟨(R Z2214 u47 47),Z5697,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3014 57),(R Z7188 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4356 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1558 32),(R (R Z5148 u86 86) u106 106),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2435 111),Z6130,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3413,(R Z7411 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z956,(R Z4584 u106 106),Z956,Z956⟩,⟨(R u4 Z1825 4),Z5339,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2691 u60 60),(R (R Z6763 u64 64) u128 128),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3641,Z7597,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3880,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1215,(R (R Z4952 u79 79) u91 91),Z1215,Z1215⟩,⟨Z2044,(R Z5544 u106 106),Z2044,Z2044⟩,⟨Z2898,(R (R Z7026 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z377 68),(R Z4194 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1470,(R (R Z5063 u86 86) u106 106),Z1470,Z1470⟩,⟨Z2242,Z5736,Z2242,Z2242⟩,⟨(R (R u124 Z3100 124) u128 128),Z7234,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u14 Z660 14),Z4418,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1594,(R Z5177 u86 86),Z1594,Z1594⟩,⟨(R u111 Z2485 111),(R Z6314 u16 16),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3464,(R Z7440 u16 16),Z3464,Z3464⟩⟩,⟨⟨(R u4 Z990 4),Z4653,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z5402,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),(R Z6789 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3707,(R (R Z7687 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4066 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),(R Z4973 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,Z5577,Z2076,Z2076⟩,⟨(R u57 Z2927 57),(R Z7071 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z436,(R Z4254 u91 91),Z436,Z436⟩,⟨(R Z1499 u125 125),(R (R Z5090 u86 86) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2290 u106 106),(R Z5785 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3204,(R Z7298 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),Z4510,(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1659,(R Z5218 u91 91),Z1659,Z1659⟩,⟨Z2576,Z6418,Z2576,Z2576⟩,⟨Z3542,(R (R (R Z7467 u16 16) u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R u117 Z1065 117),Z4690,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1939,(R Z5447 u91 91),Z1939,Z1939⟩,⟨(R u117 Z2751 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3730,(R (R Z7747 u64 64) u128 128),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R (R Z7814 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1157,(R (R Z4904 u79 79) u86 86),Z1157,Z1157⟩,⟨Z1971,(R Z5479 u91 91),Z1971,Z1971⟩,⟨Z2806,(R Z6933 u16 16),Z2806,Z2806⟩⟩,⟨⟨Z281,(R Z4124 u86 86),Z281,Z281⟩,⟨Z1330,(R Z5011 u79 79),Z1330,Z1330⟩,⟨Z2151,Z5674,Z2151,Z2151⟩,⟨(R u57 Z2956 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4328 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u14 Z1520 14),(R Z5129 u86 86),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u14 Z2367 14),Z5864,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3339,Z7379,Z3339,Z3339⟩⟩,⟨⟨Z885,(R Z4556 u106 106),Z885,Z885⟩,⟨Z1773,(R Z5276 u106 106),Z1773,Z1773⟩,⟨Z2648,(R (R Z6686 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3595,(R (R Z7530 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3841,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,(R Z4928 u79 79),Z1182,Z1182⟩,⟨(R u111 Z2008 111),Z5521,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2844 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4168 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1366,(R Z5041 u79 79),Z1366,Z1366⟩,⟨(R u111 Z2220 111),Z5703,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7192 u16 16),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4366 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1562 32),(R (R Z5153 u86 86) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R Z6174 u16 16),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3422,(R Z7419 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R Z968 u91 91),Z4594,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),Z5356,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,Z6770,Z2698,Z2698⟩,⟨Z3675,Z7619,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1231 u86 86),(R (R Z4957 u79 79) u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2056,(R Z5550 u106 106),Z2056,Z2056⟩,⟨(R Z2907 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z387,(R Z4214 u106 106),Z387,Z387⟩,⟨Z1475,(R Z5071 u86 86),Z1475,Z1475⟩,⟨Z2249,(R Z5754 u106 106),Z2249,Z2249⟩,⟨(R (R u124 Z3104 124) u128 128),Z7248,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4476 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5182 u86 86),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2493,(R Z6330 u16 16),Z2493,Z2493⟩,⟨Z3501,(R Z7448 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z1006 68),Z4658,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z5414,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),Z6798,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3713,Z7703,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4084 u79 79) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1299,(R Z4978 u79 79),Z1299,Z1299⟩,⟨Z2080,Z5583,Z2080,Z2080⟩,⟨(R u121 Z2932 121),(R Z7075 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z469,Z4272,Z469,Z469⟩,⟨(R u32 Z1504 32),(R (R Z5095 u86 86) u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u109 Z2328 109),Z5805,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7302 u16 16),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4516 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1694 65),Z5234,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2583,Z6458,Z2583,Z2583⟩,⟨Z3551,(R (R (R Z7473 u16 16) u64 64) u128 128),Z3551,Z3551⟩⟩,⟨⟨Z1082,Z4701,Z1082,Z1082⟩,⟨Z1947,(R Z5453 u91 91),Z1947,Z1947⟩,⟨(R u53 Z2755 53),Z6870,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3759,Z7759,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3808,Z7823,(R u65 Z30 65)⟩,⟨Z1164,(R (R Z4910 u79 79) u86 86),Z1164,Z1164⟩,⟨Z1975,(R Z5492 u91 91),Z1975,Z1975⟩,⟨(R u53 Z2810 53),(R Z6938 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z301,(R Z4134 u86 86),Z301,Z301⟩,⟨Z1337,(R (R Z5017 u79 79) u106 106),Z1337,Z1337⟩,⟨Z2159,Z5679,Z2159,Z2159⟩,⟨(R u121 Z2977 121),Z7154,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4342 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5136 u86 86),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2382 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3353,(R (R Z7391 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z914,(R Z4567 u106 106),Z914,Z914⟩,⟨Z1787,Z5296,Z1787,Z1787⟩,⟨Z2660,Z6727,Z2660,Z2660⟩,⟨Z3615,(R (R Z7563 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1187 32),(R Z4936 u79 79),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u111 Z2014 111),Z5527,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2859,(R (R Z7000 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),(R Z4174 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1396,(R Z5046 u79 79),Z1396,Z1396⟩,⟨(R u111 Z2226 111),(R Z5713 u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u124 Z3086 124),(R Z7196 u16 16),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u14 Z601 14),Z4396,(R u14 Z601 14),(R u14 Z601 14)⟩,⟨Z1566,(R Z5159 u86 86),Z1566,Z1566⟩,⟨(R (R Z2476 u16 16) u47 47),Z6198,(R (R Z2476 u16 16) u47 47),(R (R Z2476 u16 16) u47 47)⟩,⟨Z3428,(R Z7425 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z976 4),Z4608,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z5366,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2706 124),(R Z6780 u16 16),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3683,Z7652,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3970,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1235,(R (R Z4962 u79 79) u91 91),Z1235,Z1235⟩,⟨Z2064,Z5558,Z2064,Z2064⟩,⟨(R Z2911 u128 128),(R Z7053 u16 16),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4236,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1481,(R Z5076 u86 86),Z1481,Z1481⟩,⟨(R Z2266 u60 60),(R Z5769 u106 106),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3158,(R (R Z7264 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R u14 Z675 14) u16 16),Z4490,(R (R u14 Z675 14) u16 16),(R (R u14 Z675 14) u16 16)⟩,⟨(R u32 Z1608 32),(R Z5189 u86 86),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6350,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,(R Z7454 u16 16),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z1013 68),Z4670,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5425 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2738 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3719,(R (R Z7729 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4098 u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1310,(R Z4995 u79 79),Z1310,Z1310⟩,⟨(R u57 Z2086 57),Z5657,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),(R Z7080 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4290,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u14 Z1508 14),(R (R Z5100 u86 86) u91 91),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z5813,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3233 u64 64),(R (R Z7319 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4529,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1712,Z5251,Z1712,Z1712⟩,⟨Z2607,(R (R Z6490 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3570,(R Z7479 u16 16),Z3570,Z3570⟩⟩,⟨⟨Z1100,Z4706,Z1100,Z1100⟩,⟨Z1951,(R Z5458 u91 91),Z1951,Z1951⟩,⟨(R u53 Z2759 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3763,Z7772,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30990 ok30990)
